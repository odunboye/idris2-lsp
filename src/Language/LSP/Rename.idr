module Language.LSP.Rename

import Core.Context
import Core.Core
import Core.FC
import Core.Metadata
import Core.Name
import Idris.REPL.Opts
import Data.List
import Data.Maybe
import Data.SortedMap
import Data.String
import Language.LSP.Message
import Language.LSP.Utils
import Libraries.Data.PosMap
import Libraries.Data.WithDefault
import Libraries.Text.Bounded
import Libraries.Text.Lexer.Tokenizer
import Parser.Lexer.Source
import Server.Configuration
import Server.Log

-- Build a WorkspaceEdit that replaces every occurrence at each location
-- with `newName`.
buildRenameEdit : String -> List Location -> WorkspaceEdit
buildRenameEdit newName locs =
  let edits : SortedMap DocumentURI (List TextEdit)
      edits = foldl addEdit empty locs
  in MkWorkspaceEdit
       { changes           = Just edits
       , documentChanges   = Nothing
       , changeAnnotations = Nothing
       }
  where
    addEdit : SortedMap DocumentURI (List TextEdit) -> Location -> SortedMap DocumentURI (List TextEdit)
    addEdit acc (MkLocation uri rng) =
      let te = MkTextEdit rng newName
      in insert uri (te :: fromMaybe [] (lookup uri acc)) acc

-- Idris source columns count code points. With no position encoding advertised,
-- LSP uses UTF-16 code units, including for requests inside saved documents.
utf16Width : Char -> Nat
utf16Width c = if ord c > 65535 then 2 else 1

sourceColumn : Nat -> List Char -> Maybe Int
sourceColumn Z _ = Just 0
sourceColumn _ [] = Nothing
sourceColumn remaining (c :: cs) =
  let width = utf16Width c in
  if remaining < width then Nothing
    else map (1 +) (sourceColumn (minus remaining width) cs)

lineAt : Int -> List String -> Maybe String
lineAt line source = if line < 0 then Nothing else head' (drop (cast line) source)

toClientPosition : List String -> FilePos -> Maybe Position
toClientPosition source (line, col) = do
  text <- lineAt line source
  let chars = unpack text
  if col < 0 || cast col > length chars
    then Nothing
    else Just $ MkPosition line $ cast $ sum $ map utf16Width $ take (cast col) chars

toClientRange : List String -> NonEmptyFC -> Maybe Range
toClientRange source loc =
  [| MkRange (toClientPosition source (startPos loc)) (toClientPosition source (endPos loc)) |]

-- Local names may be stored as the same bare Name across shadowing binders.
-- Require exactly one compiler binding and proof that every lexer occurrence
-- of that spelling is covered by metadata before returning any edits.
localRenameTarget : Ref MD Metadata => Ref ROpts REPLOpts =>
               Position -> Core (Maybe (String, Range, List Range, List String))
localRenameTarget (MkPosition line col) = do
  source <- getSource
  meta <- get MD
  pure $ do
    let fileLines = lines source
    text <- lineAt line fileLines
    guard (col >= 0)
    sourceCol <- sourceColumn (cast col) (unpack text)
    Right (_, tokens) <- pure (lex source) | Left _ => Nothing
    let identifiers = mapMaybe ident tokens
    (word, selected) <- find (\(_, (start, end)) => start <= (line, sourceCol)
                                                    && (line, sourceCol) < end) identifiers
    let localName = UN (Basic word)
    let isTarget : (NonEmptyFC, Name) -> Bool = \(loc, name) => origin loc == meta.sourceIdent && name == localName
    [(binding, _)] <- pure (filter isTarget meta.bindingLocs) | _ => Nothing
    let inFile = filter isTarget (toList meta.nameLocMap)
    let known = (startPos binding, endPos binding)
                  :: map (\(loc, _) => (startPos loc, endPos loc)) inFile
    let occurrences = map snd (filter ((== word) . fst) identifiers)
    guard (all (\range => range `elem` known) occurrences)
    guard ((startPos binding, endPos binding) `elem` occurrences)
    selection <- toClientRange fileLines (meta.sourceIdent, fst selected, snd selected)
    ranges <- traverse (\(start, end) => toClientRange fileLines (meta.sourceIdent, start, end))
                       occurrences
    pure (word, selection, ranges, map fst identifiers)
  where
    ident : WithBounds Token -> Maybe (String, (FilePos, FilePos))
    ident token = case token.val of
      Ident word => Just (word, (start token, end token))
      _ => Nothing

TokenSpan : Type
TokenSpan = (FilePos, FilePos)

globalToken : WithBounds Token -> Maybe (String, TokenSpan, TokenSpan)
globalToken tok =
  case tok.val of
    Ident word => Just (word, (start tok, end tok), (start tok, end tok))
    DotSepIdent _ word =>
      let (line, col) = end tok
          wordStart = (line, col - cast (length (unpack word)))
       in Just (word, (start tok, end tok), (wordStart, end tok))
    _ => Nothing

typeHeaders : List (WithBounds Token) -> List (String, TokenSpan)
typeHeaders (kw :: name :: rest) =
  case (kw.val, name.val) of
    (Keyword kind, Ident word) =>
      if kind == "data" || kind == "record"
        then (word, (start name, end name)) :: typeHeaders rest
        else typeHeaders (name :: rest)
    _ => typeHeaders (name :: rest)
typeHeaders _ = []

-- Datatypes, records, and their constructors store declaration bounds in the context.
-- A datatype span covers its body, while a constructor span starts at its
-- declaration and can also cover its argument or result types.
dataDeclaration : OriginDesc -> List (String, TokenSpan) ->
                  List (String, TokenSpan, TokenSpan) ->
                  (Name, Int, GlobalDef) -> Maybe (TokenSpan, Name)
dataDeclaration originFile headers identifiers (name, _, def) = do
  -- The compiler lowers records to data with a virtual source span.
  loc <- isNonEmptyFC def.location
  guard (origin loc == originFile)
  NS _ (UN (Basic root)) <- pure name | _ => Nothing
  let inside : TokenSpan -> Bool
      inside (start, end) = startPos loc <= start && end <= endPos loc
  case def.definition of
    TCon {} => do
      [(_, span)] <- pure (filter (\(word, span) => word == root && inside span) headers)
        | _ => Nothing
      pure (span, name)
    DCon {} => do
      (word, span, short) <- find (\(_, span, _) => inside span) identifiers
      guard (word == root && span == short)
      pure (span, name)
    _ => Nothing

clauseHead : Term vars -> Maybe (Name, FC)
clauseHead (Bind _ _ _ body) = clauseHead body
clauseHead term = case getFn term of
  Ref loc _ name => Just (name, loc)
  _ => Nothing

-- A Pi binder can overwrite a reference at the span of its annotation.
-- Only recover an identity when the typed annotation is an exact reference.
annotationReference : Ref Ctxt Defs => Ref MD Metadata =>
                      String -> (NonEmptyFC, Name) -> Core (NonEmptyFC, Name)
annotationReference word entry@(bounds, name) = do
  meta <- get MD
  if dropNS name == UN (Basic word) || not (entry `elem` meta.bindingLocs)
    then pure entry
    else do
      typed <- findTypeAt (\loc, (n, _, _) => loc == bounds && n == name)
      case typed of
        Just (_, _, Ref _ _ ref) => do
          full <- getFullName ref
          pure (if dropNS full == UN (Basic word) then (bounds, full) else entry)
        _ => pure entry

-- Only private declarations can be renamed with metadata from a single
-- document. Workspace text search cannot establish cross-file name identity.
globalRenameTarget : Ref Ctxt Defs => Ref MD Metadata => Ref ROpts REPLOpts =>
                     Position -> Core (Maybe (String, Range, List Range, List String))
globalRenameTarget (MkPosition line col) = do
  source <- getSource
  meta <- get MD
  let fileLines = lines source
  Just text <- pure (lineAt line fileLines) | Nothing => pure Nothing
  True <- pure (col >= 0) | False => pure Nothing
  Just sourceCol <- pure (sourceColumn (cast col) (unpack text)) | Nothing => pure Nothing
  Right (_, tokens) <- pure (lex source) | _ => pure Nothing
  let identifiers = mapMaybe globalToken tokens
  Just (word, selected, suffix) <-
    pure (find (\(_, _, (start, end)) => start <= (line, sourceCol) &&
                                         (line, sourceCol) < end) identifiers)
    | Nothing => pure Nothing
  let inFile : NonEmptyFC -> Bool
      inFile = (== meta.sourceIdent) . origin
  let matching = filter (\(spelling, _, _) => spelling == word) identifiers
  let atMatch : NonEmptyFC -> Bool
      atMatch loc =
        let span = (startPos loc, endPos loc) in
        inFile loc && any (\(_, token, short) => span == token || span == short) matching
  entries : List (NonEmptyFC, Name) <- traverse (annotationReference word) $
    filter (atMatch . fst) (toList meta.nameLocMap ++ meta.bindingLocs)
  let heads = mapMaybe (\(loc, _, term) => do
       guard (inFile loc)
       (name, nameFC) <- clauseHead term
       pure (name, isNonEmptyFC nameFC, startPos loc)) meta.lhsApps
  defs <- get Ctxt
  definitions <- lookupCtxtName (UN (Basic word)) defs.gamma
  let dataDecls = mapMaybe (dataDeclaration meta.sourceIdent (typeHeaders tokens) identifiers) definitions
  let namesAt : TokenSpan -> TokenSpan -> List Name
      namesAt token short =
        let locations : List Name = mapMaybe (\(loc, name) =>
              let span = (startPos loc, endPos loc) in
              if span == token || span == short then Just name else Nothing) entries
            clauses = mapMaybe (\(name, mloc, start) => do
              guard (dropNS name == UN (Basic word))
              guard (start == fst token || maybe False (\loc => inFile loc &&
                   ((startPos loc, endPos loc) == token || (startPos loc, endPos loc) == short)) mloc)
              pure name) heads
            declarations = map snd (filter ((== token) . fst) dataDecls)
         in nub (locations ++ clauses ++ declarations)
  [target@(NS _ (UN (Basic root)))] <- pure (namesAt selected suffix) | _ => pure Nothing
  True <- pure (root == word && (any (\(loc, name, envSize, _) =>
                                      inFile loc && name == target && envSize == 0) meta.tydecls
                                   || any ((== target) . snd) dataDecls))
    | False => pure Nothing
  Just definition <- lookupCtxtExact target defs.gamma | Nothing => pure Nothing
  Private <- pure (collapseDefault definition.visibility) | _ => pure Nothing
  pure $ do
    let candidates = map (\(_, span, edit) => (edit, namesAt span edit)) $
                       matching
    guard (all (\(_, names) => not (null names) &&
                  (not (target `elem` names) || names == [target])) candidates)
    selection <- toClientRange fileLines (meta.sourceIdent, fst suffix, snd suffix)
    ranges <- traverse (\((start, end), _) => toClientRange fileLines (meta.sourceIdent, start, end)) $
                filter ((== [target]) . snd) candidates
    pure (word, selection, ranges, map (\(name, _, _) => name) identifiers)

renameTarget : Ref Ctxt Defs => Ref MD Metadata => Ref ROpts REPLOpts =>
               Position -> Core (Maybe (String, Range, List Range, List String))
renameTarget pos = do
  local <- localRenameTarget pos
  maybe (globalRenameTarget pos) (pure . Just) local

validNewName : String -> String -> Bool
validNewName old name = case (unpack old, unpack name, lex name) of
  (oldFirst :: _, first :: _, Right ([], [token, _])) =>
    case token.val of
      Ident word => word == name && (if isUpper oldFirst then isUpper first else isLower first)
      _ => False
  _ => False

export
prepareRename : Ref Ctxt Defs => Ref MD Metadata => Ref ROpts REPLOpts =>
                PrepareRenameParams -> Core (Maybe (Range, String))
prepareRename params = do
  target <- renameTarget params.position
  pure $ map (\(word, selection, _, _) => (selection, word)) target

export
rename : Ref Ctxt Defs => Ref MD Metadata => Ref ROpts REPLOpts =>
         RenameParams -> Core (Maybe WorkspaceEdit)
rename params = do
  Just (word, _, ranges, identifiers) <- renameTarget params.position
    | Nothing => pure Nothing
  let name = params.newName
  if name == word || not (validNewName word name) || (name `elem` identifiers)
    then pure Nothing
    else do
      defs <- get Ctxt
      [] <- lookupCtxtName (UN (Basic name)) (gamma defs) | _ => pure Nothing
      pure $ Just $ buildRenameEdit name (map (MkLocation params.textDocument.uri) ranges)
