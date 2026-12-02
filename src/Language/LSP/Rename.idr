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
renameTarget : Ref MD Metadata => Ref ROpts REPLOpts =>
               Position -> Core (Maybe (String, Range, List Range, List String))
renameTarget (MkPosition line col) = do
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

validNewName : String -> Bool
validNewName name = case (unpack name, lex name) of
  (first :: _, Right ([], [token, _])) =>
    case token.val of
      Ident word => word == name && isLower first
      _ => False
  _ => False

export
prepareRename : Ref MD Metadata => Ref ROpts REPLOpts =>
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
  if name == word || not (validNewName name) || (name `elem` identifiers)
    then pure Nothing
    else do
      defs <- get Ctxt
      [] <- lookupCtxtName (UN (Basic name)) (gamma defs) | _ => pure Nothing
      pure $ Just $ buildRenameEdit name (map (MkLocation params.textDocument.uri) ranges)
