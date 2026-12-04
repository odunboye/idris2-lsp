module Language.LSP.Definition

import Core.Context
import Core.Core
import Core.Directory
import Core.Env
import Core.FC
import Core.Metadata
import Idris.REPL.Opts
import Core.Name.Namespace
import Core.Options
import Core.TT
import Data.List
import Data.Maybe
import Data.SortedMap
import Data.String
import Data.String.Parser
import Data.URI
import Language.LSP.Message
import Language.LSP.Utils
import Language.LSP.VirtualDocument
import Libraries.Data.PosMap
import Server.Configuration
import Server.Log
import Server.Utils
import Language.LSP.References
import System.File
import System.Path

-- Check if a line number is within a function span
inSpan : Int -> Maybe (Int, Int) -> Bool
inSpan _ Nothing = True
inSpan l (Just (s, e)) = l >= s && l <= e

-- Find the first text occurrence of a word in the given lines
findFirstTextOccurrence : Ref Ctxt Defs
                       => Ref LSPConf LSPConfiguration
                       => DocumentURI -> String -> Int -> List String -> Core (Maybe Location)
findFirstTextOccurrence uri needle startLine [] = pure Nothing
findFirstTextOccurrence uri needle startLine (l :: ls) =
  let trimmed = ltrim l
   in if isPrefixOf "|||" trimmed || isPrefixOf "--" trimmed
        then findFirstTextOccurrence uri needle (startLine + 1) ls  -- skip comments
        else
          let nc = unpack needle
              cols = findWordOccurrences nc (unpack l)
           in case cols of
                (c :: _) => pure $ Just $ MkLocation uri
                  (MkRange (MkPosition startLine c)
                           (MkPosition startLine (c + cast (length needle))))
                [] => findFirstTextOccurrence uri needle (startLine + 1) ls

mkLocation' : Ref Ctxt Defs
           => Ref LSPConf LSPConfiguration
           => OriginDesc -> (Int, Int) -> (Int, Int) -> Core (Maybe Location)
mkLocation' origin (sline, scol) (eline, ecol) = do
  defs <- get Ctxt
  let PhysicalIdrSrc modIdent = origin
    | _ => logD GotoDefinition "Origin doesn't have an Idris file attached to it \{show origin}" >> pure Nothing
  let wdir = defs.options.dirs.working_dir
  let pkg_dirs = filter (/= ".") (defs.options.dirs.extra_dirs ++ defs.options.dirs.package_dirs)
  let exts = show <$> listOfExtensions
  Just fname_abs <- catch
      (Just . (wdir </>) <$> nsToSource replFC modIdent) -- Try local source first
      -- if not found, try looking for the file amongst the loaded packages.
      (const $ firstAvailable $ do
        pkg_dir <- pkg_dirs
        -- Assume that if the package dir is relative, then it must be relative to
        -- the working directory of the running Idris2 instance.
        let pkg_dir_abs = ifThenElse (isRelative pkg_dir) (wdir </> pkg_dir) pkg_dir
        ext <- exts
        pure (pkg_dir_abs </> toPath modIdent <.> ext))
    | _ => logD GotoDefinition "Can't find file for module \{show modIdent}" >> pure Nothing

  let fname_abs_uri = "file://\{systemPathToURIPath fname_abs}"

  -- Escape is needed, filename may contain characters reserved in URI, like whitespace
  let Right uri = escapeAndParseURI fname_abs_uri
    | Left err => do logE GotoDefinition "URI parse error: \{err} \{show (fname_abs_uri, sline, scol)}"
                     pure Nothing

  pure $ Just $ MkLocation uri (MkRange (MkPosition sline scol) (MkPosition eline ecol))

export
mkLocation : Ref Ctxt Defs
          => Ref LSPConf LSPConfiguration
          => FC -> Core (Maybe Location)
mkLocation (MkFC f s e) = mkLocation' f s e
mkLocation (MkVirtualFC f s e) = mkLocation' f s e
mkLocation _ = pure Nothing

-- The elaborated LHS stores the location of the function head separately
-- from the whole checked clause or the doc comment on its declaration.
clauseHead : Ref Ctxt Defs => Name -> GlobalDef -> Core (Maybe NonEmptyFC)
clauseHead name def = case def.definition of
  PMDef _ _ _ _ clauses => firstHead clauses
  _ => pure Nothing
  where
    firstHead : List (vs : Scope ** (Env Term vs, Term vs, Term vs)) ->
                Core (Maybe NonEmptyFC)
    firstHead [] = pure Nothing
    firstHead ((_ ** (_, lhs, _)) :: rest) = case getFn lhs of
      Ref fc _ n => do
        fullName <- getFullName n
        case isConcreteFC fc of
          Just loc => if fullName == name && startPos loc < endPos loc
                        then pure (Just loc)
                        else firstHead rest
          Nothing => firstHead rest
      _ => firstHead rest

navigationMetadata : Ref Ctxt Defs => Ref MD Metadata => FC -> Core Metadata
navigationMetadata fc = do
  current <- get MD
  let Just target = isConcreteFC fc
    | Nothing => pure current
  if origin target == current.sourceIdent
    then pure current
    else case origin target of
      PhysicalIdrSrc moduleName =>
        catch (do source <- nsToSource replFC moduleName
                  file <- getTTCFileName source "ttm"
                  readMetadata file)
              (const (pure current))
      _ => pure current

nameToken : Metadata -> Name -> NonEmptyFC -> Maybe NonEmptyFC
nameToken meta name bounds =
  map fst $ find (\(loc, n) => n == name && origin loc == origin bounds
                           && within (startPos loc) bounds && within (endPos loc) bounds
                           && startPos loc < endPos loc) (toList meta.nameLocMap)

clauseLocation : Metadata -> Name -> Maybe NonEmptyFC
clauseLocation meta name = head' $ sortBy (\x, y => compare (startPos x) (startPos y)) $
  mapMaybe (\(bounds, _, lhs) => if headName lhs == Just name
                                  then nameToken meta name bounds
                                  else Nothing) meta.lhsApps
  where
    headName : Term vars -> Maybe Name
    headName (Bind _ _ _ body) = headName body
    headName (App _ fn _) = headName fn
    headName (Ref _ _ n) = Just n
    headName _ = Nothing

-- Saved metadata does not always retain clause heads (lhsApps primarily
-- records clauses with holes). For a prefix declaration, use the first
-- occurrence of the resolved name at the signature's indentation, stopping
-- at the next declaration at that indentation or farther left.
prefixClauseLocation : Metadata -> Name -> Maybe NonEmptyFC
prefixClauseLocation meta name = do
  (bounds, _) <- find (\(_, (n, _, _)) => n == name) meta.tydecls
  signature <- nameToken meta name bounds
  let nextDeclarations = filter (\loc => origin loc == origin bounds
                       && startPos loc > endPos bounds
                       && startCol loc <= startCol signature) (map fst meta.tydecls)
  let beforeNext = \loc => all (\next => startPos loc < startPos next) nextDeclarations
  map fst $ find (\(loc, n) => n == name && origin loc == origin bounds
                             && startLine loc > endLine bounds
                             && startCol loc == startCol signature
                             && startPos loc < endPos loc
                             && beforeNext loc) (toList meta.nameLocMap)

declarationLocation : Ref Ctxt Defs
                   => Ref LSPConf LSPConfiguration
                   => Metadata -> Name -> GlobalDef -> Core (Maybe Location)
declarationLocation meta name def = do
  let Just bounds = map fst (find (\(_, (n, _, _)) => n == name) meta.tydecls)
                      <|> isConcreteFC def.location
    | Nothing => mkLocation def.location
  mkLocation $ justFC $ fromMaybe bounds (nameToken meta name bounds)

gotoImportDefinition : Ref Ctxt Defs
                    => Ref MD Metadata
                    => Ref LSPConf LSPConfiguration
                    => DocumentURI -> (line : Int) -> (col : Int) -> Core (Maybe Location)
gotoImportDefinition uri line col = do
  Just content <- gets LSPConf (map snd . lookup uri . virtualDocuments)
    | Nothing => do logD GotoDefinition "No virtual document for \{show uri}"
                    pure Nothing
  let (_, rest) = splitAt (cast line) (lines content)
  let Just importLine = Data.List.head' rest
    | Nothing => pure Nothing
  -- Parse the module name out of the import line so goto works from anywhere
  -- on the line (import keyword, whitespace, or the module name itself).
  -- Handles: import Foo.Bar, import public Foo.Bar, import Foo.Bar as F
  let ws = words importLine
  let Just modStr = case ws of
        ("import" :: "public" :: mn :: _) => Just mn
        ("import" :: mn :: _)             => Just mn
        _                                 => Nothing
    | Nothing => do logD GotoDefinition "Not an import line: \{importLine}"
                    pure Nothing
  let modIdent = nsAsModuleIdent (mkNamespace modStr)
  logI GotoDefinition "Resolving import module \{modStr}"
  mkLocation' (PhysicalIdrSrc modIdent) (0, 0) (0, 0)

-- Pi-bound variables can be recorded at the span of their type annotation.
-- If a simple annotation has overwritten its own name, the typed metadata
-- still identifies the exact global reference there.
navigationName : Ref Ctxt Defs => Ref MD Metadata => Ref ROpts REPLOpts =>
                 Position -> NonEmptyFC -> Name -> Core (Maybe Name)
navigationName pos bounds name@(UN _) = do
  bindings <- gets MD bindingLocs
  if not ((bounds, name) `elem` bindings) then pure (Just name) else do
    let spelling = identifierAtPosition pos !getSource
    if spelling == show (dropNS name) then pure (Just name) else do
      typed <- findTypeAt (\loc, (n, _, _) => loc == bounds && n == name)
      case typed of
        Just (_, _, Ref _ _ ref) => do
          full <- getFullName ref
          pure (Just (if spelling == show (dropNS full) then full else name))
        -- Primitive types have no source declaration. The recorded name
        -- belongs to the binder, whose span also covers this annotation.
        Just (_, _, PrimVal _ (PrT primitive)) =>
          pure (if spelling == show primitive then Nothing else Just name)
        _ => pure (Just name)
navigationName _ _ name = pure (Just name)

export
gotoDefinition : Ref Ctxt Defs
              => Ref MD Metadata
              => Ref LSPConf LSPConfiguration
              => Ref ROpts REPLOpts
              => DefinitionParams -> Core (Maybe Location)
gotoDefinition params = do
  logI GotoDefinition "Checking for \{show params.textDocument.uri} at \{show params.position}"
  -- Check actual doc
  Just (actualUri, _) <- gets LSPConf openFile
    | Nothing => logE GotoDefinition "No open file" >> pure Nothing
  let True = actualUri == params.textDocument.uri
      | False => do
          logD GotoDefinition "Expected request for the currently opened file \{show actualUri}, instead received \{show params.textDocument.uri}"
          pure Nothing

  let line = params.position.line
  let col  = params.position.character

  nameLocs <- gets MD nameLocMap
  let Just (bounds, recorded) = findPointInTreeLoc (line, col) nameLocs
    | Nothing => do
        logD GotoDefinition "No name in nameLocMap at \{show line}:\{show col}"
        -- Check if cursor is on a let-binding or pattern-match binding.
        -- If so, the cursor IS the definition site — return current position.
        src <- getSource
        let srcLines = lines src
        let lineStr = case drop (cast {to = Nat} line) srcLines of
                        (l :: _) => l; [] => ""
        let trimmed = ltrim lineStr
        if isPrefixOf "let " trimmed
          then do
            logD GotoDefinition "Cursor is on a let-binding, returning current position"
            pure $ Just $ MkLocation params.textDocument.uri
              (MkRange (MkPosition line col) (MkPosition line col))
          else do
            logD GotoDefinition "Trying import resolution"
            gotoImportDefinition params.textDocument.uri line col
  Just name <- navigationName params.position bounds recorded
    | Nothing => pure Nothing
  logI GotoDefinition "Found name \{show name}"

  Nothing <- findTypeAt $ anyWithName name $ within (line, col)
    | Just _ => do
        -- Local variable: find its binding site
        logD GotoDefinition "\{show name} is a local name, searching for binding site"
        -- First try: compiler-recorded binding location (most accurate)
        mBindFC <- findBindingLoc name
        case mBindFC of
          Just bfc => do
            logI GotoDefinition "Found binding site for local \{show name} (compiler metadata)"
            mkLocation (justFC bfc)
          Nothing => do
            -- Fallback: text-based search for the first occurrence in the function
            logD GotoDefinition "No compiler binding loc, trying text search"
            src <- getSource
            let fileLines = lines src
            let funcSpan = findFunctionSpan fileLines line
            let sn = show (dropNS name)
            case funcSpan of
              Nothing => pure Nothing
              Just (fs, fe) => do
                let spanLines = take (cast (fe - fs + 1)) (drop (cast fs) fileLines)
                findFirstTextOccurrence params.textDocument.uri sn fs spanLines

  context <- gets Ctxt gamma
  Just globalDef <- lookupCtxtExact name context
    | Nothing => logD GotoDefinition "\{show name} is not in the global context" >> pure Nothing
  logI GotoDefinition "Found definition of \{show name}"

  meta <- navigationMetadata globalDef.location
  case clauseLocation meta name of
    Just loc => mkLocation (justFC loc)
    Nothing => case !(clauseHead name globalDef) of
      Just loc => mkLocation (justFC loc)
      Nothing => case prefixClauseLocation meta name of
        Just loc => mkLocation (justFC loc)
        Nothing => declarationLocation meta name globalDef

||| Goto declaration: jump to the type signature.
||| For globals, finds the type declaration in tydecls metadata.
||| For locals, same as goto-definition (binding site).
export
gotoDeclaration : Ref Ctxt Defs
               => Ref MD Metadata
               => Ref LSPConf LSPConfiguration
               => Ref ROpts REPLOpts
               => DeclarationParams -> Core (Maybe Location)
gotoDeclaration params = do
  let line = params.position.line
  let col  = params.position.character
  logI GotoDefinition "Declaration check at \{show line}:\{show col}"

  Just (actualUri, _) <- gets LSPConf openFile
    | Nothing => pure Nothing
  let True = actualUri == params.textDocument.uri
    | False => pure Nothing

  nameLocs <- gets MD nameLocMap
  let Just (bounds, recorded) = findPointInTreeLoc (line, col) nameLocs
    | Nothing => pure Nothing
  Just name <- navigationName params.position bounds recorded
    | Nothing => pure Nothing
  logI GotoDefinition "Declaration: found name \{show name}"

  -- Check if it's a global name
  context <- gets Ctxt gamma
  case !(lookupCtxtExact name context) of
    Just globalDef => declarationLocation !(navigationMetadata globalDef.location) name globalDef
    Nothing => do
      -- Local: find the enclosing function and jump to its type signature
      logD GotoDefinition "\{show name} is local, finding enclosing function declaration"
      src <- getSource
      let fileLines = lines src
      let funcSpan = findFunctionSpan fileLines line
      case funcSpan of
        Nothing => pure Nothing
        Just (fs, fe) =>
          -- Find the type sig line within this function span
          case findSigLine fs fe fileLines of
            Just sigLn => do
              logI GotoDefinition "Found enclosing declaration at line \{show sigLn}"
              -- Search all type sig lines (sigLn to end of span) for the name
              let sn = show (dropNS name)
              let sigLines = take (cast (fe - sigLn + 1)) (drop (cast sigLn) fileLines)
              -- Use findFirstTextOccurrence which skips comments
              findFirstTextOccurrence params.textDocument.uri sn sigLn sigLines
            Nothing => pure Nothing
