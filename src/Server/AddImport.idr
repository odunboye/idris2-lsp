module Server.AddImport

import Core.Binary
import Core.Context
import Core.Core
import Core.Directory
import Core.Env
import Core.FC
import Core.Name
import Core.Unify
import Data.List
import Data.SortedMap
import Data.SortedSet
import Data.String
import Idris.Pretty
import Idris.ProcessIdr
import Idris.REPL.Opts
import Idris.Resugar
import Idris.Syntax
import Idris.Syntax.TTC
import Language.LSP.Message
import Language.LSP.Utils
import Language.JSON
import Libraries.Data.NameMap
import Libraries.Data.WithDefault
import Server.Configuration
import Server.Utils
import System.Directory
import System.Path

%default covering

-- A search starts on demand and only walks the active package's TTC roots.
ttcModules : String -> List String -> Nat -> Core (List (ModuleIdent, String))
ttcModules dir components Z = pure []
ttcModules dir components (S depth) = do
  Right entries <- coreLift $ listDir dir | Left _ => pure []
  map concat $ traverse visit (sort entries)
  where
    visit : String -> Core (List (ModuleIdent, String))
    visit entry = do
      let path = dir </> entry
      if isSuffixOf ".ttc" entry
        then pure [(unsafeFoldModuleIdent (pack (take (minus (length (unpack entry)) 4)
                                             (unpack entry)) :: components), path)]
        else if isPrefixOf "." entry
           then pure []
           else ttcModules path (entry :: components) depth

exactExports : List Name -> (ModuleIdent, String) -> Core (List (Name, String))
exactExports wanted (mod, artifact) = catch scan (const (pure []))
  where
    scan : Core (List (Name, String))
    scan = do
      c <- newRef Ctxt !initDefs
      u <- newRef UST initUState
      s <- newRef Syn initSyntax
      Just (syntax, _, _) <- readFromTTC {extra = SyntaxInfo}
                               False EmptyFC True artifact mod (miAsNamespace mod)
        | Nothing => pure []
      put Syn syntax
      defs <- get Ctxt
      let candidates = filter (\name => isUserName name && (dropNS name `elem` wanted))
                              (NameMap.keys (namesResolvedAs defs.gamma))
      map catMaybes $ traverse (\name => do
        Just def <- lookupCtxtExact name defs.gamma | Nothing => pure Nothing
        if collapseDefault def.visibility == Private
           then pure Nothing
           else do
             let ty = show (prettyTerm !(resugar [] def.type))
             pure (Just (dropNS name, ty))) candidates

positionKey : Position -> (Int, Int)
positionKey pos = (pos.line, pos.character)

overlaps : Range -> Diagnostic -> Bool
overlaps range diagnostic =
  positionKey range.start <= positionKey diagnostic.range.end &&
  positionKey diagnostic.range.start <= positionKey range.end

importEdit : Module -> String -> ModuleIdent -> TextEdit
importEdit header source mod =
  let line = maybe 0 (\fc => endLine fc + 1) (isNonEmptyFC header.headerLoc)
      atEOF = line >= cast (length (lines source)) && not (isSuffixOf "\n" source)
      pos = if atEOF
               then MkPosition (line - 1) (cast (length (unpack (fromMaybe "" (last' (lines source))))))
               else MkPosition line 0
      newline = if isInfixOf "\r\n" source then "\r\n" else "\n"
   in MkTextEdit (MkRange pos pos)
        ((if atEOF then newline else "") ++ "import " ++ show mod ++ newline)

export
addImportActions : Ref LSPConf LSPConfiguration =>
                   Ref Ctxt Defs =>
                   Ref ROpts REPLOpts =>
                   InitializeParams -> CodeActionParams -> Core (List CodeAction)
addImportActions conf params = do
  let uri = params.textDocument.uri
  let True = fromMaybe False (conf.capabilities.workspace >>= .workspaceEdit >>= .documentChanges)
    | False => pure []
  Just (version, source) <- gets LSPConf (lookup uri . virtualDocuments) | Nothing => pure []
  True <- gets LSPConf (contains uri . synchronizedDocuments) | False => pure []
  candidates <- filter (\(_, _, diagnostic) => overlaps params.range diagnostic) <$>
                   gets LSPConf unresolvedImports
  if null candidates then pure [] else do
    let filename = uriPathToSystemPath uri.path
    if not (isSuffixOf ".idr" filename) then pure [] else do
      live <- get Ctxt
      header <- catch (do initial <- initDefs
                          c <- newRef Ctxt (the Defs ({options := live.options} initial))
                          origin <- ctxtPathToNS {c} filename
                          Just <$> readHeaderSource {c} filename origin source)
                      (const (pure Nothing))
      Just header <- pure header | Nothing => pure []
      let pending = mapMaybe (\(mod, name, diagnostic) =>
                        if mod == header.moduleNS then Just (name, diagnostic) else Nothing) candidates
      let wanted = nub (map fst pending)
      if null wanted then pure [] else do
        roots <- gets LSPConf importRoots
        modules <- nubBy (\a, b => fst a == fst b) . concat <$>
                     traverse (\root => ttcModules root [] 32) roots
        let imported = header.moduleNS :: map path header.imports
        let available = filter (\(mod, _) => not (mod `elem` imported)) modules
        map concat $ traverse (\candidate@(mod, _) => do
          matches <- exactExports wanted candidate
          pure $ mapMaybe (\(name, ty) => do
            diagnostic <- lookup name pending
            let edit = importEdit header source mod
            let document = MkOptionalVersionedTextDocumentIdentifier uri (Just version)
            let changed = MkTextDocumentEdit document [make edit]
            pure $ MkCodeAction
              { title = "Add import " ++ show mod ++ " (" ++ show name ++ " : " ++ ty ++ ")"
              , kind = Just QuickFix
              , diagnostics = Just [diagnostic]
              , isPreferred = Nothing
              , disabled = Nothing
              , edit = Just (MkWorkspaceEdit Nothing (Just [make changed]) Nothing)
              , command = Nothing
              , data_ = Nothing
              }) (nub matches)) available
