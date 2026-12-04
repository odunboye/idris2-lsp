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
import Language.LSP.VirtualDocument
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

matchingExports : (Name -> Bool) -> (ModuleIdent, String) -> Core (List (Name, String))
matchingExports matches (mod, artifact) = catch scan (const (pure []))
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
      let candidates = filter (\name => isUserName name && matches (dropNS name))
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

readImportHeader : Ref Ctxt Defs => Ref ROpts REPLOpts =>
                   URI -> String -> Core (Maybe Module)
readImportHeader uri source = do
  let filename = uriPathToSystemPath uri.path
  if not (isSuffixOf ".idr" filename) then pure Nothing else do
    live <- get Ctxt
    catch (do initial <- initDefs
              c <- newRef Ctxt (the Defs ({options := live.options} initial))
              origin <- ctxtPathToNS {c} filename
              Just <$> readHeaderSource {c} filename origin source)
          (const (pure Nothing))

importModules : Ref LSPConf LSPConfiguration => Core (List (ModuleIdent, String))
importModules = do
  roots <- gets LSPConf importRoots
  nubBy (\a, b => fst a == fst b) . concat <$>
    traverse (\root => ttcModules root [] 32) roots

allowName : ModuleIdent -> Name -> Import -> Maybe Import
allowName mod name imp = do
  guard (imp.path == mod)
  case imp.spec of
    Explicit names =>
      if any (\(original, alias) => dropNS original == name || map dropNS alias == Just name) names
        then Nothing
        else Just ({spec := Explicit (names ++ [(name, Nothing)])} imp)
    Hiding names =>
      let remaining = filter (\n => dropNS n /= name) names in
      if length remaining == length names then Nothing
         else Just ({spec := if null remaining then Unrestricted else Hiding remaining} imp)
    Unrestricted => Nothing

editImport : String -> Name -> ModuleIdent -> Import -> Maybe TextEdit
editImport source name mod imp = do
  updated <- allowName mod name imp
  fc <- isNonEmptyFC imp.loc
  -- Rewriting the parsed import preserves aliases and selections. Keep
  -- comments and unusual multiline formatting under the user's control.
  guard (startLine fc == endLine fc)
  line <- head' (drop (cast (startLine fc)) (lines source))
  guard (not (isInfixOf "{-" line))
  pure (MkTextEdit (cast fc) (show updated))

importChange : Module -> String -> ModuleIdent -> Name -> Maybe (String, TextEdit)
importChange header source mod name =
  case filter (\imp => imp.path == mod) header.imports of
    [] => Just ("Add import " ++ show mod, importEdit header source mod)
    [imp] => map ("Import " ++ show name ++ " from " ++ show mod,) (editImport source name mod imp)
    _ => Nothing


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
    Just header <- readImportHeader uri source | Nothing => pure []
    let pending = mapMaybe (\(mod, name, diagnostic) =>
                      if mod == header.moduleNS then Just (name, diagnostic) else Nothing) candidates
    let wanted = nub (map fst pending)
    if null wanted then pure [] else do
      modules <- importModules
      let available = filter (\(mod, _) => mod /= header.moduleNS) modules
      map concat $ traverse (\candidate@(mod, _) => do
        matches <- matchingExports (`elem` wanted) candidate
        pure $ mapMaybe (\(name, ty) => do
          diagnostic <- lookup name pending
          (title, edit) <- importChange header source mod name
          let document = MkOptionalVersionedTextDocumentIdentifier uri (Just version)
          let changed = MkTextDocumentEdit document [make edit]
          pure $ MkCodeAction
            { title = title ++ " (" ++ show name ++ " : " ++ ty ++ ")"
            , kind = Just QuickFix
            , diagnostics = Just [diagnostic]
            , isPreferred = Nothing
            , disabled = Nothing
            , edit = Just (MkWorkspaceEdit Nothing (Just [make changed]) Nothing)
            , command = Nothing
            , data_ = Nothing
            }) (nub matches)) available

export
autoImportItems : Ref LSPConf LSPConfiguration =>
                  Ref Ctxt Defs => Ref ROpts REPLOpts =>
                  CompletionParams -> Core (List CompletionItem)
autoImportItems params = do
  -- Avoid scanning installed modules on automatic continuation requests.
  let Just Invoked = map triggerKind params.context | _ => pure []
  let uri = params.textDocument.uri
  Just (_, source) <- gets LSPConf (lookup uri . virtualDocuments) | Nothing => pure []
  let word = identifierAtPosition params.position source
  let True = length (unpack word) >= 3 && all isAlphaNum (unpack word) | False => pure []
  Just line <- pure (head' (drop (cast params.position.line) (lines source))) | Nothing => pure []
  let False = any (`isInfixOf` line) (the (List String) ["--", "{-", "\""]) | True => pure []
  Just header <- readImportHeader uri source | Nothing => pure []
  let True = maybe True (\fc => endLine fc < params.position.line)
                        (isNonEmptyFC header.headerLoc) | False => pure []
  modules <- importModules
  let imported = header.moduleNS :: map path header.imports
  let available = filter (\(mod, _) => not (mod `elem` imported)) modules
  candidates <- map concat $ traverse (\candidate@(mod, _) => do
     matches <- matchingExports (isPrefixOf word . show) candidate
     pure $ map (\(name, ty) =>
       MkCompletionItem (show name) Nothing Nothing
         (Just (show mod ++ " · " ++ ty)) Nothing Nothing Nothing
         (Just ("~" ++ show name)) (Just (show name)) (Just (show name))
         Nothing Nothing Nothing (Just [importEdit header source mod])
         Nothing Nothing Nothing) (nub matches)) available
  pure (take 20 candidates)

duplicates : List String -> List Import -> List Import
duplicates seen [] = []
duplicates seen (imp :: rest) =
  if show imp `elem` seen
     then imp :: duplicates seen rest
     else duplicates (show imp :: seen) rest

export
removeDuplicateImports : Ref LSPConf LSPConfiguration =>
                         Ref Ctxt Defs => Ref ROpts REPLOpts =>
                         InitializeParams -> CodeActionParams -> Core (List CodeAction)
removeDuplicateImports conf params = do
  let kind = SourceOrganizeImport
  let True = maybe True (\kinds => (kind `elem` kinds) || (Source `elem` kinds))
                        params.context.only | False => pure []
  let True = fromMaybe False (conf.capabilities.workspace >>= .workspaceEdit >>= .documentChanges)
    | False => pure []
  let uri = params.textDocument.uri
  Just (version, source) <- gets LSPConf (lookup uri . virtualDocuments) | Nothing => pure []
  True <- gets LSPConf (contains uri . synchronizedDocuments) | False => pure []
  Just header <- readImportHeader uri source | Nothing => pure []
  let edits = mapMaybe (\imp => do
       fc <- isNonEmptyFC imp.loc
       guard (startLine fc == endLine fc)
       line <- head' (drop (cast (startLine fc)) (lines source))
       guard (trim line == show imp)
       guard (endLine fc + 1 < cast (length (lines source)) || isSuffixOf "\n" source)
       let pos = MkPosition (startLine fc) 0
       let next = MkPosition (endLine fc + 1) 0
       pure (make (MkTextEdit (MkRange pos next) ""))) (duplicates [] header.imports)
  if null edits then pure [] else do
    let document = MkOptionalVersionedTextDocumentIdentifier uri (Just version)
    let changed = MkTextDocumentEdit document edits
    pure [MkCodeAction
      { title = "Remove duplicate imports"
      , kind = Just kind
      , diagnostics = Nothing
      , isPreferred = Nothing
      , disabled = Nothing
      , edit = Just (MkWorkspaceEdit Nothing (Just [make changed]) Nothing)
      , command = Nothing
      , data_ = Nothing
      }]
