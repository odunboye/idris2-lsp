||| Functions for the processing of received request and
||| notifications.
|||
||| (C) The Idris Community, 2021
module Server.ProcessMessage

import Core.Context
import Core.Core
import Core.Directory
import Core.InitPrimitives
import Core.Env
import Core.Metadata
import Core.Options
import Core.UnifyState
import Data.List
import Data.List1
import Data.OneOf
import Data.SortedMap
import Data.SortedSet
import Data.String
import Idris.Doc.String
import Idris.Error
import Idris.IDEMode.Holes
import Idris.ModTree
import Idris.Package
import Idris.Pretty
import Idris.ProcessIdr
import Idris.REPL
import Idris.REPL.Opts
import Idris.Resugar
import Idris.Syntax
import Language.JSON
import Language.LSP.BrowseNamespace
import Language.LSP.CodeAction
import Language.LSP.CodeAction.AddClause
import Language.LSP.CodeAction.CaseSplit
import Language.LSP.CodeAction.ExprSearch
import Language.LSP.CodeAction.GenerateDef
import Language.LSP.CodeAction.GenerateDefNext
import Language.LSP.CodeAction.Intro
import Language.LSP.CodeAction.MakeCase
import Language.LSP.CodeAction.MakeLemma
import Language.LSP.CodeAction.MakeWith
import Language.LSP.CodeAction.RefineHole
import Language.LSP.Completion.Handler
import Language.LSP.Completion.Info
import Language.LSP.Definition
import Language.LSP.DocumentHighlight
import Language.LSP.DocumentSymbol
import Language.LSP.CallHierarchy
import Language.LSP.CodeLens
import Language.LSP.FoldingRange
import Language.LSP.InlayHint
import Language.LSP.WorkspaceSymbol
import Language.LSP.Message
import Language.LSP.Metavars
import Language.LSP.References
import Language.LSP.Rename
import Language.LSP.SignatureHelp
import Language.LSP.Utils
import Language.LSP.Severity
import Libraries.Data.List.Extra
import Libraries.Data.PosMap
import Libraries.Data.String.Extra
import Libraries.Data.Version
import Libraries.Utils.Path
import Parser.Unlit
import Server.Capabilities
import Server.DocumentText
import Server.Formatting
import Server.Configuration
import Server.Diagnostics
import Server.Folders
import Server.Log
import Server.QuickFix
import Server.AddImport
import Server.Response
import Server.SemanticTokens
import Server.Utils
import System
import System.Clock
import System.Directory
import System.File

||| Mostly copied from Idris.REPL.displayResult.
partial
replResultToDoc : Ref Ctxt Defs
               => Ref UST UState
               => Ref Syn SyntaxInfo
               => Ref MD Metadata
               => Ref ROpts REPLOpts
               => REPLResult -> Core (Doc IdrisAnn)
replResultToDoc (REPLError err) = pure err
replResultToDoc (Evaluated x Nothing) = pure (prettyTerm x)
replResultToDoc (Evaluated x (Just y)) = pure (prettyTerm x <++> colon <++> code (prettyTerm y))
replResultToDoc (Printed xs) = pure xs
replResultToDoc (TermChecked x y) = pure (prettyTerm x <++> colon <++> code (prettyTerm y))
replResultToDoc (FileLoaded x) = pure (reflow "Loaded file" <++> pretty0 x)
replResultToDoc (ModuleLoaded x) = pure (reflow "Imported module" <++> pretty0 x)
replResultToDoc (ErrorLoadingModule x err) = pure $ reflow "Error loading module" <++> pretty0 x <+> colon <++> !(perror err)
replResultToDoc (ErrorLoadingFile x err) = pure (reflow "Error loading file" <++> pretty0 x <+> colon <++> pretty0 (show err))
replResultToDoc (ErrorsBuildingFile x errs) = pure (reflow "Error(s) building file" <++> pretty0 x) -- messages already displayed while building
replResultToDoc NoFileLoaded = pure (reflow "No file can be reloaded")
replResultToDoc (CurrentDirectory dir) = pure (reflow "Current working directory is" <++> dquotes (pretty0 dir))
replResultToDoc CompilationFailed = pure (reflow "Compilation failed")
replResultToDoc (Compiled f) = pure (pretty0 "File" <++> pretty0 f <++> pretty0 "written")
replResultToDoc (ProofFound x) = pure (prettyTerm x)
replResultToDoc (Missed cases) = pure $ vsep (handleMissing <$> cases)
replResultToDoc (CheckedTotal xs) = pure (vsep (map (\(fn, tot) => pretty0 fn <++> pretty0 "is" <++> pretty0 tot) xs))
replResultToDoc (LogLevelSet Nothing) = pure (reflow "Logging turned off")
replResultToDoc (LogLevelSet (Just k)) = pure (reflow "Set log level to \{show k}")
replResultToDoc (ConsoleWidthSet (Just k)) = pure (reflow "Set consolewidth to \{show k}")
replResultToDoc (ConsoleWidthSet Nothing) = pure (reflow "Set consolewidth to auto")
replResultToDoc (ColorSet b) = pure (reflow (if b then "Set color on" else "Set color off"))
replResultToDoc (VersionIs x) = pure (pretty0 (showVersion True x))
replResultToDoc (RequestedHelp) = pure (pretty0 displayHelp)
replResultToDoc (RequestedDetails details) = pure (pretty0 details)
replResultToDoc (Edited (DisplayEdit Empty)) = pure (pretty0 "")
replResultToDoc (Edited (DisplayEdit xs)) = pure xs
replResultToDoc (Edited (EditError x)) = pure x
replResultToDoc (Edited (MadeLemma lit name pty pappstr)) = pure $ pretty0 (relit lit (show name ++ " : " ++ show pty ++ "\n") ++ pappstr)
replResultToDoc (Edited (MadeWith lit wapp)) = pure $ pretty0 $ showSep "\n" (map (relit lit) wapp)
replResultToDoc (Edited (MadeCase lit cstr)) = pure $ pretty0 $ showSep "\n" (map (relit lit) cstr)
replResultToDoc (Edited (MadeIntro is)) = pure $ pretty0 $ showSep "\n" (toList is)
replResultToDoc (OptionsSet opts) = pure (vsep (pretty0 <$> opts))
replResultToDoc Done = pure ""
replResultToDoc (Executed _) = pure ""
replResultToDoc DefDeclared = pure ""
replResultToDoc Exited = pure ""
-- Would be nice to preserve colours in the future, but
-- sending ansi codes over the socket is a probably a no-go.
replResultToDoc (PrintedDoc doc) = pure (unAnnotate doc)

displayType : Ref Ctxt Defs
           => Ref Syn SyntaxInfo
           => Defs -> (Name, Int, GlobalDef) -> Core (Doc IdrisAnn)
displayType defs (n, i, gdef) =
  maybe (do tm <- resugar [] =<< normaliseHoles defs [] (type gdef)
            pure (pretty0 !(aliasName (fullname gdef)) <++> colon <++> prettyTerm tm))
        (\num => reAnnotate Syntax <$> prettyHole defs [] n num (type gdef))
        (isHole gdef)

displayTerm : Ref Ctxt Defs
           => Ref Syn SyntaxInfo
           => Defs -> ClosedTerm -> Core (Doc IdrisAnn)
displayTerm defs = map prettyTerm . (resugar [] <=< normaliseHoles defs [])

processSettings : Ref Ctxt Defs => Ref LSPConf LSPConfiguration => JSON -> Core ()
processSettings (JObject xs) = do
  case lookup "logFile" xs of
       Just (JString fname) => changeLogFile fname
       Just _ => logE Configuration "Incorrect type for log file location, expected string"
       Nothing => pure ()
  case lookup "longActionTimeout" xs of
       Just (JNumber v) => do
         setSearchTimeout (cast v)
         logI Configuration "Long action timeout set to \{show $ cast {to = Int} v}"
       Just _ => logE Configuration "Incorrect type for long action timeout, expected number"
       Nothing => pure ()
  case lookup "maxCodeActionResults" xs of
       Just (JNumber v) => do
         update LSPConf ({ searchLimit := integerToNat (cast v) })
         logI Configuration "Max code action results set to \{show $ cast {to = Int} v}"
       Just _ => logE Configuration "Incorrect type for max code action results, expected number"
       Nothing => pure ()
  case lookup "showImplicits" xs of
       Just (JBoolean b) => do
         pp <- getPPrint
         when (pp.showImplicits /= b) $ do
           setPPrint ({ showImplicits := b } pp)
           update LSPConf ({ cachedHovers := empty })
         logI Configuration "Show implicits set to \{show b}"
       Just _ => logE Configuration "Incorrect type for show implicits, expected boolean"
       Nothing => pure ()
  case lookup "fullNamespace" xs of
       Just (JBoolean b) => do
         pp <- getPPrint
         when (pp.fullNamespace /= b) $ do
           setPPrint ({ fullNamespace := b } pp)
           update LSPConf ({ cachedHovers := empty })
         logI Configuration "Full namespace set to \{show b}"
       Just _ => logE Configuration "Incorrect type for full namespace, expected boolean"
       Nothing => pure ()
  case lookup "showMachineNames" xs of
       Just (JBoolean b) => do
         pp <- getPPrint
         when (pp.showMachineNames /= b) $ do
           setPPrint ({ showMachineNames := b } pp)
           update LSPConf ({ cachedHovers := empty })
       Just _ => logE Configuration "Incorrect type for show machine names, expected boolean"
       Nothing => pure ()
  case lookup "logSeverity" xs of
       Just (JString ll) =>
         whenJust (parseSeverity ll) $ \l => update LSPConf ({ logSeverity := l})
       Just _ => logE Configuration "Incorrect type for log severity, expected string"
       Nothing => pure ()
  case lookup "briefCompletions" xs of
      Just (JBoolean b) => update LSPConf ({ briefCompletions := b})
      _ => pure ()
processSettings _ = logE Configuration "Incorrect type for options"

isDirty : Ref LSPConf LSPConfiguration => DocumentURI -> Core Bool
isDirty uri = gets LSPConf (contains uri . dirtyFiles)

isError : Ref LSPConf LSPConfiguration => DocumentURI -> Core Bool
isError uri = gets LSPConf (contains uri . errorFiles)

versionedActions : Ref LSPConf LSPConfiguration =>
                   InitializeParams -> DocumentURI -> List CodeAction -> Core (List CodeAction)
versionedActions conf uri actions = do
  if not !(isDirty uri)
     then pure actions
     else do
       let True = fromMaybe False (conf.capabilities.workspace >>= .workspaceEdit >>= .documentChanges)
             | False => pure []
       Just (version, _) <- gets LSPConf (lookup uri . virtualDocuments)
         | Nothing => pure []
       pure $ mapMaybe (versionAction version) actions
  where
    versionAction : Int -> CodeAction -> Maybe CodeAction
    versionAction version action = do
      edit <- action.edit
      changes <- edit.changes
      [(target, ranges)] <- pure (Data.SortedMap.toList changes)
        | _ => Nothing
      True <- pure (target == uri)
        | False => Nothing
      let document = MkOptionalVersionedTextDocumentIdentifier uri (Just version)
      let changed = MkTextDocumentEdit document (map make ranges)
      pure ({ edit := Just ({ changes := Nothing, documentChanges := Just [make changed] } edit) } action)

holeHover : Ref Ctxt Defs => Ref Syn SyntaxInfo => Ref ROpts REPLOpts =>
            Ref LSPConf LSPConfiguration => DocumentURI -> Position -> Core (Maybe String)
holeHover uri cursor = do
  holes <- metavarsCmd
  let Just hole = find (covers cursor) holes
        | Nothing => pure Nothing
  pure $ Just $ unlines $
    map (\p => p.name ++ " : " ++ p.type) hole.premises ++
    [hole.name ++ " : " ++ hole.type]
  where
    covers : Position -> Metavar -> Bool
    covers pos hole =
      case hole.location of
        Nothing => False
        Just loc => loc.uri == uri &&
                    (loc.range.start.line, loc.range.start.character) <= (pos.line, pos.character) &&
                    (pos.line, pos.character) < (loc.range.end.line, loc.range.end.character)

loadURI : Ref LSPConf LSPConfiguration
       => Ref Ctxt Defs
       => Ref UST UState
       => Ref Syn SyntaxInfo
       => Ref MD Metadata
       => Ref ROpts REPLOpts
       => Ref PostS PostSession
       => InitializeParams -> URI -> Maybe Int -> Core (Either String ())
loadURI conf uri version = do
  logI Server "Loading file \{show uri}"
  defs <- get Ctxt
  let extraDirs = defs.options.dirs.extra_dirs
  update LSPConf { openFile := Nothing, unresolvedImports := [], importRoots := [], errorFiles $= delete uri }
  update ROpts { evalResultName := Nothing }
  resetContext (Virtual Interactive)
  let fpath = uriPathToSystemPath uri.path
  let Just (startFolder, startFile) = splitParent fpath
    | Nothing => do let msg = "Cannot find the parent folder for \{show uri}"
                    logE Server msg
                    pure $ Left msg
  True <- coreLift $ changeDir startFolder
    | False => do let msg = "Cannot change current directory to \{show startFolder}, folder of \{show startFile}"
                  logE Server msg
                  pure $ Left msg
  Right fname <- catch (maybe (Left "Cannot find the ipkg file") Right <$> findIpkg (Just fpath))
                       (pure . Left . show)
    | Left err => do let msg = "Cannot load ipkg file for \{show uri}: \{show err}"
                     logE Server msg
                     pure $ Left msg
  diskResult <- coreLift $ File.ReadWrite.readFile fname
  let disk = either (const Nothing) Just diskResult
  synchronized <- gets LSPConf (contains uri . synchronizedDocuments)
  cached <- gets LSPConf (lookup uri . virtualDocuments)
  let snapshot : Maybe (Int, String) = if synchronized then cached else Nothing
  let Just source = map snd snapshot <|> disk
        | Nothing => do let msg = "Cannot read file at \{show uri}"
                        logE Server msg
                        pure $ Left msg
  let docVersion = version <|> map Builtin.fst snapshot
  let useDisk = disk == Just source
  unless useDisk $ update LSPConf { dirtyFiles $= insert uri }
  unless synchronized $
    update LSPConf { virtualDocuments $= insert uri (fromMaybe 0 docVersion, source) }
  setSource source
  setCurrentElabSource source
  errs <- if not useDisk
             then checkBuffer fname source
             else do
               savedErrors <- catch (buildDeps fname) (pure . singleton)
               -- Preserve metadata for actions on saved modules with errors.
               unless (null savedErrors) $ ignore $ checkBuffer fname source
               pure savedErrors
  setCurrentElabSource source
  unless (null errs) $
    update LSPConf { errorFiles $= insert uri }
  update LSPConf { openFile := Just (uri, fromMaybe 0 docVersion) }
  let caps = (publishDiagnostics <=< textDocument) . capabilities $ conf
  root <- ttcBuildDirectory
  packages <- extraSearchDirectories
  update LSPConf ({ quickfixes := [], unresolvedImports := [], importRoots := root :: packages, cachedActions := empty, cachedHovers := empty })
  traverse_ (findQuickfix caps uri) errs
  defs <- get Ctxt
  session <- getSession
  let warnings = if session.warningsAsErrors then [] else reverse (warnings defs)
  sendDiagnostics caps uri docVersion warnings errs
  defs <- get Ctxt
  put Ctxt ({ options->dirs->extra_dirs := extraDirs } defs)
  update LSPConf {completionCache $= delete uri}
  pure $ Right ()

loadIfNeeded : Ref LSPConf LSPConfiguration
            => Ref Ctxt Defs
            => Ref UST UState
            => Ref Syn SyntaxInfo
            => Ref MD Metadata
            => Ref ROpts REPLOpts
            => Ref PostS PostSession
            => InitializeParams -> URI -> Maybe Int -> Core (Either String ())
loadIfNeeded conf uri version = do
  snapshotVersion <- gets LSPConf (map fst . lookup uri . virtualDocuments)
  let requested = version <|> snapshotVersion
  Just (oldUri, oldVersion) <- gets LSPConf openFile
    | Nothing => loadURI conf uri requested
  if oldUri == uri && maybe True (== oldVersion) requested
     then pure $ Right ()
     else loadURI conf uri requested

withURI : Ref LSPConf LSPConfiguration
       => Ref Ctxt Defs
       => Ref UST UState
       => Ref Syn SyntaxInfo
       => Ref MD Metadata
       => Ref ROpts REPLOpts
       => Ref PostS PostSession
       => InitializeParams
       -> URI -> Maybe Int -> Core (Either ResponseError a) -> Core (Either ResponseError a) -> Core (Either ResponseError a)
withURI conf uri version d k = do
  case !(loadIfNeeded conf uri version) of
       Right () => k
       Left err => do
         logE Server "Error while loading \{show uri}: \{show err}"
         d

||| Guard for requests that requires a successful initialization before being allowed.
whenInitializedRequest : Ref LSPConf LSPConfiguration => (InitializeParams -> Core (Either ResponseError a)) -> Core (Either ResponseError a)
whenInitializedRequest k =
  case !(gets LSPConf initialized) of
       Just conf => k conf
       Nothing => do logE Server "Cannot process requests before initalization"
                     pure $ Left $ serverNotInitialized

||| Guard for requests that cannot be sent after the shutdown protocol.
whenNotShutdownRequest : Ref LSPConf LSPConfiguration => Core (Either ResponseError a) -> Core (Either ResponseError a)
whenNotShutdownRequest k =
  if !(gets LSPConf isShutdown)
     then do logE Server "Cannot process requests after shutdown"
             pure $ Left $ invalidRequest "Server has been shutdown"
     else k

||| whenInitializedRequest + whenNotShutdownRequest
whenActiveRequest : Ref LSPConf LSPConfiguration => (InitializeParams -> Core (Either ResponseError a)) -> Core (Either ResponseError a)
whenActiveRequest = whenNotShutdownRequest . whenInitializedRequest

||| Guard for notifications that requires a successful initialization before being allowed.
whenInitializedNotification : Ref LSPConf LSPConfiguration => (InitializeParams -> Core ()) -> Core ()
whenInitializedNotification k =
  case !(gets LSPConf initialized) of
       Just conf => k conf
       Nothing => do logE Server "Cannot process notification before initialization"
                     sendUnknownResponseMessage $ serverNotInitialized

||| Guard for notifications that cannot be sent after the shutdown protocol.
whenNotShutdownNotification : Ref LSPConf LSPConfiguration => Core () -> Core ()
whenNotShutdownNotification k =
  if !(gets LSPConf isShutdown)
     then do logE Server "Cannot process notifications after shutdown"
             sendUnknownResponseMessage $ invalidRequest "Server has been shutdown"
     else k

||| whenInitializedNotification + whenNotShutdownNotification
whenActiveNotification : Ref LSPConf LSPConfiguration => (InitializeParams -> Core ()) -> Core ()
whenActiveNotification = whenNotShutdownNotification . whenInitializedNotification

formatOps : List (List Char)
formatOps = [unpack "$"]

formattingSource : Ref LSPConf LSPConfiguration => DocumentURI -> Core (Maybe String)
formattingSource uri = do
  True <- gets LSPConf (contains uri . synchronizedDocuments) | False => pure Nothing
  if isSuffixOf ".lidr" uri.path then pure Nothing
    else gets LSPConf (map snd . lookup uri . virtualDocuments)

export
handleRequest :
       Ref LSPConf LSPConfiguration
    => Ref Ctxt Defs
    => Ref UST UState
    => Ref Syn SyntaxInfo
    => Ref MD Metadata
    => Ref ROpts REPLOpts
    => Ref PostS PostSession
    => (method : Method Client Request)
    -> (params : MessageParams method)
    -> Core (Either ResponseError (ResponseResult method))

-- Extract the list of workspace root directories advertised by the client
-- during initialization.  Prefers `workspaceFolders` (multi-root aware
-- clients), falls back to `rootUri`, and otherwise leaves the list empty so
-- the server can still fall back to its own working directory.
rootsFromInitialize : InitializeParams -> List String
rootsFromInitialize params =
  let folders = case params.workspaceFolders of
                  Just (Here fs) => map (\f => uriPathToSystemPath f.uri.path) fs
                  _              => []
      rootUri = case params.rootUri of
                  Here uri => [uriPathToSystemPath uri.path]
                  There _  => []
      explicit = if null folders then rootUri else folders
   in nub explicit

handleRequest Initialize params = do
  logI Channel "Received initialization request"
  whenJust params.initializationOptions processSettings

  let roots = rootsFromInitialize params
  update LSPConf ({ initialized := Just params, workspaceRoots := roots })
  logI Server "Server initialized and configured"
  unless (null roots) $
    logI Server "Workspace roots: \{show roots}"
  pure $ pure $ MkInitializeResult serverCapabilities (Just serverInfo)

handleRequest Shutdown params = do
  logI Channel "Received shutdown request"
  -- In a future multithreaded model, we must guarantee that all pending request are still executed.
  update LSPConf ({ isShutdown := True })
  logI Server "Server ready to be shutdown"
  pure $ pure $ (the (Maybe Null) Nothing)

handleRequest TextDocumentHover params = whenActiveRequest $ \conf => do
  logI Channel "Received hover request for \{show params.textDocument.uri}"
  withURI conf params.textDocument.uri Nothing (pure $ pure $ make $ MkNull) $ do
    Nothing <- gets LSPConf (map snd . head' . searchPos (cast params.position) . cachedHovers)
      | Just hover => do logD Hover "Found cached action"
                         pure $ pure $ make hover

    case !(holeHover params.textDocument.uri params.position) of
      Just goal => pure $ pure $ make $ MkHover (make $ MkMarkupContent PlainText goal) Nothing
      Nothing => normalHover conf
  where
   normalHover : InitializeParams -> Core (Either ResponseError (OneOf [Hover, Null]))
   normalHover conf = do
    defs <- get Ctxt
    nameLocs <- gets MD nameLocMap

    let Just (loc, name) = findPointInTreeLoc (cast params.position) nameLocs
      | Nothing => pure $ pure $ make $ MkNull
    logD Hover "Found name \{show name}"
    -- Lookup the name globally
    globals <- lookupCtxtName name (gamma defs)
    globalResult <- the (Core $ Maybe $ Doc IdrisAnn) $ case globals of
      [] => pure Nothing
      ts => do tys <- traverse (displayType defs) ts
               pure $ Just (vsep tys)
    localResult <- findTypeAt $ anyWithName name $ within (cast params.position)
    line <- case (globalResult, localResult) of
      -- Give precedence to the local name, as it shadows the others
      (_, Just (n, _, type)) => pure $ renderString $ unAnnotateS $ layoutUnbounded $
                                  pretty0 (nameRoot n) <++> colon <++> !(displayTerm defs type)
      (Just globalDoc, Nothing) => pure $ renderString $ unAnnotateS $ layoutUnbounded globalDoc
      (Nothing, Nothing) => pure ""
    let False = null line
      | True => pure $ pure $ make $ MkNull
    let supportsMarkup = maybe False (Markdown `elem`) $ conf.capabilities.textDocument >>= .hover >>= .contentFormat
    let markupContent = the MarkupContent $ if supportsMarkup
                                               then MkMarkupContent Markdown $ "```idris\n\{line}\n```"
                                               else MkMarkupContent PlainText line
    let hover = MkHover (make markupContent) Nothing
    -- TODO consider reenabling hover caching once locations are accurate
    -- update LSPConf ({ cachedHovers $= insert (cast loc, hover) })
    pure $ pure (make hover)

handleRequest TextDocumentDocumentHighlight params = whenActiveRequest $ \conf => do
  logI Channel "Received documentHighlight request for \{show params.textDocument.uri}"
  withURI conf params.textDocument.uri Nothing (pure $ pure $ make MkNull) $ do
    highlights <- documentHighlights params
    pure $ pure $ make highlights

handleRequest TextDocumentReferences params = whenActiveRequest $ \conf => do
  logI Channel "Received findReferences request for \{show params.textDocument.uri}"
  withURI conf params.textDocument.uri Nothing (pure $ pure $ make MkNull) $ do
    refs <- findReferences params
    pure $ pure $ make refs

handleRequest TextDocumentPrepareRename params = whenActiveRequest $ \conf => do
  logI Channel "Received prepareRename request for \{show params.textDocument.uri}"
  False <- isDirty params.textDocument.uri
    | True => pure $ pure $ make MkNull
  withURI conf params.textDocument.uri Nothing (pure $ pure $ make MkNull) $ do
    Just (range, placeholder) <- prepareRename params
      | Nothing => pure $ pure $ make MkNull
    pure $ pure $ make $ MkPrepareRenamePlaceholderResponse { range, placeholder }

handleRequest TextDocumentRename params = whenActiveRequest $ \conf => do
  logI Channel "Received rename request for \{show params.textDocument.uri}"
  False <- isDirty params.textDocument.uri
    | True => do logW Rename "\{show params.textDocument.uri} has unsaved changes, cannot complete the request"
                 pure $ pure $ make MkNull
  withURI conf params.textDocument.uri Nothing (pure $ pure $ make MkNull) $ do
    Just edit <- rename params
      | Nothing => pure $ pure $ make MkNull
    pure $ pure $ make edit

handleRequest TextDocumentDefinition params = whenActiveRequest $ \conf => do
  logI Channel "Received gotoDefinition request for \{show params.textDocument.uri}"
  withURI conf params.textDocument.uri Nothing (pure $ pure $ make $ MkNull) $ do
    Just link <- gotoDefinition params
      | Nothing => pure $ pure $ make MkNull
    pure $ pure $ make link

handleRequest TextDocumentDeclaration params = whenActiveRequest $ \conf => do
  logI Channel "Received gotoDeclaration request for \{show params.textDocument.uri}"
  withURI conf params.textDocument.uri Nothing (pure $ pure $ make MkNull) $ do
    Just link <- gotoDeclaration params
      | Nothing => pure $ pure $ make MkNull
    pure $ pure $ make link

handleRequest TextDocumentCodeAction params = whenActiveRequest $ \conf => do
  logI Channel "Received codeAction request for \{show params.textDocument.uri}"
  let quickfix = maybe True (CodeActionKind.QuickFix `elem`) params.context.only
  withURI conf params.textDocument.uri Nothing
    (do imports <- if quickfix then addImportActions conf params else pure []
        duplicates <- removeDuplicateImports conf params
        actions <- if quickfix then gets LSPConf quickfixes else pure []
        safe <- versionedActions conf params.textDocument.uri actions
        pure $ pure $ make $ flatten (map Just (imports ++ duplicates ++ safe)))
    (do imports <- if quickfix then addImportActions conf params else pure []
        duplicates <- removeDuplicateImports conf params
        quickfixActions <- if quickfix then map Just <$> gets LSPConf quickfixes else pure []
        exprSearchActions <- map Just <$> exprSearch params
        splitAction <- caseSplit params
        lemmaAction <- makeLemma params
        withAction <- makeWith params
        clauseAction <- addClause params
        makeCaseAction <- makeCase params
        introActions <- map Just <$> intro params
        generateDefActions <- map Just <$> generateDef params
        generateDefNextActions <- map Just <$> generateDefNext params
        let actions = quickfixActions ++ exprSearchActions
                       ++ [splitAction, lemmaAction, withAction, clauseAction, makeCaseAction]
                       ++ introActions ++ generateDefActions ++ generateDefNextActions
        safe <- versionedActions conf params.textDocument.uri (catMaybes actions)
        pure $ pure $ make $ flatten (map Just (imports ++ duplicates ++ safe)))
    where
      flatten : List (Maybe CodeAction) -> List (OneOf [Command, CodeAction])
      flatten [] = []
      flatten (Nothing :: xs) = flatten xs
      flatten ((Just x) :: xs) = make x :: flatten xs

      searchEq : Maybe CodeAction -> Maybe CodeAction -> Bool
      searchEq (Just (MkCodeAction {edit = Just (MkWorkspaceEdit {changes = edit1, _}), _}))
               (Just (MkCodeAction {edit = Just (MkWorkspaceEdit {changes = edit2, _}), _})) = edit1 == edit2
      searchEq _ _ = False

handleRequest TextDocumentSignatureHelp params = whenActiveRequest $ \conf => do
  logI Channel "Received signatureHelp request for \{show params.textDocument.uri}"
  withURI conf params.textDocument.uri Nothing (pure $ pure $ make $ MkNull) $ do
    Just signatureHelpData <- signatureHelp params | Nothing => pure $ pure $ make MkNull
    pure $ pure $ make signatureHelpData

handleRequest TextDocumentDocumentSymbol params = whenActiveRequest $ \conf => do
  logI Channel "Received documentSymbol request for \{show params.textDocument.uri}"
  withURI conf params.textDocument.uri Nothing (pure $ pure $ make $ MkNull) $ do
    documentSymbolData <- documentSymbol params
    pure $ pure $ make documentSymbolData

handleRequest TextDocumentFoldingRange params = whenActiveRequest $ \conf => do
  logI Channel "Received foldingRange request for \{show params.textDocument.uri}"
  withURI conf params.textDocument.uri Nothing (pure $ pure $ make MkNull) $ do
    ranges <- foldingRanges params
    pure $ pure $ make ranges

handleRequest TextDocumentInlayHint params = whenActiveRequest $ \conf => do
  logI Channel "Received inlayHint request for \{show params.textDocument.uri}"
  withURI conf params.textDocument.uri Nothing (pure $ pure $ make MkNull) $ do
    hints <- inlayHint params
    pure $ pure $ make hints

handleRequest TextDocumentCodeLens params = whenActiveRequest $ \conf => do
  logI Channel "Code lens request for \{show params.textDocument.uri}"
  withURI conf params.textDocument.uri Nothing (pure $ pure $ make MkNull) $ do
    lenses <- codeLens params
    pure $ pure $ make lenses

handleRequest TextDocumentFormatting params = whenActiveRequest $ \_ => do
  Just src <- formattingSource params.textDocument.uri | Nothing => pure $ pure $ make MkNull
  let edits = computeEdits src (formatIdrisSource True True True formatOps params.options src False)
  case edits of
    [] => pure $ pure $ make MkNull
    _ => pure $ pure $ make edits

handleRequest TextDocumentRangeFormatting params = whenActiveRequest $ \_ => do
  Just src <- formattingSource params.textDocument.uri | Nothing => pure $ pure $ make MkNull
  let edits = formatRangeEdits formatOps params.options src params.range
  case edits of
    [] => pure $ pure $ make MkNull
    _ => pure $ pure $ make edits

handleRequest TextDocumentOnTypeFormatting params = whenActiveRequest $ \_ => do
  Just src <- formattingSource params.textDocument.uri | Nothing => pure $ pure $ make MkNull
  let edits = formatOnTypeEdits formatOps params.options src params.position params.ch
  case edits of
    [] => pure $ pure $ make MkNull
    _ => pure $ pure $ make edits

handleRequest TextDocumentPrepareCallHierarchy params = whenActiveRequest $ \conf => do
  logI Channel "PrepareCallHierarchy for \{show params.textDocument.uri}"
  withURI conf params.textDocument.uri Nothing (pure $ pure $ make MkNull) $ do
    items <- prepareCallHierarchy params
    pure $ pure $ make items

handleRequest CallHierarchyIncomingCalls params = whenActiveRequest $ \conf => do
  logI Channel "IncomingCalls for \{params.item.name}"
  incoming <- incomingCalls params
  pure $ pure $ make incoming

handleRequest CallHierarchyOutgoingCalls params = whenActiveRequest $ \conf => do
  logI Channel "OutgoingCalls for \{params.item.name}"
  outgoing <- outgoingCalls params
  pure $ pure $ make outgoing

handleRequest TextDocumentCompletion params = whenActiveRequest $ \conf => do
  let uri = params.textDocument.uri
  logD Channel "Received completion request for \{show uri}"
  withURI conf uri Nothing (pure $ pure $ make $ MkNull) $ do
    unless !(gets LSPConf (isJust . lookup uri . completionCache)) $ do
      names <- completionNames
      update LSPConf {completionCache $= insert uri names}
    imports <- autoImportItems params
    case !(completion params) of
      Nothing => if null imports
                    then pure $ pure $ make MkNull
                    else pure $ pure $ make (MkCompletionList True imports)
      Just cs => pure $ pure $ make (MkCompletionList cs.isIncomplete (cs.items ++ imports))

handleRequest TextDocumentDocumentLink params = whenActiveRequest $ \conf => do
  -- TODO: still unimplemented, but send empty message to avoid errors
  -- in clients since it's a common request
  logW Channel $ "Received an unsupported documentLink request"
  pure $ pure $ make MkNull

handleRequest TextDocumentSemanticTokensFull params = whenActiveRequest $ \conf => do
    Nothing <- gets LSPConf (lookup params.textDocument.uri . semanticTokensSentFiles)
      | Just tokens => pure $ pure $ (make $ tokens)
    withURI conf params.textDocument.uri Nothing (pure $ Left (MkResponseError RequestCancelled "Document Errors" JNull)) $ do
      False <- isError params.textDocument.uri
        | True => pure $ Left (MkResponseError RequestCancelled "Document Errors" JNull)
      md <- get MD
      src <- getSource
      let srcLines = lines src
      let getLineLength = \lineNum => maybe 0 (cast . length) $ elemAt srcLines (integerToNat (cast lineNum))
      tokens <- getSemanticTokens md getLineLength
      update LSPConf ({ semanticTokensSentFiles $= insert params.textDocument.uri tokens })
      pure $ pure $ (make $ tokens)
handleRequest WorkspaceExecuteCommand
  (MkExecuteCommandParams partialResultToken "repl" (Just [json])) = whenActiveRequest $ \conf => do
    logI Channel "Received repl command request"
    let Just cmd = fromJSON {a = String} json
      | Nothing => pure $ Left (invalidParams "Expected String")
    c <- getColor
    -- Turn off the colour, because JSON
    -- seems to fail to correctly escape the codes.
    setColor False
    res <- interpret cmd
    doc <- replResultToDoc res
    str <- render doc
    setColor c
    pure $ Right (JString str)
handleRequest WorkspaceExecuteCommand (MkExecuteCommandParams _ "metavars" _) = whenActiveRequest $ \conf => do
  logI Channel "Received metavars command request"
  Right . toJSON <$> metavarsCmd
handleRequest WorkspaceExecuteCommand (MkExecuteCommandParams _ "exprSearchWithHints" (Just [json])) = whenActiveRequest $ \conf => do
  logI Channel "Received exprSearchWithHints command request"
  let Just params = fromJSON {a = ExprSearchWithHintsParams} json
    | Nothing => pure $ Left (invalidParams "Expected ExprSearchWithHintsParams")
  let uri = exprSearchDocument params
  withURI conf uri Nothing (pure $ Right $ toJSON (the (List CodeAction) [])) $ do
    actions <- exprSearchWithHints params
    Right . toJSON <$> versionedActions conf uri actions
handleRequest WorkspaceExecuteCommand (MkExecuteCommandParams _ "refineHole" (Just [json])) = whenActiveRequest $ \conf => do
  logI Channel "Received refineHole command request"
  let Just params = fromJSON {a = RefineHoleParams} json
    | Nothing => pure $ Left (invalidParams "Expected RefineHoleParams")
  let uri = refineHoleDocument params
  withURI conf uri Nothing (pure $ Right $ toJSON (the (List CodeAction) [])) $ do
    actions <- refineHole params
    Right . toJSON <$> versionedActions conf uri actions
handleRequest WorkspaceExecuteCommand (MkExecuteCommandParams _ "browseNamespace" (Just [json])) = whenActiveRequest $ \conf => do
  logI Channel "Received browseNamespace command request"
  let Just params = fromJSON {a = String} json
    | Nothing => pure $ Left (invalidParams "Expected String")
  names <- browseNamespaceCmd params
  pure $ Right (toJSON names)
handleRequest WorkspaceSymbol params = whenActiveRequest $ \conf => do
  logI Channel "Received workspaceSymbol request for \{show params.query}"
  symbols <- workspaceSymbol params
  pure $ pure $ make symbols

handleRequest method params = whenActiveRequest $ \conf => do
    logW Channel $ "Received a not supported \{show (toJSON method)} request"
    pure $ Left methodNotFound

export
handleNotification : Ref LSPConf LSPConfiguration
                  => Ref Ctxt Defs
                  => Ref UST UState
                  => Ref Syn SyntaxInfo
                  => Ref MD Metadata
                  => Ref ROpts REPLOpts
                  => Ref PostS PostSession
                  => Ref Folders FolderStore
                  => (method : Method Client Notification)
                  -> (params : MessageParams method)
                  -> Core ()

handleNotification Exit params = do
  logI Channel "Received exit notification"
  status <- if !(gets LSPConf isShutdown)
               then logI Server "Quitting the server..." >> pure ExitSuccess
               else logC Server "Quitting the server without a proper shutdown" >> pure (ExitFailure 1)
  coreLift $ exitWith status

handleNotification WorkspaceDidChangeConfiguration params = whenActiveNotification $ \conf => do
  logI Channel "Received didChangeConfiguration notification"
  processSettings params.settings

handleNotification TextDocumentDidOpen params = whenActiveNotification $ \conf => do
  logI Channel "Received didOpen notification for \{show params.textDocument.uri}"
  update LSPConf
    { synchronizedDocuments $= insert params.textDocument.uri
    , virtualDocuments
        $= insert params.textDocument.uri (params.textDocument.version, params.textDocument.text)
    }
  ignore $ loadURI conf params.textDocument.uri (Just params.textDocument.version)

handleNotification TextDocumentDidSave params = whenActiveNotification $ \conf => do
  logI Channel "Received didSave notification for \{show params.textDocument.uri}"
  update LSPConf (
    { dirtyFiles $= delete params.textDocument.uri
    , errorFiles $= delete params.textDocument.uri
    , semanticTokensSentFiles $= delete params.textDocument.uri
    })
  whenJust params.text $ \text =>
    when !(gets LSPConf (contains params.textDocument.uri . synchronizedDocuments)) $ do
      version <- gets LSPConf (maybe 0 fst . lookup params.textDocument.uri . virtualDocuments)
      update LSPConf ({ virtualDocuments $= insert params.textDocument.uri (version, text) })
  ignore $ loadURI conf params.textDocument.uri Nothing
  when (fromMaybe False $ conf.capabilities.workspace >>= semanticTokens >>= refreshSupport) $ do
    logI SemanticTokens "Sending semantic tokens for \{show params.textDocument.uri}"
    sendRequestMessage_ WorkspaceSemanticTokensRefresh Nothing

handleNotification TextDocumentDidChange params = whenActiveNotification $ \conf => do
  logI Channel "Received didChange notification for \{show params.textDocument.uri}"
  let uri = params.textDocument.uri
  Just (oldVersion, content) <- gets LSPConf (lookup uri . virtualDocuments)
    | Nothing => logW Channel "Ignoring a change for an unopened document"
  when (params.textDocument.version > oldVersion) $
    case changeDocument params.contentChanges (Just content) of
      Left err => logE Server "Invalid document change for \{show uri}: \{err}"
      Right source => do
        update LSPConf
          { dirtyFiles $= insert uri
          , semanticTokensSentFiles $= delete uri
          , virtualDocuments $= insert uri (params.textDocument.version, source)
          }
        ignore $ loadURI conf uri (Just params.textDocument.version)

handleNotification TextDocumentDidClose params = whenActiveNotification $ \conf => do
  logI Channel "Received didClose notification for \{show params.textDocument.uri}"
  update LSPConf ({ openFile := Nothing
                  , quickfixes := []
                  , cachedActions := empty
                  , cachedHovers := empty
                  , dirtyFiles $= delete params.textDocument.uri
                  , errorFiles $= delete params.textDocument.uri
                  , semanticTokensSentFiles $= delete params.textDocument.uri
                  , completionCache $= delete params.textDocument.uri
                  , virtualDocuments $= delete params.textDocument.uri
                  , synchronizedDocuments $= delete params.textDocument.uri
                  })
  logI Server $ "File \{show params.textDocument.uri} closed"

handleNotification WorkspaceDidChangeWorkspaceFolders params = whenActiveNotification $ \conf => do
  logI Channel "Received didChangeWorkspaceFolders notification"
  let addedPaths   = map (\f => uriPathToSystemPath f.uri.path) params.event.added
  let removedPaths = map (\f => uriPathToSystemPath f.uri.path) params.event.removed
  existing <- gets LSPConf workspaceRoots
  let updated = nub $ filter (\r => not (r `elem` removedPaths)) existing ++ addedPaths
  update LSPConf ({ workspaceRoots := updated })
  logI Server "Workspace roots updated: \{show updated}"
  -- Drop cached per-folder state for removed folders so memory doesn't
  -- grow unbounded on folder churn.  If the removed folder was the
  -- default, pick a new default from whichever root is still present.
  store <- get Folders
  let states'     = foldl (\m, r => delete r m) store.states removedPaths
  let defaultGone = maybe False (\d => d `elem` removedPaths) store.defaultFolder
  let newDefault  : Maybe String
                  = if defaultGone
                       then case updated of
                              []       => Nothing
                              (r :: _) => Just r
                       else store.defaultFolder
  -- If the current folder was removed, null it out; the next withFolder
  -- call will fall back to defaultFolder (or run body unswapped if none).
  let currentGone = maybe False (\c => c `elem` removedPaths) store.currentFolder
  let newCurrent  : Maybe String
                  = if currentGone then Nothing else store.currentFolder
  put Folders ({ states := states'
               , defaultFolder := newDefault
               , currentFolder := newCurrent
               } store)

handleNotification method params = whenActiveNotification $ \conf =>
  logW Channel "Received unhandled notification for method \{stringify $ toJSON method}"
