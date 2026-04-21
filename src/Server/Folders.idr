||| Per-folder compiler state for multi-root workspace support.
|||
||| Each workspace folder gets its own set of compiler state records
||| (`Defs`, `UState`, `Metadata`, `SyntaxInfo`, `REPLOpts`), stored in a
||| `FolderStore` keyed by the folder's filesystem path.  Before a handler
||| runs, `withFolder` swaps the folder's state into the ambient
||| `Ref Ctxt` / `Ref UST` / `Ref MD` / `Ref Syn` / `Ref ROpts`; after the
||| handler, the post-state is captured back into the store on the next
||| swap.
|||
||| The five records contain independently-allocated `IORef`-backed
||| storage (verified by reading `Core.Context.initCtxtS` and
||| `Core.Core.newRef`), so two folders' entries do not share mutable
||| state.
|||
||| (C) The Idris Community, 2026
module Server.Folders

import Compiler.Common
import Core.Context
import Core.Core
import Core.Directory
import Core.InitPrimitives
import Core.Metadata
import Core.UnifyState
import Data.List1
import Data.SortedMap
import Data.String
import Idris.Env
import Idris.Package.Types
import Idris.REPL.Opts
import Idris.SetOptions
import Idris.Syntax
import Idris.Version
import IdrisPaths
import Libraries.Utils.Path
import System.Directory

||| Compiler state for a single workspace folder.
|||
||| `workingDir` caches the folder's filesystem path so `changeDir` can
||| be called on swap without re-walking `workspaceRoots`.
public export
record FolderState where
  constructor MkFolderState
  defs       : Defs
  ust        : UState
  md         : Metadata
  syn        : SyntaxInfo
  ropts      : REPLOpts
  workingDir : String

||| Folder-keyed compiler state store, held behind `Ref Folders`.
|||
||| `currentFolder` identifies whose state is currently live in the outer
||| refs; entries in `states` are the last-captured snapshots for each
||| other folder.  `defaultFolder` is used for messages without an
||| associated URI (`initialize`, `shutdown`, `workspace/didChange*`).
public export
record FolderStore where
  constructor MkFolderStore
  states        : SortedMap String FolderState
  currentFolder : Maybe String
  defaultFolder : Maybe String

||| Label for the folder-store reference.
public export
data Folders : Type where

||| Empty initial store.  Populated lazily as folders are touched.
export
initFolderStore : FolderStore
initFolderStore = MkFolderStore
  { states        = empty
  , currentFolder = Nothing
  , defaultFolder = Nothing
  }

||| Store seeded with one folder already loaded into the outer refs.
|||
||| Used by `startServer` to record the process-cwd folder as the
||| initial current folder, so the first `withFolder` call for cwd
||| takes the fast path (no swap, no re-init).
export
seedFolderStore : String -> FolderState -> FolderStore
seedFolderStore folder fs = MkFolderStore
  { states        = insert folder fs empty
  , currentFolder = Just folder
  , defaultFolder = Just folder
  }

||| Longest-prefix match a filesystem path against a list of workspace
||| roots.  Returns the matching root, or `Nothing` if none cover the path.
|||
||| Used by `handleMessage` to map a document's filesystem path to its
||| owning workspace folder before calling `withFolder`.
export
folderForPath : List String -> String -> Maybe String
folderForPath roots path =
  let matches = filter (\r => r `isPrefixOf` path) roots
      sorted  = sortBy (\a, b => compare (length b) (length a)) matches
   in case sorted of
        []       => Nothing
        (r :: _) => Just r

||| Build a fully-initialized `FolderState` for the given folder path.
|||
||| Runs the compiler startup path (`addPrimitives`, env-variable-driven
||| search-path setup, `prelude` / `base` package registration) against
||| freshly-allocated refs local to this call, then captures the final
||| state values into a `FolderState`.  The local refs are scoped to the
||| call; the returned values contain independently-allocated backing
||| storage that does not alias any other folder's state.
|||
||| Mirrors the inline setup in `Server.Main.startServer`; see that
||| function for the canonical reference.
export covering
initFolderState : String -> Core FolderState
initFolderState folderDir = do
  defs0 <- initDefs
  c <- newRef Ctxt defs0
  s <- newRef Syn initSyntax
  addPrimitives
  bprefix <- coreLift $ idrisGetEnv "IDRIS2_PREFIX"
  the (Core ()) $ case bprefix of
       Just p => setPrefix p
       Nothing => setPrefix yprefix
  bpath <- coreLift $ idrisGetEnv "IDRIS2_PATH"
  the (Core ()) $ case bpath of
       Just path => do traverseList1_ addExtraDir (map trim (split (==pathSeparator) path))
       Nothing => pure ()
  bdata <- coreLift $ idrisGetEnv "IDRIS2_DATA"
  the (Core ()) $ case bdata of
       Just path => do traverseList1_ addDataDir (map trim (split (==pathSeparator) path))
       Nothing => pure ()
  blibs <- coreLift $ idrisGetEnv "IDRIS2_LIBS"
  the (Core ()) $ case blibs of
       Just path => do traverseList1_ addLibDir (map trim (split (==pathSeparator) path))
       Nothing => pure ()
  pdirs <- coreLift $ idrisGetEnv "IDRIS2_PACKAGE_PATH"
  the (Core ()) $ case pdirs of
       Just path => do traverseList1_ addPackageSearchPath (map trim (split (==pathSeparator) path))
       Nothing => pure ()
  cg <- coreLift $ idrisGetEnv "IDRIS2_CG"
  defsForCG <- get Ctxt
  the (Core ()) $ case cg of
       Just e => case getCG (options defsForCG) e of
                      Just cg => setCG cg
                      Nothing => throw (InternalError ("Unknown code generator " ++ show e))
       Nothing => pure ()
  addPackageSearchPath !pkgGlobalDirectory
  addPkgDir "prelude" anyBounds
  addPkgDir "base" anyBounds
  defsForDirs <- get Ctxt
  addDataDir (prefix_dir (dirs (options defsForDirs)) </> ("idris2-" ++ showVersion False Idris.Version.version) </> "support")
  addLibDir (prefix_dir (dirs (options defsForDirs)) </> ("idris2-" ++ showVersion False Idris.Version.version) </> "lib")
  addLibDir folderDir
  o <- newRef ROpts (Opts.defaultOpts Nothing (REPL NoneLvl) [])
  u <- newRef UST initUState
  m <- newRef MD (initMetadata (Virtual Interactive))
  -- Capture final state from local refs.
  defsFinal  <- get Ctxt
  ustFinal   <- get UST
  mdFinal    <- get MD
  synFinal   <- get Syn
  roptsFinal <- get ROpts
  pure $ MkFolderState
    { defs       = defsFinal
    , ust        = ustFinal
    , md         = mdFinal
    , syn        = synFinal
    , ropts      = roptsFinal
    , workingDir = folderDir
    }

-- Snapshot the ambient refs into a FolderState.
captureOuter : Ref Ctxt Defs
            => Ref UST UState
            => Ref MD Metadata
            => Ref Syn SyntaxInfo
            => Ref ROpts REPLOpts
            => String -> Core FolderState
captureOuter wd = do
  d <- get Ctxt
  u <- get UST
  m <- get MD
  s <- get Syn
  r <- get ROpts
  pure $ MkFolderState
    { defs       = d
    , ust        = u
    , md         = m
    , syn        = s
    , ropts      = r
    , workingDir = wd
    }

-- Load a FolderState into the ambient refs and cd into its workingDir.
--
-- `changeDir` is best-effort; if it fails (folder deleted, permissions),
-- we still load the state so handlers run with sane compiler state.
-- A cwd mismatch may cause findIpkg to misbehave but is recoverable.
loadOuter : Ref Ctxt Defs
         => Ref UST UState
         => Ref MD Metadata
         => Ref Syn SyntaxInfo
         => Ref ROpts REPLOpts
         => FolderState -> Core ()
loadOuter fs = do
  put Ctxt  fs.defs
  put UST   fs.ust
  put MD    fs.md
  put Syn   fs.syn
  put ROpts fs.ropts
  _ <- coreLift $ changeDir fs.workingDir
  pure ()

||| Run `body` with the compiler state for the given folder loaded into
||| the ambient refs.  If `target` is `Nothing`, uses `defaultFolder`
||| from the store; if the store has no default either, runs `body`
||| directly against whatever state is currently loaded.
|||
||| Swap semantics:
|||
||| - If the target matches `currentFolder`, `body` runs in place with
|||   no state movement (fast path).
||| - Otherwise, the current folder's ambient state is captured back
|||   into its slot in `states`, then the target folder's state is
|||   loaded from `states` (or lazily initialized via `initFolderState`
|||   on first touch), and `body` runs.
|||
||| The post-`body` state is **not** eagerly captured; it stays in the
||| ambient refs and is captured on the next swap.  If `body` throws,
||| state remains in the ambient refs attributed to the target folder
||| (so a retry for the same folder sees the partial mutations; a swap
||| to a different folder will capture those mutations correctly).
export covering
withFolder : Ref Folders FolderStore
          => Ref Ctxt Defs
          => Ref UST UState
          => Ref MD Metadata
          => Ref Syn SyntaxInfo
          => Ref ROpts REPLOpts
          => Maybe String -> Core a -> Core a
withFolder target body = do
  store <- get Folders
  let resolved = target <|> store.defaultFolder
  case resolved of
    Nothing   => body
    Just want =>
      if store.currentFolder == Just want
         then body
         else doSwap want store
  where
    doSwap : String -> FolderStore -> Core a
    doSwap want store = do
      -- Capture the previously-current folder's state.
      case store.currentFolder of
        Nothing => pure ()
        Just prev => do
          let prevWd = maybe prev (.workingDir) (lookup prev store.states)
          snap <- captureOuter prevWd
          update Folders ({ states $= insert prev snap })
      -- Load (or initialize) the target folder's state.
      store' <- get Folders
      targetFs <- case lookup want store'.states of
                    Just fs => pure fs
                    Nothing => initFolderState want
      loadOuter targetFs
      update Folders ({ states $= insert want targetFs
                      , currentFolder := Just want
                      })
      body
