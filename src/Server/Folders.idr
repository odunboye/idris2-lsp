||| Per-folder compiler state for multi-root workspace support.
|||
||| Each workspace folder gets its own set of compiler state records
||| (`Defs`, `UState`, `Metadata`, `SyntaxInfo`, `REPLOpts`), stored in a
||| `FolderStore` keyed by the folder's filesystem path.  Before a handler
||| runs, `Server.ProcessMessage.withFolder` swaps the folder's state into
||| the ambient `Ref Ctxt` / `Ref UST` / `Ref MD` / `Ref Syn` / `Ref ROpts`;
||| after the handler, the post-state is captured back into the store.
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
||| Populated lazily: the first time a document in folder X is touched,
||| `withFolder` initializes X's state via the server startup path and
||| inserts it here.  `workspace/didChangeWorkspaceFolders` can drop
||| entries when folders are removed.
public export
record FolderStore where
  constructor MkFolderStore
  states : SortedMap String FolderState

||| Label for the folder-store reference.
public export
data Folders : Type where

||| Empty initial store.  Populated lazily as folders are touched.
export
initFolderStore : FolderStore
initFolderStore = MkFolderStore { states = empty }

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
