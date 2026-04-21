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

import Core.Context
import Core.Metadata
import Core.UnifyState
import Data.SortedMap
import Idris.REPL.Opts
import Idris.Syntax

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
