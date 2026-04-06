module Language.LSP.Rename

import Core.Context
import Core.Core
import Core.Metadata
import Core.Name
import Data.List
import Data.Maybe
import Data.SortedMap
import Data.String
import Language.LSP.Message
import Language.LSP.References
import Language.LSP.Utils
import Server.Configuration
import Server.Log
import Server.Utils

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

export
prepareRename : Ref Ctxt Defs
             => Ref MD Metadata
             => Ref LSPConf LSPConfiguration
             => PrepareRenameParams -> Core (Maybe (Range, String))
prepareRename params = do
  logD Rename "prepareRename at \{show params.position}"
  nameLocs <- gets MD nameLocMap
  let Just (loc, name) = findPointInTreeLoc (cast params.position) nameLocs
    | Nothing => pure Nothing
  pure $ Just (cast loc, show (dropNS name))

export
rename : Ref Ctxt Defs
      => Ref MD Metadata
      => Ref LSPConf LSPConfiguration
      => RenameParams -> Core (Maybe WorkspaceEdit)
rename params = do
  let uri     = params.textDocument.uri
  let newName = params.newName
  logI Rename "Rename \{show uri} -> \{show newName}"
  let refParams = MkReferenceParams
        { workDoneToken      = Nothing
        , partialResultToken = Nothing
        , textDocument       = params.textDocument
        , position           = (params).position
        , context            = MkReferenceContext { includeDeclaration = True }
        }
  locs <- findReferences refParams
  let uniqueLocs = nub locs
  case uniqueLocs of
    [] => do logD Rename "No references found"
             pure Nothing
    _  => do logI Rename "Renaming \{show (length uniqueLocs)} references"
             pure $ Just $ buildRenameEdit params.newName uniqueLocs
