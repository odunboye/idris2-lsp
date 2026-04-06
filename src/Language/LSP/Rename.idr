module Language.LSP.Rename

import Core.Context
import Core.Core
import Core.Metadata
import Core.Name
import Idris.REPL.Opts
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

isIdChar : Char -> Bool
isIdChar c = isAlphaNum c || c == '_' || c == '\''

extractWordAt : String -> Int -> Maybe (Range, String, Int, Int)
extractWordAt ln col =
  let chars = unpack ln
      beforeChars = reverse $ takeWhile isIdChar $ reverse $ take (cast col) chars
      afterChars = takeWhile isIdChar $ drop (cast col) chars
      word = pack beforeChars ++ pack afterChars
      startCol = col - cast (length beforeChars)
      endCol = startCol + cast (length word)
   in if null word then Nothing
      else Just (MkRange (MkPosition 0 startCol) (MkPosition 0 endCol), word, startCol, endCol)

export
prepareRename : Ref Ctxt Defs
             => Ref MD Metadata
             => Ref LSPConf LSPConfiguration
             => Ref ROpts REPLOpts
             => PrepareRenameParams -> Core (Maybe (Range, String))
prepareRename params = do
  logD Rename "prepareRename at \{show params.position}"
  nameLocs <- gets MD nameLocMap
  let Just (loc, name) = findPointInTreeLoc (cast params.position) nameLocs
    | Nothing => do
        -- Metadata miss — fall back to extracting the word at cursor from source
        logD Rename "No metadata at cursor, trying text extraction"
        src <- getSource
        let srcLines = lines src
        let lineIdx = cast {to = Nat} params.position.line
        case drop lineIdx srcLines of
          [] => pure Nothing
          (ln :: _) =>
            case extractWordAt ln params.position.character of
              Nothing => pure Nothing
              Just (_, word, sc, ec) => do
                logD Rename "Text fallback found: \{word}"
                pure $ Just (MkRange (MkPosition params.position.line sc)
                                     (MkPosition params.position.line ec), word)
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
