module Language.LSP.WorkspaceSymbol

import Core.Context
import Core.Context.Context
import Core.Core
import Core.Metadata
import Core.Name
import Data.List
import Data.String
import Idris.REPL.Opts
import Idris.Syntax
import Language.LSP.Definition
import Language.LSP.Message
import Language.LSP.Metavars
import Libraries.Data.NameMap
import Server.Configuration
import Server.Log

||| Map a GlobalDef's definition variant to an LSP SymbolKind.
defSymbolKind : Def -> Maybe SymbolKind
defSymbolKind (PMDef {})   = Just Function
defSymbolKind (Builtin {}) = Just Function
defSymbolKind (DCon {})    = Just Constructor
defSymbolKind (TCon {})    = Just Struct
defSymbolKind _            = Nothing

||| True if `needle` is a case-insensitive substring of `haystack`.
matchesQuery : String -> String -> Bool
matchesQuery "" _         = True  -- empty query matches everything
matchesQuery needle haystack =
  isInfixOf (toLower needle) (toLower haystack)

nameToWorkspaceSymbol : Ref Ctxt Defs
                     => Ref LSPConf LSPConfiguration
                     => String -> Name -> Core (Maybe SymbolInformation)
nameToWorkspaceSymbol query name = do
  defs     <- get Ctxt
  fullName <- toFullNames name
  let True = isUserName fullName
    | False => pure Nothing
  let shortN = show $ dropNS fullName
  let True = matchesQuery query shortN
    | False => pure Nothing
  Just gdef <- lookupCtxtExact fullName defs.gamma
    | Nothing => pure Nothing
  Just kind <- pure (defSymbolKind gdef.definition)
    | Nothing => pure Nothing
  Just loc  <- mkLocation gdef.location
    | Nothing => pure Nothing
  pure $ Just $ MkSymbolInformation
    { name          = shortN
    , kind          = kind
    , tags          = Nothing
    , deprecated    = Nothing
    , location      = loc
    , containerName = Nothing
    }

||| Convert a Metavar to a SymbolInformation for workspace/symbol results.
||| Returns Nothing when the hole has no source location.
holeToWorkspaceSymbol : String -> Metavar -> Maybe SymbolInformation
holeToWorkspaceSymbol query h =
  let fullName = "?" ++ h.name
  in if matchesQuery query fullName
       then case h.location of
              Nothing  => Nothing
              Just loc => Just $ MkSymbolInformation
                { name          = fullName
                , kind          = Variable
                , tags          = Nothing
                , deprecated    = Nothing
                , location      = loc
                , containerName = Just h.type
                }
       else Nothing

||| Search all names in the loaded context for symbols matching `query`.
||| Also includes unsolved holes whose names match the query.
export
workspaceSymbol : Ref Ctxt Defs
               => Ref Syn SyntaxInfo
               => Ref ROpts REPLOpts
               => Ref LSPConf LSPConfiguration
               => WorkspaceSymbolParams -> Core (List SymbolInformation)
workspaceSymbol params = do
  let query = params.query
  logI WorkspaceSymbol "Searching for \{show query}"
  defs <- get Ctxt
  let knownNames = NameMap.keys $ namesResolvedAs defs.gamma
  symbols <- map catMaybes $ traverse (nameToWorkspaceSymbol query) knownNames
  holes    <- metavarsCmd
  let holeSymbols = mapMaybe (holeToWorkspaceSymbol query) holes
  logI WorkspaceSymbol "Found \{show (length symbols)} symbols and \{show (length holeSymbols)} holes"
  pure (symbols ++ holeSymbols)
