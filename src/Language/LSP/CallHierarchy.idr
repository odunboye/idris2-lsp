module Language.LSP.CallHierarchy

import Core.Context
import Core.Context.Context
import Core.Core
import Core.FC
import Core.Metadata
import Core.Name
import Data.List
import Language.JSON
import Language.LSP.Definition
import Language.LSP.Message
import Language.LSP.Message.CallHierarchy
import Language.LSP.Message.Location
import Language.LSP.Utils
import Libraries.Data.NameMap
import Libraries.Data.PosMap
import Server.Configuration
import Server.Log
import Server.Utils

defToKind : Def -> SymbolKind
defToKind (PMDef {})       = Function
defToKind (ExternDef _)    = Function
defToKind (ForeignDef _ _) = Function
defToKind (Builtin _)      = Function
defToKind (DCon {})        = Constructor
defToKind (TCon {})        = Struct
defToKind _                = Null

-- Build a CallHierarchyItem for a name, always using its fully-qualified
-- canonical form so data_ round-trips correctly.
nameToItem : Ref Ctxt Defs
          => Ref LSPConf LSPConfiguration
          => Name -> Core (Maybe CallHierarchyItem)
nameToItem n = do
  defs    <- get Ctxt
  -- Resolve to canonical form first so data_ is a human-readable string
  fullN   <- toFullNames n
  Just gdef <- lookupCtxtExact fullN defs.gamma | Nothing => pure Nothing
  Just loc  <- mkLocation gdef.location         | Nothing => pure Nothing
  let kind = defToKind gdef.definition
  pure $ Just $ MkCallHierarchyItem
    { name           = show (dropNS fullN)
    , kind           = kind
    , tags           = Nothing
    , detail         = Just (show fullN)
    , uri            = loc.uri
    , range          = loc.range
    , selectionRange = loc.range
    , data_          = Just (JString (show fullN))
    }

-- Recover the canonical Name from a CallHierarchyItem.
-- data_ stores `show fullName`; we match it against all canonical names.
itemToName : Ref Ctxt Defs => CallHierarchyItem -> Core (Maybe Name)
itemToName item = do
  defs <- get Ctxt
  let target = case item.data_ of
                 Just (JString s) => s
                 _                => fromMaybe item.name item.detail
  let allNames = NameMap.keys defs.gamma.resolvedAs
  pure $ find (\n => show n == target) allNames

-- True when the cursor position (line, col) falls within an FC's span.
inFC : (Int, Int) -> FC -> Bool
inFC (line, col) (MkFC _ (sl, sc) (el, ec)) =
  (line > sl || (line == sl && col >= sc)) &&
  (line < el || (line == el && col <= ec))
inFC _ _ = False

-- Fallback name lookup when nameLocMap has no entry at pos:
-- scan all definitions whose GlobalDef.location covers the cursor.
nameAtPos : Ref Ctxt Defs => (Int, Int) -> Core (Maybe Name)
nameAtPos pos = do
  defs <- get Ctxt
  go (NameMap.keys defs.gamma.resolvedAs)
  where
    go : List Name -> Core (Maybe Name)
    go []        = pure Nothing
    go (n :: ns) = do
      defs <- get Ctxt
      Just gdef <- lookupCtxtExact n defs.gamma | Nothing => go ns
      if inFC pos gdef.location then pure (Just n) else go ns

export
prepareCallHierarchy : Ref Ctxt Defs
                    => Ref MD Metadata
                    => Ref LSPConf LSPConfiguration
                    => CallHierarchyParams -> Core (List CallHierarchyItem)
-- Stub: CallHierarchy needs update for new compiler API
prepareCallHierarchy params = pure []

export
outgoingCalls : Ref Ctxt Defs
             => Ref LSPConf LSPConfiguration
             => CallHierarchyOutgoingCallsParams -> Core (List CallHierarchyOutgoingCall)
outgoingCalls params = do
  logI Channel "outgoingCalls for \{params.item.name}"
  defs <- get Ctxt
  Just targetName <- itemToName params.item | Nothing => pure []
  Just gdef       <- lookupCtxtExact targetName defs.gamma | Nothing => pure []
  -- refersTo stores Resolved names — toFullNames converts them to canonical
  let refs = NameMap.keys (refersTo gdef)
  fullRefs <- traverse toFullNames refs
  items    <- go (nub fullRefs)
  pure $ map (\i => MkCallHierarchyOutgoingCall { to = i, fromRanges = [] }) items
  where
    go : List Name -> Core (List CallHierarchyItem)
    go []        = pure []
    go (n :: ns) = do
      Just item <- nameToItem n | Nothing => go ns
      rest      <- go ns
      pure (item :: rest)

-- Check if `caller` refers to `target`.
-- refersTo stores Resolved keys, so we look up target's resolved index.
callerItem : Ref Ctxt Defs
          => Ref LSPConf LSPConfiguration
          => (target : Name) -> (caller : Name) -> Core (Maybe CallHierarchyItem)
callerItem target caller = do
  defs <- get Ctxt
  Just gdef <- lookupCtxtExact caller defs.gamma | Nothing => pure Nothing
  let refs = refersTo gdef
  -- Try canonical form first, then resolved-index form
  let found = isJust (NameMap.lookup target refs) ||
              maybe False (\idx => isJust (NameMap.lookup (Resolved idx) refs))
                          (NameMap.lookup target defs.gamma.resolvedAs)
  if found then nameToItem caller else pure Nothing

export
incomingCalls : Ref Ctxt Defs
             => Ref LSPConf LSPConfiguration
             => CallHierarchyIncomingCallsParams -> Core (List CallHierarchyIncomingCall)
incomingCalls params = do
  logI Channel "incomingCalls for \{params.item.name}"
  defs <- get Ctxt
  Just targetName <- itemToName params.item | Nothing => pure []
  let allNames = NameMap.keys defs.gamma.resolvedAs
  callerItems <- traverse (callerItem targetName) allNames
  let callers = mapMaybe id callerItems
  pure $ map (\i => MkCallHierarchyIncomingCall { from = i, fromRanges = [] }) callers
