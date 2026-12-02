module Language.LSP.InlayHint

import Core.Context
import Core.Core
import Core.Env
import Core.FC
import Core.Metadata
import Core.Name
import Core.Normalise
import Data.List
import Data.String
import Idris.Pretty
import Idris.Resugar
import Idris.Syntax
import Language.LSP.Message
import Language.LSP.Utils
import Server.Configuration
import Server.Log
import Server.Utils

-- Render a ClosedTerm to a type string; returns Nothing on failure
-- or when the result contains unresolved holes (?_).
renderType : Ref Ctxt Defs => Ref Syn SyntaxInfo => ClosedTerm -> Core (Maybe String)
renderType tm = do
  defs <- get Ctxt
  ty   <- normaliseHoles defs Env.empty tm
  doc  <- resugar [] ty
  let s = renderString $ unAnnotateS $ layoutUnbounded $ prettyTerm doc
  if isInfixOf "?_" s || null s
    then pure Nothing
    else pure (Just s)

-- True when the name has no namespace component (i.e. it is a local binding,
-- not a qualified global reference).
isLocalName : Name -> Bool
isLocalName (NS _ _) = False
isLocalName (UN (Basic n)) = not (isPrefixOf "_" n) && not (null n)
isLocalName (MN _ _)       = False
isLocalName _              = False

-- True when fc's source range is entirely within the LSP range.
withinRange : Range -> NonEmptyFC -> Bool
withinRange rng (_, (sl, sc), (el, ec)) =
  let startOk = sl > rng.start.line ||
                (sl == rng.start.line && sc >= rng.start.character)
      endOk   = el < rng.end.line ||
                (el == rng.end.line && ec <= rng.end.character)
  in startOk && endOk

-- Build a single InlayHint for a names-metadata entry, or Nothing.
entryToHint : Ref Ctxt Defs
           => Ref Syn SyntaxInfo
           => Range -> (NonEmptyFC, (Name, Nat, ClosedTerm)) -> Core (Maybe InlayHint)
entryToHint range (fc, (name, _, ty)) = do
  let True = withinRange range fc | False => pure Nothing
  let True = isLocalName name     | False => pure Nothing
  Just tyStr <- renderType ty     | Nothing => pure Nothing
  let (_, _, (endLine, endCol)) = fc
  pure $ Just $ MkInlayHint
    { position     = MkPosition endLine endCol
    , label        = ": \{tyStr}"
    , kind         = Just InlayHintKind.HintType
    , paddingLeft  = Just True
    , paddingRight = Nothing
    }

-- Deduplicate hints by position — keep first occurrence per (line, col).
dedup : List InlayHint -> List InlayHint
dedup = go []
  where
    go : List (Int, Int) -> List InlayHint -> List InlayHint
    go _    []        = []
    go seen (h :: hs) =
      let key = (h.position.line, h.position.character)
      in if key `elem` seen
         then go seen hs
         else h :: go (key :: seen) hs

export
inlayHint : Ref Ctxt Defs
         => Ref Syn SyntaxInfo
         => Ref MD Metadata
         => Ref LSPConf LSPConfiguration
         => InlayHintParams -> Core (List InlayHint)
inlayHint params = do
  logI InlayHints "Inlay hints for \{show params.textDocument.uri} range \{show params.range}"
  meta  <- get MD
  hints <- mapMaybeM (entryToHint params.range) meta.names
  let result = dedup hints
  logI InlayHints "Produced \{show (length result)} hints"
  pure result
  where
    mapMaybeM : (a -> Core (Maybe b)) -> List a -> Core (List b)
    mapMaybeM _ []        = pure []
    mapMaybeM f (x :: xs) = do
      Just v  <- f x | Nothing => mapMaybeM f xs
      rest    <- mapMaybeM f xs
      pure (v :: rest)
