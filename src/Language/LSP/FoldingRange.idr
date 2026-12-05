module Language.LSP.FoldingRange

import Core.Context
import Core.Context.Context
import Core.Core
import Core.FC
import Core.Metadata
import Core.Name
import Data.List
import Data.String
import Language.LSP.Message
import Libraries.Data.NameMap
import Server.Configuration
import Server.Log
import Server.Utils

inSourceFile : OriginDesc -> FC -> Bool
inSourceFile src (MkFC orig _ _)        = src == orig
inSourceFile src (MkVirtualFC orig _ _) = src == orig
inSourceFile _   EmptyFC                = False

-- gdef.location starts at `public export` / `export` / `private` when those
-- modifiers are present.  Scan forward until we hit the actual declaration line.
adjustStartLine : List String -> Int -> Int
adjustStartLine srcLines sl =
  case drop (cast sl) srcLines of
    [] => sl
    (l :: _) =>
      let trimmed = ltrim l
      in if isPrefixOf "public " trimmed || trimmed == "export" || trimmed == "private"
           then adjustStartLine srcLines (sl + 1)
           else sl

-- Extract raw (startLine, endLine) for a name from gdef.location.
-- gdef.location for functions only covers the type signature, not the clauses,
-- so we gap-fill afterwards.  Returns Nothing for names to exclude.
nameRawRange : Ref Ctxt Defs
            => Ref MD Metadata
            => OriginDesc -> List String -> Name -> Core (Maybe (Int, Int))
nameRawRange src srcLines name = do
  defs <- get Ctxt
  fullName <- toFullNames name
  let True = isUserName fullName | False => pure Nothing
  Just gdef <- lookupCtxtExact fullName defs.gamma | Nothing => pure Nothing
  let True = inSourceFile src gdef.location | False => pure Nothing
  pure $ case gdef.location of
    MkFC _ (sl, _) (el, _) =>
      let sl' = adjustStartLine srcLines sl
      in Just (sl', el)
    MkVirtualFC _ (sl, _) (el, _) =>
      let sl' = adjustStartLine srcLines sl
      in Just (sl', el)
    EmptyFC => Nothing

-- For entries where endLine <= startLine (e.g. a function whose gdef.location
-- only covers the type signature), extend the end to just before the next
-- definition begins.  The last definition extends to lastLine.
gapFill : Int -> List (Int, Int) -> List (Int, Int)
gapFill lastLine pairs =
  let sorted     = nubBy (\p1, p2 => fst p1 == fst p2)
                 $ sortBy (\p1, p2 => compare (fst p1) (fst p2)) pairs
      -- lastLine + 1 acts as a sentinel so the last entry extends to lastLine
      nextStarts = map fst (drop 1 sorted) ++ [lastLine + 1]
  in zipWith (\p, nextSl =>
       if snd p <= fst p then (fst p, nextSl - 1) else p)
     sorted nextStarts

-- Leave the blank lines between declarations visible when a fold closes.
trimFoldEnd : List String -> (Int, Int) -> (Int, Int)
trimFoldEnd source (sl, el) =
  let body = take (cast (el - sl + 1)) (drop (cast sl) source)
      trailing = length (takeWhile ((== "") . trim) (reverse body))
   in (sl, el - cast trailing)

-- Find the line range of the contiguous import block.
importBlockRange : String -> Maybe FoldingRange
importBlockRange src = go 0 Nothing Nothing (lines src)
  where
    go : Int -> Maybe Int -> Maybe Int -> List String -> Maybe FoldingRange
    go _ first last [] =
      case (first, last) of
        (Just f, Just l) =>
          if l > f then Just $ MkFoldingRange f Nothing l Nothing (Just "imports")
                   else Nothing
        _ => Nothing
    go n first last (l :: ls) =
      if isPrefixOf "import " (ltrim l)
        then go (n + 1) (first <|> Just n) (Just n) ls
        else go (n + 1) first last ls

||| Return folding ranges for the currently open file.
||| Emits one range per multi-line top-level definition, plus one for the
||| import block (kind = "imports").
export
foldingRanges : Ref Ctxt Defs
             => Ref MD Metadata
             => Ref LSPConf LSPConfiguration
             => FoldingRangeParams -> Core (List FoldingRange)
foldingRanges params = do
  logI FoldingRange "Making for \{show params.textDocument.uri}"
  Just (uri, _) <- gets LSPConf openFile
    | Nothing => logE FoldingRange "No open file" >> pure []
  let True = uri == params.textDocument.uri
    | False => do
        logD FoldingRange "Expected \{show uri}, got \{show params.textDocument.uri}"
        pure []
  defs <- get Ctxt
  meta <- get MD
  content <- gets LSPConf (map snd . lookup uri . virtualDocuments)
  let srcLines  = maybe [] lines content
  let lastLine  = cast (length srcLines) - 1
  let src       = meta.sourceIdent
  let allNames  = NameMap.keys $ namesResolvedAs defs.gamma
  rawRanges <- map catMaybes $ traverse (nameRawRange src srcLines) allNames
  let filled    = map (trimFoldEnd srcLines) (gapFill lastLine rawRanges)
  let defRanges = mapMaybe (\(sl, el) =>
        if el > sl then Just $ MkFoldingRange sl Nothing el Nothing Nothing
                   else Nothing)
        filled
  logI FoldingRange "Found \{show (length defRanges)} definition ranges."
  let importRange = content >>= importBlockRange
  pure $ maybe defRanges (:: defRanges) importRange
