module Language.LSP.References

import Core.Context
import Core.Context.Context
import Core.Core
import Core.FC
import Core.Metadata
import Core.Name
import Core.Options
import Libraries.Data.NameMap
import Data.List
import Data.String
import Data.URI
import Language.LSP.Message
import Language.LSP.Utils
import Server.Configuration
import Server.Log
import Server.Utils
import System.Directory
import System.File
import System.Path

-- Find all word-boundary occurrences of a name within given source lines,
-- returning Location values. Used to supplement metadata for locals.
-- Check if an FC is within an optional enclosing span.
-- If no span is given, everything is in scope.
fcWithinSpan : NonEmptyFC -> Maybe NonEmptyFC -> Bool
fcWithinSpan _ Nothing = True
fcWithinSpan (_, (sl, sc), (el, ec)) (Just (_, (dsl, dsc), (del, dec))) =
  (sl > dsl || (sl == dsl && sc >= dsc)) &&
  (el < del || (el == del && ec <= dec))

-- Find the enclosing top-level definition's FC for scoping local variable references.
-- Scans global definitions for the smallest one whose FC span contains (line, col).
findEnclosingSpan : Ref Ctxt Defs => List Name -> Int -> Int -> Core (Maybe NonEmptyFC)
findEnclosingSpan names line col = go names Nothing
  where
    spanSize : NonEmptyFC -> Int
    spanSize (_, (sl, sc), (el, ec)) = (el - sl) * 10000 + (ec - sc)

    containsCursor : NonEmptyFC -> Bool
    containsCursor (_, (sl, sc), (el, ec)) =
      (line > sl || (line == sl && col >= sc)) &&
      (line < el || (line == el && col <= ec))

    go : List Name -> Maybe NonEmptyFC -> Core (Maybe NonEmptyFC)
    go [] best = pure best
    go (n :: ns) best = do
      defs <- get Ctxt
      case !(lookupCtxtExact n defs.gamma) of
        Nothing => go ns best
        Just gdef => case isNonEmptyFC gdef.location of
          Nothing => go ns best
          Just fc =>
            if containsCursor fc
               then case best of
                 Nothing => go ns (Just fc)
                 Just prev => go ns (Just $ if spanSize fc < spanSize prev then fc else prev)
               else go ns best

-- Characters that can appear inside an Idris2 identifier
isIdentChar : Char -> Bool
isIdentChar c = isAlphaNum c || c == '_' || c == '\'' || c == '!'

-- Find all column positions (0-indexed) where `needle` occurs in `lineChars`
-- with word boundaries on both sides.
findWordOccurrences : List Char -> List Char -> List Int
findWordOccurrences needle lineChars = go lineChars 0 Nothing
  where
    nlen : Nat
    nlen = length needle

    go : List Char -> Int -> Maybe Char -> List Int
    go []        _   _    = []
    go (c :: cs) col prev =
      let beforeOk  = maybe True (not . isIdentChar) prev
          matchHere = isPrefixOf needle (c :: cs)
          afterChar = case List.drop nlen (c :: cs) of
                        []       => Nothing
                        (x :: _) => Just x
          afterOk   = maybe True (not . isIdentChar) afterChar
          rest      = go cs (col + 1) (Just c)
      in if beforeOk && matchHere && afterOk
         then col :: rest
         else rest

-- Find all word-boundary occurrences of a name within given source lines,
-- returning Location values. Used to supplement metadata for locals.
findLocalTextRefs : DocumentURI -> String -> Int -> List String -> List Location
findLocalTextRefs uri needle startLine lns =
  let needleChars = unpack needle
      nlen = cast {to = Int} (length needle)
   in go needleChars nlen startLine lns
  where
    go : List Char -> Int -> Int -> List String -> List Location
    go _  _    _  []        = []
    go nc nlen ln (l :: ls) =
      let cols = findWordOccurrences nc (unpack l)
          locs = map (\c => MkLocation uri
                       (MkRange (MkPosition ln c) (MkPosition ln (c + nlen)))) cols
       in locs ++ go nc nlen (ln + 1) ls

-- Extract the unqualified name string from a Name
shortName : Name -> Maybe String
shortName (UN (Basic n)) = Just n
shortName (UN (Field n)) = Just n
shortName (MN n _)       = Just n
shortName (NS _ n)       = shortName n
shortName _              = Nothing

-- Collect all .idr and .lidr files recursively under `dir`
collectIdrFiles : String -> IO (List String)
collectIdrFiles dir = do
  Right entries <- listDir dir | Left _ => pure []
  concat <$> traverse (checkEntry dir) entries
  where
    isIdrFile : String -> Bool
    isIdrFile p = isSuffixOf ".idr" p || isSuffixOf ".lidr" p

    checkEntry : String -> String -> IO (List String)
    checkEntry base entry =
      let fullPath = base </> entry
      in do
        Right subEntries <- listDir fullPath
          | Left _ => pure (if isIdrFile fullPath then [fullPath] else [])
        -- listDir succeeded → it's a directory; recurse
        subFiles <- collectIdrFiles fullPath
        pure subFiles

-- Get the character at position `i` in a list (0-indexed, Int; returns Nothing for out-of-bounds).
charAt : List Char -> Int -> Maybe Char
charAt cs i =
  if i < 0 then Nothing
  else case List.drop (cast {to=Nat} i) cs of
         []      => Nothing
         (c :: _) => Just c

-- Extract the identifier word that contains column `col` (0-indexed) in `lineStr`.
-- Returns Nothing if the character at `col` is not an identifier character.
extractWordAt : String -> Int -> Maybe String
extractWordAt lineStr col =
  let chars = unpack lineStr
  in case charAt chars col of
       Nothing => Nothing
       Just c  =>
         if not (isIdentChar c) then Nothing
         else
           let start = findStart chars (col - 1)
               end   = findEnd   chars (col + 1)
               word  = pack $ List.take (cast (end - start + 1)) $ List.drop (cast {to=Nat} start) chars
           in Just word
  where
    findStart : List Char -> Int -> Int
    findStart cs i =
      if i < 0 then i + 1
      else case charAt cs i of
             Nothing => i + 1
             Just c  => if isIdentChar c then findStart cs (i - 1) else i + 1
    findEnd : List Char -> Int -> Int
    findEnd cs i =
      case charAt cs i of
        Nothing => i - 1
        Just c  => if isIdentChar c then findEnd cs (i + 1) else i - 1

-- Search a file's content for word-boundary occurrences of `needle`
-- Returns Location list (each occurrence = one Location)
-- Pair each line with its 0-based line number
withLineNums : List String -> List (Int, String)
withLineNums = go 0
  where
    go : Int -> List String -> List (Int, String)
    go _ []        = []
    go i (l :: ls) = (i, l) :: go (i + 1) ls

searchFileContent : DocumentURI -> String -> String -> List Location
searchFileContent fileUri needle content =
  let needleChars = unpack needle
      fileLines   = withLineNums (lines content)
      nlen        = cast (length needleChars)
  in concatMap (searchLine needleChars nlen) fileLines
  where
    searchLine : List Char -> Int -> (Int, String) -> List Location
    searchLine needleChars nlen (lineNum, lineStr) =
      map (\col => MkLocation fileUri
                    (MkRange (MkPosition lineNum col)
                             (MkPosition lineNum (col + nlen))))
          (findWordOccurrences needleChars (unpack lineStr))

-- Check that the text at `loc`'s range in `fileLines` actually equals `needle`.
-- Used to filter out spurious metadata entries where a type name is registered
-- at a constructor's source position.
refMatchesText : String -> List String -> Location -> Bool
refMatchesText needle fileLines (MkLocation _ rng) =
  let startLine = rng.start.line
      startCol  = rng.start.character
      endCol    = rng.end.character
  in case List.drop (cast {to=Nat} startLine) fileLines of
       []          => False
       (line :: _) =>
         let chars  = unpack line
             nlen   = cast {to=Nat} (endCol - startCol)
             actual = pack $ List.take nlen $ List.drop (cast {to=Nat} startCol) chars
         in actual == needle

-- Collect unique search roots from the LSP workspace configuration.
-- Prefers rootUri / workspaceFolders sent by the client; falls back to
-- the Idris2 working directory.
getSearchRoots : Ref LSPConf LSPConfiguration
              => Ref Ctxt Defs
              => Core (List String)
getSearchRoots = do
  defs <- get Ctxt
  let wdir = defs.options.dirs.working_dir
  conf <- gets LSPConf initialized
  case conf of
    Nothing => pure [wdir]
    Just params =>
      let rootPath  = case params.rootUri of
                        Here uri => Just (uriPathToSystemPath uri.path)
                        There _  => Nothing
          folders   = case params.workspaceFolders of
                        Just (Here fs) => map (\f => uriPathToSystemPath f.uri.path) fs
                        _              => []
          explicit  = mapMaybe id [rootPath] ++ folders
       in pure $ if null explicit then [wdir] else nub explicit

-- Search all .idr files under each of `rootDirs` for `needle`, skipping the
-- current file.  Files are deduplicated across roots before searching so that
-- overlapping workspace folders do not produce duplicate results.
findCrossFileRefs : List String -> String -> String -> Core (List Location)
findCrossFileRefs rootDirs needle skipUriStr = do
  allFiles <- coreLift $ do
    fileLists <- traverse collectIdrFiles rootDirs
    pure $ nub (concat fileLists)
  coreLift $ concat <$> traverse (searchOne needle skipUriStr) allFiles
  where
    searchOne : String -> String -> String -> IO (List Location)
    searchOne n skipStr path = do
      let rawUri = "file://\{systemPathToURIPath path}"
      let Right fileUri = escapeAndParseURI rawUri | Left _ => pure []
      if show fileUri == skipStr
        then pure []   -- current file already covered by metadata
        else do
          Right content <- readFile path | Left _ => pure []
          pure $ searchFileContent fileUri n content

export
findReferences : Ref Ctxt Defs
              => Ref MD Metadata
              => Ref LSPConf LSPConfiguration
              => ReferenceParams -> Core (List Location)
findReferences params = do
  logI FindReferences "Searching for \{show params.textDocument.uri}"
  Just (uri, _) <- gets LSPConf openFile
    | Nothing => logE FindReferences "No open file" >> pure []
  let True = uri == params.textDocument.uri
    | False => do
        logD FindReferences "Expected request for the currently opened file \{show uri}, instead received \{show params.textDocument.uri}"
        pure []

  let line = params.position.line
  let col  = params.position.character
  nameLocs <- gets MD nameLocMap
  let Just ((origin, _, _), name) = findPointInTreeLoc (line, col) nameLocs
    | Nothing => do
        -- Metadata miss (e.g. type signature position) — fall back to
        -- text search scoped to the enclosing function definition.
        logD FindReferences "No name in metadata at \{show line}:\{show col}, trying text fallback"
        let path = uriPathToSystemPath uri.path
        Right content <- coreLift $ readFile path | Left _ => pure []
        let fileLines = lines content
        let lineStr = case List.drop (cast {to=Nat} line) fileLines of
                           (l :: _) => l; [] => ""
        case extractWordAt lineStr col of
          Nothing => pure []
          Just w  => do
            -- Check if this is a global name
            context <- gets Ctxt gamma
            let isGlobal = isJust !(lookupCtxtExact (UN (Basic w)) context)
            if isGlobal
              then do
                roots <- getSearchRoots
                logI FindReferences "Text fallback (global) searching for \{show w}"
                findCrossFileRefs roots w ""
              else do
                -- Local: scope to enclosing function
                defs <- get Ctxt
                let allNames = NameMap.keys defs.gamma.resolvedAs
                mSpan <- findEnclosingSpan allNames line col
                case mSpan of
                  Nothing => do
                    logI FindReferences "Text fallback (local, no span) for \{show w}"
                    -- No enclosing span found; search just current file
                    pure $ findLocalTextRefs uri w 0 fileLines
                  Just (_, (dsl, _), (del, _)) => do
                    let spanLines = take (cast (del - dsl + 1)) (drop (cast dsl) fileLines)
                    logI FindReferences "Text fallback (local, span \{show dsl}-\{show del}) for \{show w}"
                    pure $ findLocalTextRefs uri w (cast dsl) spanLines
  logI FindReferences "Found name \{show name}"

  -- Check if this is a local variable (not in the global context)
  context <- gets Ctxt gamma
  let isLocal = isNothing !(lookupCtxtExact name context)

  -- For locals, find the enclosing top-level definition span to scope references.
  -- This prevents renaming `n` in one function from affecting `n` in another.
  let scopeFilter : NonEmptyFC -> Bool
      scopeFilter = if isLocal
        then \(_, (sl, sc), (el, ec)) =>
          -- For locals, only include references within the same "neighbourhood"
          -- as the cursor. We find all global defs whose FC contains the cursor,
          -- and accept refs inside any of those spans.
          True  -- placeholder, refined below
        else const True

  defSpan <- if isLocal
    then do
      -- Find the enclosing definition: scan global defs for one whose FC covers the cursor
      defs <- get Ctxt
      let allNames = NameMap.keys defs.gamma.resolvedAs
      span <- findEnclosingSpan allNames line col
      pure span
    else pure Nothing

  let inScope : NonEmptyFC -> Bool
      inScope fc = fcWithinSpan fc defSpan

  -- Within-file results (accurate, from type-checker metadata)
  let inFile : List NonEmptyFC
      inFile = map fst $ filter (\(fc@(o, _, _), n) => o == origin && n == name && inScope fc) $ toList nameLocs
  let inFileRefs = map (\fc => MkLocation uri (cast {from = NonEmptyFC, to = Range} fc)) inFile
  -- Validate each in-file ref against the source text: the compiler sometimes registers
  -- a type name at the position of a constructor (e.g. `Ev` at `Increment`'s position).
  -- Filter out any location whose source range does not actually contain `shortName name`.
  let needle = fromMaybe "" (shortName name)
  validInFileRefs <- case needle of
    "" => pure inFileRefs
    sn => coreLift $ do
      let path = uriPathToSystemPath uri.path
      Right content <- readFile path | Left _ => pure inFileRefs
      let fileLines = lines content
      pure $ filter (refMatchesText sn fileLines) inFileRefs
  logI FindReferences "Found \{show $ length validInFileRefs} metadata references (\{show $ length inFileRefs} before validation, local=\{show isLocal})"

  -- For locals, supplement metadata with text-based search within the definition span.
  -- The compiler often only records a subset of implicit/local variable occurrences.
  allLocalRefs <- if isLocal
    then case (shortName name, defSpan) of
      (Just sn, Just (_, (dsl, _), (del, _))) => coreLift $ do
        let path = uriPathToSystemPath uri.path
        Right content <- readFile path | Left _ => pure validInFileRefs
        let fileLines = lines content
        let spanLines = take (cast (del - dsl + 1)) (drop (cast dsl) fileLines)
        let textRefs = findLocalTextRefs uri sn (cast dsl) spanLines
        -- Merge: metadata refs + text refs, deduplicated
        let merged = nub (validInFileRefs ++ textRefs)
        pure merged
      _ => pure validInFileRefs
    else pure validInFileRefs
  logI FindReferences "Found \{show $ length {a = Location} allLocalRefs} total references (after text supplement)"

  -- Cross-file text search — skip for local variables
  if isLocal
    then pure allLocalRefs
    else case shortName name of
      Nothing  => pure validInFileRefs
      Just sn  => do
        roots <- getSearchRoots
        logI FindReferences "Searching \{show (length roots)} root(s): \{show roots}"
        let skipStr = show uri
        crossRefs <- findCrossFileRefs roots sn skipStr
        logI FindReferences "Found \{show $ length crossRefs} cross-file references"
        pure (validInFileRefs ++ crossRefs)
