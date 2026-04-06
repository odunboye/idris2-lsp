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

-- Find the enclosing function boundary by scanning source lines.
-- A "function block" starts at the first preceding non-indented, non-blank,
-- non-comment, non-separator line and ends at the last consecutive line
-- before the next top-level definition or blank separator.
-- Returns (startLine, endLine) in 0-indexed coordinates.
export
findFunctionSpan : List String -> Int -> Maybe (Int, Int)
findFunctionSpan fileLines cursorLine =
  let ls = zip [0..cast (length fileLines)] fileLines
   in case (findStart ls cursorLine, findEnd ls cursorLine) of
        (Just s, Just e) => Just (s, e)
        _ => Nothing
  where
    isTopLevel : String -> Bool
    isTopLevel s = case unpack s of
      [] => False
      (c :: _) => not (isSpace c)

    isSeparator : String -> Bool
    isSeparator s = let t = ltrim s in
      null t || isPrefixOf "---" t

    isDocComment : String -> Bool
    isDocComment s = isPrefixOf "|||" (ltrim s)

    -- A blank line is only a top-level boundary if it separates top-level blocks.
    -- Indented blank lines (inside do-blocks, where-blocks) are NOT boundaries.
    isTopLevelBoundary : String -> Bool
    isTopLevelBoundary s = null s || (not (null (unpack s)) && all (== ' ') (unpack s) && length s == 0)

    -- Walk backwards from cursor to find the start of the function block.
    -- Stop at blank lines only when the NEXT non-blank line is top-level (col 0).
    findStart : List (Int, String) -> Int -> Maybe Int
    findStart ls cursor =
      let before = filter (\(i, _) => i <= cursor) ls
          rev = reverse before
       in go rev Nothing
      where
        go : List (Int, String) -> Maybe Int -> Maybe Int
        go [] acc = acc
        go ((i, s) :: rest) acc =
          if isPrefixOf "---" (ltrim s) && null (takeWhile isSpace (unpack s))
             then acc  -- top-level separator
             else if null (ltrim s)
               then -- Blank line: only a boundary if we've already seen a top-level line
                    case acc of
                      Nothing => go rest acc  -- haven't found anything yet
                      Just prevLine =>
                        -- Check if the accumulated start is top-level (col 0)
                        case drop (cast prevLine) fileLines of
                          (pl :: _) => if null (takeWhile isSpace (unpack pl))
                                         then acc  -- prev was top-level, blank is boundary
                                         else go rest acc  -- prev was indented, skip blank
                          [] => acc
               else go rest (Just i)

    -- Walk forwards from cursor to find the end of the function block.
    findEnd : List (Int, String) -> Int -> Maybe Int
    findEnd ls cursor =
      let after = filter (\(i, _) => i >= cursor) ls
       in go after Nothing
      where
        go : List (Int, String) -> Maybe Int -> Maybe Int
        go [] acc = acc
        go ((i, s) :: rest) acc =
          if isPrefixOf "---" (ltrim s) && null (takeWhile isSpace (unpack s))
             then acc  -- top-level separator
             else if null (ltrim s)
               then -- Blank line: check if next non-blank line is top-level
                    case dropWhile (\(_, s') => null (ltrim s')) rest of
                      ((_, nextLine) :: _) =>
                        if null (takeWhile isSpace (unpack nextLine))
                           then acc  -- next is top-level, blank is boundary
                           else go rest (Just i)  -- next is indented, skip blank
                      [] => acc  -- end of file
               else go rest (Just i)

-- Determine the rename sub-scope within a function span.
-- A function block has:
--   - Optional doc comments (|||)
--   - Optional visibility/pragma annotations (export, public export, %inline, etc.)
--   - Type signature: `name : Type`
--   - Definition clauses: `name args = body` (one or more)
--
-- Returns (sigLines, defLines) where each is a (start, end) range.
-- If the name appears in both sig and def lines, the full span is used.
-- Otherwise, only the sub-scope containing the cursor is used.
-- Is this line an annotation (doc comment, visibility, pragma)?
isSigAnnotation : String -> Bool
isSigAnnotation s =
  let t = ltrim s
   in isPrefixOf "|||" t || isPrefixOf "--" t
   || isPrefixOf "export" t || isPrefixOf "public" t || isPrefixOf "private" t
   || isPrefixOf "covering" t || isPrefixOf "partial" t || isPrefixOf "total" t
   || isPrefixOf "%" t

-- Find the type signature line within a function block.
-- Returns the 0-indexed line number of the sig, or Nothing.
export
findSigLine : Int -> Int -> List String -> Maybe Int
findSigLine funcStart funcEnd fileLines =
  go funcStart (take (cast (funcEnd - funcStart + 1)) (drop (cast funcStart) fileLines))
  where
    go : Int -> List String -> Maybe Int
    go _ [] = Nothing
    go i (s :: rest) =
      if isSigAnnotation s then go (i + 1) rest
      else if isInfixOf " : " s then Just i
      else Nothing

-- Check if a word occurs in any of the given lines.
-- Characters that can appear inside an Idris2 identifier
isIdentChar : Char -> Bool
isIdentChar c = isAlphaNum c || c == '_' || c == '\'' || c == '!'

-- Find all column positions (0-indexed) where `needle` occurs in `lineChars`
-- with word boundaries on both sides.
export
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

-- Check if a word occurs in any of the given lines.
wordInLines : String -> Int -> Int -> List String -> Bool
wordInLines needle start end fileLines =
  let nc = unpack needle
      ls = take (cast (end - start + 1)) (drop (cast start) fileLines)
   in any (\s => not (null (findWordOccurrences nc (unpack s)))) ls

-- Determine the rename sub-scope within a function span.
-- If the name appears in both sig and def, use the full span.
-- Otherwise, scope to just the sig or just the def based on cursor position.
findRenameScope : List String -> String -> (funcStart : Int) -> (funcEnd : Int) -> (cursorLine : Int) -> (Int, Int)
findRenameScope fileLines needle funcStart funcEnd cursorLine =
  case findSigLine funcStart funcEnd fileLines of
    Nothing => (funcStart, funcEnd)
    Just sigLn =>
      let inSig = wordInLines needle funcStart sigLn fileLines
          inDef = wordInLines needle (sigLn + 1) funcEnd fileLines
       in if inSig && inDef
            then (funcStart, funcEnd)
            else if cursorLine <= sigLn
              then (funcStart, sigLn)
              else (sigLn + 1, funcEnd)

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
        logD FindReferences "Expected request for \{show uri}, got \{show params.textDocument.uri}"
        pure []

  let line = params.position.line
  let col  = params.position.character

  -- Read file once for all scoping operations
  let path = uriPathToSystemPath uri.path
  Right content <- coreLift $ readFile path | Left _ => pure []
  let fileLines = lines content

  -- Find the enclosing function span (text-based: blank lines delimit functions)
  let funcSpan = findFunctionSpan fileLines line

  nameLocs <- gets MD nameLocMap
  let Just ((origin, _, _), name) = findPointInTreeLoc (line, col) nameLocs
    | Nothing => do
        -- Metadata miss — text search scoped to enclosing function
        logD FindReferences "No metadata at \{show line}:\{show col}, text fallback"
        let lineStr = case List.drop (cast {to=Nat} line) fileLines of
                           (l :: _) => l; [] => ""
        case extractWordAt lineStr col of
          Nothing => pure []
          Just w  => do
            context <- gets Ctxt gamma
            let isGlobal = isJust !(lookupCtxtExact (UN (Basic w)) context)
            if isGlobal
              then do
                roots <- getSearchRoots
                logI FindReferences "Text fallback (global) for \{show w}"
                findCrossFileRefs roots w ""
              else case funcSpan of
                Nothing => do
                  logI FindReferences "Text fallback (local, no span) for \{show w}"
                  pure $ findLocalTextRefs uri w 0 fileLines
                Just (fs, fe) => do
                  let (dsl, del) = findRenameScope fileLines w fs fe line
                  let spanLines = take (cast (del - dsl + 1)) (drop (cast dsl) fileLines)
                  logI FindReferences "Text fallback (local, scope \{show dsl}-\{show del}) for \{show w}"
                  pure $ findLocalTextRefs uri w dsl spanLines
  logI FindReferences "Found name \{show name}"

  -- Check if this is a local variable (not in the global context)
  context <- gets Ctxt gamma
  let isLocal = isNothing !(lookupCtxtExact name context)

  -- Scope check using text-based function boundaries with sub-scope awareness
  let scopeRange : Maybe (Int, Int)
      scopeRange = case funcSpan of
        Nothing => Nothing
        Just (fs, fe) =>
          if isLocal
            then case shortName name of
              Just sn => Just (findRenameScope fileLines sn fs fe line)
              Nothing => Just (fs, fe)
            else Nothing  -- globals: no line restriction
  let lineInScope : Int -> Bool
      lineInScope l = case scopeRange of
        Nothing       => not isLocal
        Just (dsl, del) => l >= dsl && l <= del

  let inScope : NonEmptyFC -> Bool
      inScope (_, (sl, _), _) = lineInScope sl

  -- Within-file results from metadata, scoped
  let allEntries : List (NonEmptyFC, Name)
      allEntries = toList nameLocs
  let inFile : List NonEmptyFC
      inFile = map fst $ filter (\(fc@(o, _, _), n) => o == origin && n == name && inScope fc) allEntries
  let inFileRefs : List Location
      inFileRefs = map (\fc => MkLocation uri (cast {from = NonEmptyFC, to = Range} fc)) inFile
  let needle = fromMaybe "" (shortName name)
  let validInFileRefs = case needle of
        "" => inFileRefs
        sn => filter (refMatchesText sn fileLines) inFileRefs
  logI FindReferences "Found \{show $ length validInFileRefs} metadata refs (local=\{show isLocal})"

  -- For locals, supplement with text search within sub-scope
  allRefs <- if isLocal
    then case (shortName name, scopeRange) of
      (Just sn, Just (dsl, del)) =>
        let spanLines = take (cast (del - dsl + 1)) (drop (cast dsl) fileLines)
            textRefs = findLocalTextRefs uri sn dsl spanLines
         in pure $ nub (validInFileRefs ++ textRefs)
      _ => pure validInFileRefs
    else pure validInFileRefs
  logI FindReferences "Found \{show $ length {a = Location} allRefs} total refs"

  -- Cross-file search for globals only
  if isLocal
    then pure allRefs
    else case shortName name of
      Nothing  => pure allRefs
      Just sn  => do
        roots <- getSearchRoots
        crossRefs <- findCrossFileRefs roots sn (show uri)
        logI FindReferences "Found \{show $ length crossRefs} cross-file refs"
        pure (allRefs ++ crossRefs)
