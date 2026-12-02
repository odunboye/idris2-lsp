||| Strategy-based .ipkg file selection.
|||
||| When a project has multiple .ipkg files (e.g. a monorepo), the default
||| Idris2 findIpkgFile picks whichever .ipkg listDir returns first.
||| This module provides a smarter "smart" strategy and a "firstFound" escape hatch.
module Server.IpkgSearch

import Data.String
import Libraries.Utils.Path
import System.Directory
import System.File

-- ==========================================================================
-- Strategy type
-- ==========================================================================

||| How to select a .ipkg file when multiple candidates exist.
public export
data IpkgSearchStrategy
  = ||| Use the first .ipkg found when walking up — original Idris2 behaviour.
    ||| Opt into this to get fully predictable, deterministic selection.
    FirstFound
  | ||| At the first directory containing .ipkg files, pick the one whose
    ||| sourcedir contains the opened file.  Falls back to FirstFound if no
    ||| sourcedir matches.  Useful when all .ipkg files live at the same level.
    SourceDirMatch
  | ||| Full cascade (default): walk to the nearest .git root and collect every
    ||| .ipkg found along the way, then pick the one whose sourcedir covers the
    ||| opened file.  Falls back to SourceDirMatch if no .git is found, then to
    ||| FirstFound if no sourcedir matches.
    Smart

-- ==========================================================================
-- Internal helpers
-- ==========================================================================

filterIO : (a -> IO Bool) -> List a -> IO (List a)
filterIO _ []        = pure []
filterIO f (x :: xs) = do
  b    <- f x
  rest <- filterIO f xs
  pure $ if b then x :: rest else rest

charsStartsWith : List Char -> List Char -> Bool
charsStartsWith [] _             = True
charsStartsWith _  []            = False
charsStartsWith (p :: ps) (c :: cs) = p == c && charsStartsWith ps cs

||| List all .ipkg filenames (not full paths) in a directory.
ipkgsInDir : String -> IO (List String)
ipkgsInDir dir = do
  Right entries <- listDir dir | Left _ => pure []
  pure $ filter (isSuffixOf ".ipkg") entries

||| Extract the sourcedir value from an .ipkg file by scanning for the
||| first "sourcedir = ..." line. No full parse needed.
readSourceDir : String -> IO (Maybe String)
readSourceDir path = do
  Right content <- readFile path | Left _ => pure Nothing
  pure $ firstMatch (lines content)
  where
    parseLine : String -> Maybe String
    -- Work entirely with List Char to avoid drop ambiguity (String vs List)
    parseLine l =
      let t = unpack (ltrim l)
       in if charsStartsWith (unpack "sourcedir") t
             then let rest = dropWhile isSpace (drop (length "sourcedir") t)
                   in case rest of
                        ('=' :: vs) =>
                          let val = dropWhile isSpace vs
                              unquoted = case val of
                                ('"' :: cs) => pack (takeWhile (/= '"') cs)
                                cs          => pack (takeWhile (/= ' ') cs)
                           in if null unquoted then Nothing else Just unquoted
                        _ => Nothing
             else Nothing

    firstMatch : List String -> Maybe String
    firstMatch [] = Nothing
    firstMatch (x :: xs) = case parseLine x of
      Just s  => Just s
      Nothing => firstMatch xs

||| True when filePath is underneath (ipkgDir </> sourcedir).
fileUnderSourceDir : (ipkgDir : String) -> (sourcedir : String) -> (filePath : String) -> Bool
fileUnderSourceDir ipkgDir sourcedir filePath =
  let absSource = ipkgDir </> sourcedir
      pfx       = if isSuffixOf "/" absSource then absSource
                                              else absSource ++ "/"
   in isPrefixOf pfx filePath || filePath == absSource

||| From a list of .ipkg filenames in dir, pick the one whose sourcedir
||| best covers filePath. Falls back to the first entry if nothing matches.
selectBest : String -> List String -> String -> IO (Maybe (String, String))
selectBest _   []         _        = pure Nothing
selectBest dir (i :: is) filePath = do
  matches <- filterIO isMatch (i :: is)
  pure $ case matches of
    (x :: _) => Just (dir, x)
    []        => Just (dir, i)
  where
    isMatch : String -> IO Bool
    isMatch ipkg = do
      mSrc <- readSourceDir (dir </> ipkg)
      pure $ case mSrc of
        Nothing  => False
        Just src => fileUnderSourceDir dir src filePath

||| Walk up from startDir; return the first directory that contains
||| at least one .ipkg file, together with those filenames.
walkUpFirst : String -> IO (Maybe (String, List String))
walkUpFirst dir = do
  ipkgs <- ipkgsInDir dir
  if not (null ipkgs)
     then pure $ Just (dir, ipkgs)
     else case splitParent dir of
            Just (parent, _) => walkUpFirst parent
            Nothing           => pure Nothing

||| Walk upward from startDir looking for a .git directory.
findGitRoot : String -> IO (Maybe String)
findGitRoot dir = do
  Right entries <- listDir dir | Left _ => pure Nothing
  if elem ".git" entries
     then pure (Just dir)
     else case splitParent dir of
            Just (parent, _) => findGitRoot parent
            Nothing           => pure Nothing

||| Collect all (dir, ipkgFile) pairs from startDir up through rootDir.
collectUpTo : (startDir : String) -> (rootDir : String) -> IO (List (String, String))
collectUpTo dir root = do
  ipkgs <- ipkgsInDir dir
  let here = map (dir,) ipkgs
  if dir == root
     then pure here
     else case splitParent dir of
            Just (parent, _) => map (here ++) (collectUpTo parent root)
            Nothing           => pure here

||| Among a flat list of candidates, pick the one best matching filePath.
||| Falls back to the first candidate.
selectBestFrom : List (String, String) -> String -> IO (Maybe (String, String))
selectBestFrom []               _        = pure Nothing
selectBestFrom (c :: cs) filePath = do
  matches <- filterIO isMatch (c :: cs)
  pure $ case matches of
    (x :: _) => Just x
    []        => Just c
  where
    isMatch : (String, String) -> IO Bool
    isMatch (dir, ipkg) = do
      mSrc <- readSourceDir (dir </> ipkg)
      pure $ case mSrc of
        Nothing  => False
        Just src => fileUnderSourceDir dir src filePath

-- ==========================================================================
-- Public API
-- ==========================================================================

||| Given a strategy and an absolute file path, return (ipkgDir, ipkgFile)
||| for the best-matching .ipkg.  Returns Nothing if no .ipkg can be found.
export
findIpkgFor : (strategy : IpkgSearchStrategy) -> (filePath : String)
           -> IO (Maybe (String, String))
findIpkgFor FirstFound filePath = do
  let fileDir = fst (splitFileName filePath)
  mResult <- walkUpFirst fileDir
  pure $ case mResult of
    Nothing            => Nothing
    Just (dir, [])     => Nothing
    Just (dir, x :: _) => Just (dir, x)

findIpkgFor SourceDirMatch filePath = do
  let fileDir = fst (splitFileName filePath)
  mResult <- walkUpFirst fileDir
  case mResult of
    Nothing           => pure Nothing
    Just (dir, ipkgs) => selectBest dir ipkgs filePath

findIpkgFor Smart filePath = do
  let fileDir = fst (splitFileName filePath)
  mGitRoot <- findGitRoot fileDir
  case mGitRoot of
    -- No .git found: fall back to sourcedir match within nearest .ipkg dir
    Nothing      => findIpkgFor SourceDirMatch filePath
    -- .git found: collect all candidates up to root, pick best by sourcedir
    Just gitRoot => do
      candidates <- collectUpTo fileDir gitRoot
      selectBestFrom candidates filePath
