module Server.Formatting

import public Language.LSP.Message.DocumentFormatting
import Language.LSP.Message.Location
import Language.LSP.Message.Workspace
import Data.List
import Data.Maybe
import Data.Nat
import Data.String
import Data.SortedSet
import Server.DocumentText
import Parser.Lexer.Source as IdrisLexer
import Libraries.Text.Lexer.Tokenizer


-- ==========================================================================
-- Line record: pre-computed data to avoid repeated pack/unpack in transforms.
-- Each line is unpacked ONCE; all structural checks use the pre-computed fields.
-- ==========================================================================

||| A source line with pre-computed character data.
||| Created once per line via `mkLine`; avoids all intermediate pack/unpack.
public export
record Line where
  constructor MkLine
  raw     : String      -- original string (preserved for output)
  chars   : List Char   -- unpack raw
  trimmed : List Char   -- leading whitespace stripped (chars)
  ws      : List Char   -- leading whitespace chars

mkLine : String -> Line
mkLine s = let cs = unpack s
               w  = takeWhile isSpace cs
               t  = drop (length w) cs
            in MkLine s cs t w

blankLine : Line
blankLine = MkLine "" [] [] []

-- Rebuild a Line from a new raw string (used by transforms that modify content)
reLine : String -> Line
reLine = mkLine

-- ==========================================================================
-- Shared helpers operating on Line fields (zero allocation)
-- ==========================================================================

isBlank : Line -> Bool
isBlank l = null l.trimmed

-- Check if trimmed chars start with a given prefix (as List Char)
charsStartsWith : List Char -> List Char -> Bool
charsStartsWith [] _ = True
charsStartsWith _ [] = False
charsStartsWith (p :: ps) (c :: cs) = p == c && charsStartsWith ps cs

-- Pre-unpacked keyword prefixes (module-level constants, created once)
modulePrefix : List Char
modulePrefix = unpack "module"

importPrefix : List Char
importPrefix = unpack "import"

docPrefix : List Char
docPrefix = unpack "|||"

commentPrefix : List Char
commentPrefix = unpack "--"

dataPrefix : List Char
dataPrefix = unpack "data "

whereKw : List Char
whereKw = unpack "where"

-- Mirrors Idris2's isUnicodeMathOp from Parser/Lexer/Common.idr.
-- Characters in these ranges are operator symbols, NOT identifier characters.
isUnicodeMathOp : Char -> Bool
isUnicodeMathOp c =
  let o = ord c
   in o == 0x2016                       -- ‖ DOUBLE VERTICAL LINE
   || (o >= 0x2200 && o <= 0x22FF)      -- Mathematical Operators block
   || (o >= 0x2A00 && o <= 0x2AFF)      -- Supplemental Mathematical Operators

-- Mirrors Idris2's isIdentTrailing rule:
--   isAlphaNum c || c == '_' || c == '\''
--   || (ord c > 160 && not (isUnicodeMathOp c))
-- This correctly includes Γ, α, ₀, ₁, ₘ, etc. as identifier chars.
identChars : List Char -> List Char
identChars = takeWhile (\c => isAlphaNum c || c == '_' || c == '\''
                           || (ord c > 160 && not (isUnicodeMathOp c)))

-- True for symbol/operator characters (non-alphanumeric, non-structural).
-- Unicode chars > 160 are operator chars only when isUnicodeMathOp is true;
-- all other non-ASCII chars above 160 are identifier chars (∉ operators).
isSymChar : Char -> Bool
isSymChar c = not (isAlphaNum c) && not (isSpace c)
           && c /= '_' && c /= '\'' && c /= '(' && c /= ')'
           && c /= '{' && c /= '}' && c /= '[' && c /= ']'
           && c /= ',' && c /= ';' && c /= '"' && c /= '`'
           && c /= '\\' && c /= '@'
           && not (ord c > 160 && not (isUnicodeMathOp c))

-- True when all chars look like an operator name (as opposed to an identifier).
isOpName : List Char -> Bool
isOpName cs = not (null cs) && all isSymChar cs

-- Skip past the closing bracket of a balanced group.
-- close/open are the bracket pair.
-- depth is represented as a List () whose length is the nesting level;
-- call with [()] (= depth 1, just after consuming the opening bracket).
skipBal : Char -> Char -> List () -> List Char -> List Char
skipBal _  _  []       cs         = cs
skipBal _  _  _        []         = []
skipBal cl op (_ :: d) (c :: cs)  =
  skipBal cl op
    (if c == cl then d else if c == op then () :: () :: d else () :: d) cs

-- Skip the first syntactic token of a pattern on a definition LHS:
-- '[' ... ']', '(' ... ')', '_', or an identifier.
skipFirstToken : List Char -> List Char
skipFirstToken ('[' :: rest) = skipBal ']' '[' [()] rest
skipFirstToken ('(' :: rest) = skipBal ')' '(' [()] rest
skipFirstToken cs            = drop (length (identChars cs)) cs

-- Extract the infix operator from a definition line of the form
--   <pattern> op <args> = <body>
-- where <pattern> may be [], (…), _, or an uppercase-starting identifier.
-- Returns Just op_chars when the operator is a non-empty symbol sequence that
-- is not a bare '=' (which would just be the definition equals sign).
extractInfixOp : List Char -> Maybe (List Char)
extractInfixOp trimmed =
  let after  = skipFirstToken trimmed
      skipWs = dropWhile (== ' ') after
      opCs   = takeWhile isSymChar skipWs
   in if null opCs || opCs == ['='] then Nothing
      else case trimmed of
             ('[' :: _) => Just opCs   -- [] or [x,…] pattern: always syntactic
             ('(' :: _) => Just opCs   -- (…) pattern
             -- For ident-starting patterns: a symbol after the ident cannot be
             -- a function argument in Idris2 (symbols need backticks), so this
             -- must be an infix operator definition regardless of case.
             _ => if null (identChars trimmed) then Nothing else Just opCs

-- Per-declaration pragmas that should attach to the following definition,
-- e.g. %warning "msg", %hint, %inline, %noinline, %unsafe.
isPragmaAnnotation : Line -> Bool
isPragmaAnnotation l =
  any (\p => charsStartsWith p l.trimmed)
    (map unpack ["%warning", "%hint", "%inline", "%noinline", "%unsafe"])

-- True for fixity declarations: infixr/infixl/infix, optionally preceded by
-- export or public export.  Consecutive fixity decls should not get blank lines
-- inserted between them.
isFixityDecl : Line -> Bool
isFixityDecl l =
  any (\p => charsStartsWith p l.trimmed)
    (map unpack [ "infixr ", "infixl ", "infix "
                , "export infixr ", "export infixl ", "export infix "
                , "public export infixr ", "public export infixl "
                , "public export infix " ])

-- Keyword prefixes that indicate "not a type signature"
sigKwPrefixes : List (List Char)
sigKwPrefixes = map unpack
  [ "data ", "record ", "where", "let ", "module "
  , "import ", "namespace ", "mutual", "interface "
  , "implementation ", "covering ", "total "
  , "partial ", "export ", "public ", "private "
  , "using ", "parameters " ]

isSigKeyword : List Char -> Bool
isSigKeyword trimmed = any (\kw => charsStartsWith kw trimmed) sigKwPrefixes

-- ==========================================================================
-- Structural transforms (List Line -> List Line)
-- ==========================================================================

collapseBlanks : List Line -> List Line
collapseBlanks [] = []
collapseBlanks (x :: xs) = x :: go False xs
  where
    go : Bool -> List Line -> List Line
    go wasBlank [] = []
    go wasBlank (y :: ys) =
      let yBlank = isBlank y
       in if yBlank && wasBlank
             then go True ys
             else y :: go yBlank ys

dropWhileEnd : (a -> Bool) -> List a -> List a
dropWhileEnd p = reverse . dropWhile p . reverse

ensureModuleBlank : List Line -> List Line
ensureModuleBlank [] = []
ensureModuleBlank (x :: xs) =
  if charsStartsWith modulePrefix x.trimmed
     then x :: ensureSingleBlank xs
     else x :: xs
  where
    ensureSingleBlank : List Line -> List Line
    ensureSingleBlank [] = [blankLine]
    ensureSingleBlank (y :: ys) =
      if isBlank y then blankLine :: ys else blankLine :: y :: ys

nsNormalizeImports : List Line -> List Line
nsNormalizeImports linesIn = go False [] [] linesIn
  where
    isModuleLine : Line -> Bool
    isModuleLine l = charsStartsWith modulePrefix l.trimmed

    needBlankBefore : List Line -> Bool
    needBlankBefore [] = False
    needBlankBefore (y :: _) = not (isModuleLine y) && not (isBlank y)

    -- Extract the top-level namespace from a raw import string.
    -- "import Data.List"                -> "Data"
    -- "import public System.File"       -> "System"
    -- "import qualified Data.Map"       -> "Data"
    -- "import public export Control.App"-> "Control"
    topNs : String -> String
    topNs s =
      let ws = words s
          modPart = case ws of
                      ("import" :: "public" :: "export" :: m :: _) => m
                      ("import" :: "public" :: m :: _) => m
                      ("import" :: "qualified" :: m :: _) => m
                      ("import" :: m :: _) => m
                      _ => ""
       in pack (takeWhile (/= '.') (unpack modPart))

    -- Group ascending-sorted import strings by top-level namespace.
    -- Returns Lines in ascending order with a blank line between each group.
    groupByNs : List String -> List Line
    groupByNs [] = []
    groupByNs (x :: xs) =
      let ns           = topNs x
          (same, diff) = span (\s => topNs s == ns) xs
          grp          = map reLine (x :: same)
       in case diff of
            [] => grp
            _  => grp ++ [blankLine] ++ groupByNs diff

    -- Sort, dedup, group by namespace, then reverse for the accumulator.
    -- The accumulator is in reverse order; reversing the grouped lines here
    -- means they come out in ascending (correct) order after the final reverse.
    flushImports : List Line -> List Line -> List Line
    flushImports buf acc =
      let ascRaws   = nub (sort (map raw buf))
          grouped   = groupByNs ascRaws
          descLines = reverse grouped
       in descLines ++ acc

    go : Bool -> List Line -> List Line -> List Line -> List Line
    go inImp buf acc [] =
      if inImp then reverse (blankLine :: flushImports buf acc)
               else reverse acc
    go inImp buf acc (x :: xs) =
      let isImp = charsStartsWith importPrefix x.trimmed
       in if isImp
             then let acc' = if not inImp && needBlankBefore acc
                                then blankLine :: acc
                                else acc
                   in go True (x :: buf) acc' xs
             else if isBlank x && inImp
                     then go True buf acc xs
                     else let acc' = if inImp
                                        then blankLine :: flushImports buf acc
                                        else acc
                           in go False [] (x :: acc') xs

signatureName : Line -> Maybe (List Char, List Char)
signatureName l =
  if isSigKeyword l.trimmed || null l.trimmed
     then Nothing
     else case l.trimmed of
            ('(' :: rest) =>
              let opCs = takeWhile isSymChar rest
                  aft  = drop (length opCs) rest
               in case aft of
                    (')' :: ' ' :: ':' :: ' ' :: _) =>
                      if null opCs then Nothing else Just (l.ws, opCs)
                    _ => Nothing
            _ =>
              let ident = identChars l.trimmed
                  rest  = drop (length ident) l.trimmed
               in if null ident then Nothing
                  else case rest of
                    (' ' :: ':' :: ' ' :: _) => Just (l.ws, ident)
                    _ => Nothing

nsRemoveSigDefBlank : List Line -> List Line
nsRemoveSigDefBlank input = go input []
  where
    isDefFor : List Char -> List Char -> Line -> Bool
    isDefFor wsChars identCs l =
      if isOpName identCs
      then l.ws == wsChars &&
           (case l.trimmed of
              ('(' :: rest) =>
                let opCs = takeWhile isSymChar rest
                 in opCs == identCs
              _ =>
                case extractInfixOp l.trimmed of
                  Just op => op == identCs
                  Nothing => False)
      else
        let ident = identChars l.trimmed
            after = drop (length identCs) l.trimmed
         in l.ws == wsChars && ident == identCs &&
            case after of
              []         => True
              (' ' :: _) => True
              ('(' :: _) => True
              ('{' :: _) => True
              _ => False

    isComment : Line -> Bool
    isComment l = charsStartsWith commentPrefix l.trimmed

    isAnnotation : Line -> Bool
    isAnnotation l =
      let t = pack l.trimmed
          ws = words t
          kws = ["export", "public", "private", "covering", "partial", "total"]
       in not (null ws) && all (\w => elem w kws) ws

    go : List Line -> List Line -> List Line
    go [] acc = reverse acc
    go (x :: xs) acc =
      let (blanks, rest) = span isBlank xs
          shouldAttach =
            if charsStartsWith docPrefix x.trimmed then True
            else if isAnnotation x then True  -- export/public export attach
            else if isPragmaAnnotation x then True  -- %warning/%hint/etc attach
            -- comment lines attach to whatever follows (another comment or a definition)
            else if isComment x then
              case rest of
                [] => False
                _  => True
            else case signatureName x of
                   Nothing => False
                   Just (wsChars, identCs) =>
                     case rest of
                       [] => False
                       (y :: _) => isDefFor wsChars identCs y
       in if shouldAttach
             then go rest (x :: acc)
             else go rest (reverse blanks ++ (x :: acc))

nsEnsureBlankBetweenDefs : List Line -> List Line
nsEnsureBlankBetweenDefs linesIn = go linesIn Nothing False
  where
    getSigName : Line -> Maybe (List Char)
    getSigName l = if null l.ws then map snd (signatureName l) else Nothing

    getDefName : Line -> Maybe (List Char)
    getDefName l =
      if not (null l.ws) then Nothing
      else if isSigKeyword l.trimmed || null l.trimmed
         then Nothing
         else case l.trimmed of
                ('(' :: rest) =>
                  let opCs = takeWhile isSymChar rest
                      aft  = drop (length opCs) rest
                   in case aft of
                        (')' :: ' ' :: ':' :: ' ' :: _) => Nothing  -- sig
                        (')' :: _) => if null opCs then Nothing else Just opCs
                        _ => Nothing
                _ =>
                  let ident = identChars l.trimmed
                      rest  = drop (length ident) l.trimmed
                   in if null ident then Nothing
                      else case rest of
                        (' ' :: ':' :: ' ' :: _) => Nothing
                        _ => Just ident

    isDefFor : List Char -> Line -> Bool
    isDefFor identCs l =
      if isOpName identCs
      then null l.ws &&
           (case l.trimmed of
              ('(' :: rest) =>
                let opCs = takeWhile isSymChar rest
                 in opCs == identCs
              _ =>
                case extractInfixOp l.trimmed of
                  Just op => op == identCs
                  Nothing => False)
      else
        let ident = identChars l.trimmed
            after = drop (length identCs) l.trimmed
         in null l.ws && ident == identCs &&
            case after of
              []         => True
              (' ' :: _) => True
              ('(' :: _) => True
              ('{' :: _) => True
              _ => False

    isTopLevel : Line -> Bool
    isTopLevel l =
      case l.chars of
        []       => False
        (c :: _) => not (isSpace c)
                  && not (charsStartsWith importPrefix l.trimmed)
                  && not (charsStartsWith modulePrefix l.trimmed)
                  && not (l.trimmed == whereKw)

    isComment : Line -> Bool
    isComment l = charsStartsWith commentPrefix l.trimmed

    isAnnotation : Line -> Bool
    isAnnotation l =
      let t = pack l.trimmed
          ws = words t
          kws = ["export", "public", "private", "covering", "partial", "total"]
       in not (null ws) && all (\w => elem w kws) ws

    isSigFor : Line -> Line -> Bool
    isSigFor prev cur =
      if charsStartsWith docPrefix prev.trimmed
         then True
         else if isComment prev
            then True  -- comment attaches to whatever follows (comment or definition)
            else if isAnnotation prev || isPragmaAnnotation prev
            then True  -- visibility modifier / pragma attaches to next item
            else if isFixityDecl prev && isFixityDecl cur
            then True  -- consecutive fixity decls stay together
            else case getSigName prev of
                   Just name => isDefFor name cur
                   Nothing   =>
                     -- Two clauses share an infix operator when either the
                     -- first-token idents match, or both lines contain the
                     -- same infix op (handles [], (…), _ patterns, and the
                     -- different-constructor case like True/False).
                     let infixMatch =
                           case (extractInfixOp prev.trimmed, extractInfixOp cur.trimmed) of
                             (Just op1, Just op2) => op1 == op2
                             _ => False
                     in case getDefName prev of
                          Nothing       => infixMatch
                          Just prevName => isDefFor prevName cur || infixMatch

    go : List Line -> Maybe Line -> Bool -> List Line
    go [] _ _ = []
    go (x :: xs) prevTop hadBlank =
      if isBlank x
         then x :: go xs prevTop True
         else if isTopLevel x
            then case prevTop of
              Nothing   => x :: go xs (Just x) False
              Just prev =>
                if hadBlank || isSigFor prev x
                   then x :: go xs (Just x) False
                   else blankLine :: x :: go xs (Just x) False
            else x :: go xs prevTop hadBlank

-- Merge a lone `where` line onto the preceding declaration header.
-- Handles: `record`, `interface`, `implementation`, `data`, `namespace`.
-- Skips any blank lines between the header and the lone `where`.
-- This is required for `record` and `data` (GADT) — `where` on its own
-- line is a parse error for those forms.
nsTrailingWhere : List Line -> List Line
nsTrailingWhere = go
  where
    isDeclHead : Line -> Bool
    isDeclHead l = any (\kw => charsStartsWith kw l.trimmed)
      [ unpack "data ", unpack "record ", unpack "interface "
      , unpack "implementation ", unpack "namespace " ]

    isWhere : Line -> Bool
    isWhere l = l.trimmed == whereKw

    -- Scan past blanks; if the first non-blank line is `where`, return
    -- Just the remaining lines after `where`. Otherwise Nothing.
    findWhere : List Line -> Maybe (List Line)
    findWhere [] = Nothing
    findWhere (x :: xs) =
      if isBlank x then findWhere xs
      else if isWhere x then Just xs
      else Nothing

    go : List Line -> List Line
    go [] = []
    go [x] = [x]
    go (x :: xs) =
      if isDeclHead x
         then case findWhere xs of
                Just rest => go (reLine (x.raw ++ " where") :: rest)
                Nothing   => x :: go xs
         else x :: go xs

nsNormalizeWhere : List Line -> List Line
nsNormalizeWhere = go
  where
    isWhere : Line -> Bool
    isWhere l = l.trimmed == whereKw

    go : List Line -> List Line
    go [] = []
    go (x :: xs) =
      if isWhere x
         then x :: go (dropWhile isBlank xs)       -- remove blanks after where
         else if isBlank x
              then x :: go xs                       -- preserve existing blanks
              else case xs of                       -- non-blank, non-where line
                     [] => [x]
                     (y :: _) =>
                       if not (isBlank y) && isWhere y
                          then x :: blankLine :: go xs  -- insert blank before where
                          else x :: go xs

nsAlignCaseArms : List Line -> List Line
nsAlignCaseArms [] = []
nsAlignCaseArms linesIn = go linesIn
  where
    -- Split at ' => ' using pre-computed chars (reverse-accumulator, O(n))
    splitAtArrow : Line -> Maybe (String, String)
    splitAtArrow l = go' l.chars [] False False
      where
        go' : List Char -> List Char -> Bool -> Bool -> Maybe (String, String)
        go' [] _ _ _ = Nothing
        go' ('"' :: xs) acc s ic = go' xs ('"' :: acc) (not s) ic
        go' ('\\' :: c :: xs) acc True ic = go' xs (c :: '\\' :: acc) True ic
        go' ('\'' :: xs) acc False False = go' xs ('\'' :: acc) False True
        go' ('\\' :: c :: xs) acc False True = go' xs (c :: '\\' :: acc) False True
        go' ('\'' :: xs) acc False True = go' xs ('\'' :: acc) False False
        go' (c :: xs) acc True ic = go' xs (c :: acc) True ic
        go' (c :: xs) acc False True = go' xs (c :: acc) False True
        go' (' ' :: '=' :: '>' :: ' ' :: xs) acc False False =
          Just (pack (reverse acc), pack (' ' :: '=' :: '>' :: ' ' :: xs))
        go' (' ' :: '=' :: '>' :: []) acc False False =
          Just (pack (reverse acc), " =>")
        go' (c :: xs) acc is ic = go' xs (c :: acc) is ic

    isCaseArm : Line -> Bool
    isCaseArm l = isJust (splitAtArrow l) && not (null l.ws)

    collectGroup : Line -> List Line -> (List Line, List Line)
    collectGroup first rest =
      let wsLen = length first.ws
          (more, after) = span (\l => not (isBlank l)
                                    && length l.ws == wsLen
                                    && isCaseArm l) rest
       in (first :: more, after)

    alignGroup : List Line -> List Line
    alignGroup [] = []
    alignGroup group@(first :: _) =
      let splits = mapMaybe splitAtArrow group
          patLens = map (length . fst) splits
          maxLen  = foldl max 0 patLens
       in map (pad maxLen) group
      where
        pad : Nat -> Line -> Line
        pad maxLen l =
          case splitAtArrow l of
            Nothing => l
            Just (pat, arrow) =>
              let spaces = replicate (maxLen `minus` length pat) ' '
               in reLine (pat ++ spaces ++ arrow)

    go : List Line -> List Line
    go [] = []
    go (x :: xs) =
      if isCaseArm x
         then let (group, rest) = collectGroup x xs
               in alignGroup group ++ go rest
         else x :: go xs

nsAlignDefEquals : List Line -> List Line
nsAlignDefEquals [] = []
nsAlignDefEquals linesIn = go linesIn
  where
    trimRight : String -> String
    trimRight = pack . reverse . dropWhile (== ' ') . reverse . unpack

    isOpChar : Char -> Bool
    isOpChar c = c == '<' || c == '>' || c == '/' || c == ':'
                      || c == '=' || c == '!'

    splitAtEq : Line -> Maybe (String, String)
    splitAtEq l = go' l.chars [] False False Nothing 0
      where
        go' : List Char -> List Char -> Bool -> Bool
           -> Maybe Char -> Int -> Maybe (String, String)
        go' [] _ _ _ _ _ = Nothing
        go' ('"' :: xs) acc s ic p d =
          go' xs ('"' :: acc) (not s) ic (Just '"') d
        go' ('\\' :: c :: xs) acc True ic p d =
          go' xs (c :: '\\' :: acc) True ic (Just c) d
        go' ('\'' :: xs) acc False False p d =
          go' xs ('\'' :: acc) False True (Just '\'') d
        go' ('\\' :: c :: xs) acc False True p d =
          go' xs (c :: '\\' :: acc) False True (Just c) d
        go' ('\'' :: xs) acc False True p d =
          go' xs ('\'' :: acc) False False (Just '\'') d
        go' ('-' :: '-' :: _) _ False False _ _ = Nothing
        go' (c :: xs) acc True ic p d =
          go' xs (c :: acc) True ic (Just c) d
        go' (c :: xs) acc False True p d =
          go' xs (c :: acc) False True (Just c) d
        go' ('(' :: xs) acc False False p d =
          go' xs ('(' :: acc) False False (Just '(') (d + 1)
        go' (')' :: xs) acc False False p d =
          go' xs (')' :: acc) False False (Just ')') (d - 1)
        go' ('[' :: xs) acc False False p d =
          go' xs ('[' :: acc) False False (Just '[') (d + 1)
        go' (']' :: xs) acc False False p d =
          go' xs (']' :: acc) False False (Just ']') (d - 1)
        go' ('{' :: xs) acc False False p d =
          go' xs ('{' :: acc) False False (Just '{') (d + 1)
        go' ('}' :: xs) acc False False p d =
          go' xs ('}' :: acc) False False (Just '}') (d - 1)
        go' ('=' :: '=' :: xs) acc False False p d =
          go' xs ('=' :: '=' :: acc) False False (Just '=') d
        go' ('=' :: '>' :: xs) acc False False p d =
          go' xs ('>' :: '=' :: acc) False False (Just '>') d
        go' ('=' :: xs) acc False False (Just p) d =
          if isOpChar p || d /= 0
             then go' xs ('=' :: acc) False False (Just '=') d
             else Just (pack (reverse acc), pack ('=' :: xs))
        go' ('=' :: xs) acc False False Nothing 0 =
          Just (pack (reverse acc), pack ('=' :: xs))
        go' ('=' :: xs) acc False False Nothing d =
          go' xs ('=' :: acc) False False (Just '=') d
        go' (c :: xs) acc s ic _ d =
          go' xs (c :: acc) s ic (Just c) d

    excludePrefixes : List (List Char)
    excludePrefixes = map unpack
      [ "data ", "record ", "| ", "-- ", "||| "
      , "module ", "import ", ", " ]

    isDefLine : Line -> Bool
    isDefLine l =
      not (any (\pfx => charsStartsWith pfx l.trimmed) excludePrefixes)
      && not (isSigKeyword l.trimmed)
      && isNothing (signatureName l)
      && not (null l.trimmed)
      && isJust (splitAtEq l)

    collectGroup : Line -> List Line -> (List Line, List Line)
    collectGroup first rest =
      let wsLen = length first.ws
          (more, after) = span (\l => not (isBlank l)
                                   && length l.ws == wsLen
                                   && isDefLine l) rest
       in (first :: more, after)

    alignGroup : List Line -> List Line
    alignGroup [] = []
    alignGroup group =
      case the (Maybe (List (String, String))) (traverse splitAtEq group) of
        Nothing     => group
        Just splits =>
          let maxLen = foldl (\m, (p, _) => max m (length (trimRight p))) 0 splits
           in map (pad maxLen) group
      where
        pad : Nat -> Line -> Line
        pad maxLen l =
          case splitAtEq l of
            Nothing        => l
            Just (pat, eq) =>
              let p      = trimRight pat
                  spaces = replicate (maxLen `minus` length p) ' '
               in reLine (p ++ spaces ++ " " ++ eq)

    go : List Line -> List Line
    go [] = []
    go (x :: xs) =
      if isDefLine x
         then let (group, rest) = collectGroup x xs
               in alignGroup group ++ go rest
         else x :: go xs

rfTryFieldEq : List Char -> List Char -> Maybe (String, String)
rfTryFieldEq pfx chs =
  let ident = identChars chs
      aft   = dropWhile (== ' ') (drop (length ident) chs)
   in if null ident then Nothing
      else case aft of
             ('=' :: '=' :: _) => Nothing
             ('=' :: '>' :: _) => Nothing
             ('=' :: v)        =>
               Just (pack (pfx ++ ident), pack ('=' :: v))
             _ => Nothing

rfSplitEq : Line -> Maybe (String, String)
rfSplitEq l =
  case l.trimmed of
    ('{' :: ' ' :: fr) => rfTryFieldEq (l.ws ++ ['{', ' ']) fr
    (',' :: ' ' :: fr) => rfTryFieldEq (l.ws ++ [',', ' ']) fr
    _ => Nothing

nsAlignRecordFields : List Line -> List Line
nsAlignRecordFields = rfGo
  where

    rfIsField : Line -> Bool
    rfIsField l = isJust (rfSplitEq l)

    rfTrimRight : String -> String
    rfTrimRight = pack . reverse . dropWhile (== ' ') . reverse . unpack

    rfAlignGroup : List Line -> List Line
    rfAlignGroup grp =
      let splits = mapMaybe rfSplitEq grp
          maxLen = foldl (\m, (p, _) => max m (length (rfTrimRight p))) 0 splits
          padLine = \l => case rfSplitEq l of
                            Nothing        => l
                            Just (pat, eq) =>
                              let p  = rfTrimRight pat
                                  sp = replicate (maxLen `minus` length p) ' '
                               in reLine (p ++ sp ++ " " ++ eq)
       in map padLine grp

    rfGo : List Line -> List Line
    rfGo [] = []
    rfGo (x :: xs) =
      if rfIsField x
         then
           let wsLen         = length x.ws
               (more, after) = span (\l => not (isBlank l)
                                         && length l.ws == wsLen
                                         && rfIsField l) xs
               grp           = x :: more
            in if length grp > 1
                  then rfAlignGroup grp ++ rfGo after
                  else x :: rfGo xs
         else x :: rfGo xs

-- Align ':' in consecutive record field declarations at the same indentation.
-- A record field line: indented, has an identifier followed by ' : '.
-- Skips 'constructor' lines and lines starting with keywords.
nsAlignRecordDefs : List Line -> List Line
nsAlignRecordDefs = rdGo
  where
    -- Split an indented field line into (name_part, ": type_part").
    -- Returns Nothing if not a field declaration line.
    rdSplitColon : Line -> Maybe (List Char, List Char)
    rdSplitColon l =
      if null l.ws then Nothing  -- must be indented
      else let ident = identChars l.trimmed
               after = drop (length ident) l.trimmed
            in if null ident then Nothing
               else case after of
                 (' ' :: ':' :: ' ' :: rest) => Just (l.ws ++ ident, ':' :: ' ' :: rest)
                 (' ' :: ':' :: ':' :: _)    => Nothing  -- skip ::
                 (' ' :: ':' :: '=' :: _)    => Nothing  -- skip :=
                 _ => Nothing

    rdIsField : Line -> Bool
    rdIsField l = isJust (rdSplitColon l)
              && not (charsStartsWith (unpack "constructor") l.trimmed)

    rdGo : List Line -> List Line
    rdGo [] = []
    rdGo (x :: xs) =
      if rdIsField x
         then
           let wsLen         = length x.ws
               (more, after) = span (\l => not (isBlank l)
                                         && length l.ws == wsLen
                                         && rdIsField l) xs
               grp           = x :: more
            in if length grp > 1
                  then let splits = mapMaybe rdSplitColon grp
                           maxLen = foldl (\m, (p, _) => max m (length p)) 0 splits
                           padLine = \l => case rdSplitColon l of
                                             Nothing      => l
                                             Just (nm, t) =>
                                               let sp = replicate (maxLen `minus` length nm) ' '
                                                in reLine (pack (nm ++ sp ++ [' '] ++ t))
                        in map padLine grp ++ rdGo after
                  else x :: rdGo xs
         else x :: rdGo xs

nsAlignDataCtors : List Line -> List Line
nsAlignDataCtors = dcGo
  where
    dcFindEqCol : Line -> Maybe Nat
    dcFindEqCol l =
      if not (charsStartsWith dataPrefix l.trimmed)
         then Nothing
         else scan 0 l.chars
      where
        scan : Nat -> List Char -> Maybe Nat
        scan n [] = Nothing
        scan n ('=' :: '=' :: cs) = scan (n + 2) cs
        scan n ('=' :: '>' :: cs) = scan (n + 2) cs
        scan n ('=' :: _)         = Just n
        scan n (_ :: cs)          = scan (n + 1) cs

    dcIsCtorLine : Line -> Bool
    dcIsCtorLine l =
      case l.trimmed of
        ('|' :: ' ' :: _) => True
        _ => False

    dcRealign : Nat -> Line -> Line
    dcRealign col l = reLine (replicate col ' ' ++ pack l.trimmed)

    dcGo : List Line -> List Line
    dcGo [] = []
    dcGo (x :: xs) =
      case dcFindEqCol x of
        Nothing  => x :: dcGo xs
        Just col =>
          let (ctors, rest) = span dcIsCtorLine xs
           in if null ctors
                 then x :: dcGo xs
                 else x :: map (dcRealign col) ctors ++ dcGo rest

-- Align consecutive leading-comma lines (`, elem`) to the indentation of the
-- first line in the group.  Handles multi-line list / tuple continuations:
--
--   [ foo           [ foo
--       , bar   =>  , bar
--     , baz         , baz
--   ]               ]
--
-- Lines are only grouped when contiguous (no blank lines between them) and
-- all start with `, ` after leading whitespace.  If they are already at the
-- same indentation nothing changes.
nsAlignListElems : List Line -> List Line
nsAlignListElems = go
  where
    isLeadingComma : Line -> Bool
    isLeadingComma l = case l.trimmed of
                         (',' :: ' ' :: _) => True
                         _ => False

    realign : Nat -> Line -> Line
    realign targetWs l = reLine (replicate targetWs ' ' ++ pack l.trimmed)

    go : List Line -> List Line
    go [] = []
    go (x :: xs) =
      if isLeadingComma x
         then let targetWs     = length x.ws
                  (more, after) = span isLeadingComma xs
                  grp           = x :: more
               in map (realign targetWs) grp ++ go after
         else x :: go xs

-- ==========================================================================
-- Main entry point
-- ==========================================================================

||| Run structural normalization on a list of source lines.
||| @doStructural — enable blank line / import / sig+def transforms
||| @doAlignment  — enable case arm / def = / record / data ctor alignment
export
applyStructural : List Line -> List Line
applyStructural ls =
  let collapsed       = collapseBlanks ls
      trimmedLeading  = dropWhile isBlank collapsed
      trimmedTrailing = dropWhileEnd isBlank trimmedLeading
      withModuleBlank = ensureModuleBlank trimmedTrailing
      withImports     = nsNormalizeImports withModuleBlank
      withSigDef      = nsRemoveSigDefBlank withImports
      withDefBlanks   = nsEnsureBlankBetweenDefs withSigDef
      withTrailing    = nsTrailingWhere withDefBlanks
      withWhere       = nsNormalizeWhere withTrailing
   in withWhere

applyAlignment : List Line -> List Line
applyAlignment ls =
  let withCaseAlign   = nsAlignCaseArms ls
      withDefAlign    = nsAlignDefEquals withCaseAlign
      withRecordAlign = nsAlignRecordFields withDefAlign
      withRecordDefs  = nsAlignRecordDefs withRecordAlign
      withDataCtors   = nsAlignDataCtors withRecordDefs
      withListElems   = nsAlignListElems withDataCtors
   in withListElems

export
normalizeStructure : (doStructural : Bool) -> (doAlignment : Bool)
                  -> List String -> List String
normalizeStructure doStructural doAlignment linesIn =
  let ls : List Line
      ls = map mkLine linesIn
      after1 : List Line
      after1 = if doStructural then applyStructural ls else ls
      after2 : List Line
      after2 = if doAlignment  then applyAlignment after1 else after1
   in map raw after2

-- ==========================================================================
-- Per-line transforms
-- ==========================================================================

-- Replace tabs with spaces according to tabSize
tabToSpaces : Int -> List Char -> List Char
tabToSpaces tabSize [] = []
tabToSpaces tabSize ('\t' :: cs) = replicate (cast tabSize) ' ' ++ tabToSpaces tabSize cs
tabToSpaces tabSize (c :: cs) = c :: tabToSpaces tabSize cs

-- Trim trailing whitespace from a list of chars
trimTrailingWS : List Char -> List Char
trimTrailingWS = reverse . dropWhile isSpace . reverse

-- Collapse interior runs of spaces to a single space,
-- preserving leading whitespace and string contents.
collapseInteriorSpaces : List Char -> List Char
collapseInteriorSpaces cs =
  let ws = takeWhile isSpace cs
      body = drop (length ws) cs
   in ws ++ go False False body
  where
    go : Bool -> Bool -> List Char -> List Char
    go _      _      []             = []
    go inStr  inChar ('\\' :: c :: rest) = '\\' :: c :: go inStr inChar rest
    go False  False  ('"' :: rest)  = '"' :: go True False rest
    go True   False  ('"' :: rest)  = '"' :: go False False rest
    go False  False  ('\'' :: rest) = '\'' :: go False True rest
    go False  True   ('\'' :: rest) = '\'' :: go False False rest
    go inStr  inChar (' ' :: ' ' :: rest) =
      if inStr || inChar then ' ' :: go inStr inChar (' ' :: rest)
                         else go inStr inChar (' ' :: rest)
    go inStr  inChar (c :: rest)    = c :: go inStr inChar rest

-- Ensure space after comma (but not in strings)
commaSpace : List Char -> List Char
commaSpace [] = []
commaSpace ('\\' :: c :: rest) = '\\' :: c :: commaSpace rest
commaSpace ('"' :: rest) = '"' :: goStr rest
  where
    goStr : List Char -> List Char
    goStr [] = []
    goStr ('\\' :: c :: cs) = '\\' :: c :: goStr cs
    goStr ('"' :: cs) = '"' :: commaSpace cs
    goStr (c :: cs) = c :: goStr cs
commaSpace (',' :: c :: rest) =
  if c /= ' ' && c /= ')' && c /= ']' && c /= '}' && c /= '\n'
     then ',' :: ' ' :: c :: commaSpace rest
     else ',' :: c :: commaSpace rest
commaSpace (c :: rest) = c :: commaSpace rest

braceSpace : List Char -> List Char
braceSpace [] = []
braceSpace ('\\' :: c :: rest) = '\\' :: c :: braceSpace rest
braceSpace ('"' :: rest) = '"' :: goStr rest
  where
    goStr : List Char -> List Char
    goStr [] = []
    goStr ('\\' :: c :: cs) = '\\' :: c :: goStr cs
    goStr ('"' :: cs) = '"' :: braceSpace cs
    goStr (c :: cs) = c :: goStr cs
braceSpace ('{' :: '}' :: rest) = '{' :: '}' :: braceSpace rest  -- empty braces
braceSpace ('{' :: ' ' :: rest) = '{' :: ' ' :: braceSpace rest
braceSpace ('{' :: c :: rest) =
  if c /= '-' then '{' :: ' ' :: braceSpace (c :: rest)  -- {- is a block comment
               else '{' :: c :: braceSpace rest
braceSpace (' ' :: '}' :: rest) = ' ' :: '}' :: braceSpace rest
braceSpace (c :: '}' :: rest) =
  if not (isSpace c) then c :: ' ' :: '}' :: braceSpace rest
                     else c :: '}' :: braceSpace rest
braceSpace (c :: rest) = c :: braceSpace rest

-- Treat an entire symbolic run as one operator. A configured operator such
-- as "$" must never rewrite a longer name such as "<$>" or "$>".
operatorSpace : List (List Char) -> List Char -> List Char
operatorSpace ops cs =
  let (indent, body) = span isSpace cs
   in indent ++ go Nothing body
  where
    go : Maybe Char -> List Char -> List Char
    go _ [] = []
    go prev (c :: rest) =
      if isSymChar c then
        let (tail, after) = span isSymChar rest
            op = c :: tail
            beforeSpace = maybe False (\p => not (isSpace p || elem p ['(', '[', '{'])) prev
            afterSpace = maybe False (\n => not (isSpace n || elem n [')', ']', '}', ',', ';'])) (head' after)
            formatted = if elem op ops then
                          (if beforeSpace then [' '] else []) ++ op ++
                          (if afterSpace then [' '] else [])
                        else op
         in formatted ++ go (Just (foldl (\_, next => next) c tail)) after
      else c :: go (Just c) rest

standardOps : List (List Char)
standardOps = map unpack [":", "=", "==", "/=", ":=", "||", "&&", "++", "<-", "->", "=>"]

-- Remove trailing commas in record-like contexts: `, }` -> ` }`
removeTrailingComma : List Char -> List Char
removeTrailingComma [] = []
removeTrailingComma ('\\' :: c :: rest) = '\\' :: c :: removeTrailingComma rest
removeTrailingComma ('"' :: rest) = '"' :: goStr rest
  where
    goStr : List Char -> List Char
    goStr [] = []
    goStr ('\\' :: c :: cs) = '\\' :: c :: goStr cs
    goStr ('"' :: cs) = '"' :: removeTrailingComma cs
    goStr (c :: cs) = c :: goStr cs
removeTrailingComma (',' :: rest) =
  let after = dropWhile (== ' ') rest
   in case after of
        ('}' :: _) => ' ' :: removeTrailingComma after
        (']' :: _) => ' ' :: removeTrailingComma after
        _          => ',' :: removeTrailingComma rest
removeTrailingComma (c :: rest) = c :: removeTrailingComma rest

||| Apply all per-line transforms to a single line.
export
-- True if the line is a doc comment (|||) or a line comment (--).
-- These should only get safe transforms (tabs, trailing whitespace).
isCommentLine : List Char -> Bool
isCommentLine cs =
  let trimmed = dropWhile isSpace cs
   in charsStartsWith (unpack "|||") trimmed
   || charsStartsWith (unpack "--") trimmed

export
transformLine : (doPerLine : Bool) -> List (List Char) -> FormattingOptions -> String -> String
transformLine False _   _    s = s
transformLine True  ops opts s =
  let cs    = unpack s
      -- Safe transforms: always apply
      cs1   = if opts.insertSpaces then tabToSpaces opts.tabSize cs else cs
      cs2   = case opts.trimTrailingWhitespace of
                Just True => trimTrailingWS cs1
                _         => cs1
   in if isCommentLine cs2
         then pack cs2  -- Comments: only safe transforms
         else
           -- Code transforms: spacing normalization
           let collapsed = collapseInteriorSpaces cs2
               commas = commaSpace collapsed
               braces = braceSpace commas
               operators = operatorSpace (standardOps ++ ops) braces
            in pack (removeTrailingComma operators)

sourceTokens : String -> Either (StopReason, Int, Int, String)
                       (List (WithBounds ()), List (WithBounds Token))
sourceTokens src = IdrisLexer.lex (concatMap lexerLine (sourceLines src))
  where
    lexerLine : (String, String) -> String
    lexerLine (text, ending) = if ending == "" then text else text ++ "\n"

lexicalProtection : String -> Maybe (SortedSet Int, SortedSet Int)
lexicalProtection src = case sourceTokens src of
  Left _ => Nothing
  Right (comments, tokens) => do
    let docs = mapMaybe (\tok => case tok.val of
                   DocComment _ => Just tok.bounds
                   _ => Nothing) tokens
    let commentLines = foldl addBounds empty (map bounds comments ++ docs)
    protected <- collect [] commentLines tokens
    pure (protected, commentLines)
  where
    addBounds : SortedSet Int -> Bounds -> SortedSet Int
    addBounds acc b = foldl (flip insert) acc [b.startLine .. b.endLine]

    collect : List Bounds -> SortedSet Int -> List (WithBounds Token) -> Maybe (SortedSet Int)
    collect [] acc [] = Just acc
    collect (_ :: _) _ [] = Nothing
    collect stack acc (tok :: toks) = case tok.val of
      StringBegin _ _ => collect (tok.bounds :: stack) acc toks
      StringEnd => case stack of
        [] => Nothing
        start :: rest => collect rest (addBounds acc (union start tok.bounds)) toks
      CharLit _ => collect stack (addBounds acc tok.bounds) toks
      CGDirective _ => collect stack (addBounds acc tok.bounds) toks
      Unrecognised _ => Nothing
      _ => collect stack acc toks

protectedLines : String -> Maybe (SortedSet Int)
protectedLines = map fst . lexicalProtection

-- Comments divide structural formatting into runs. Keep the exact number
-- of separator lines at each boundary, including when coding starts directly
-- after a comment. Lexical bounds keep comment-like text in strings out.
normalizeAroundComments : Bool -> Bool -> SortedSet Int -> List String -> List String
normalizeAroundComments structural alignment comments rows =
  go False [] (zip [0 .. cast (length rows)] rows)
  where
    splitEdge : Bool -> List String -> (List String, List String)
    splitEdge True rows = Data.List.span ((== "") . trim) rows
    splitEdge False rows = ([], rows)

    formatRun : Bool -> Bool -> List String -> List String
    formatRun afterComment beforeComment rows =
      let (leading, rest) = splitEdge afterComment rows
          (trailing, middle) = splitEdge beforeComment (reverse rest)
          formatted = normalizeStructure structural alignment (reverse middle)
       in leading ++ dropWhileEnd ((== "") . trim) formatted ++ reverse trailing

    go : Bool -> List String -> List (Int, String) -> List String
    go afterComment run [] = formatRun afterComment False (reverse run)
    go afterComment run ((line, row) :: rest) =
      if contains line comments
        then formatRun afterComment True (reverse run) ++ (row :: go True [] rest)
        else go afterComment (row :: run) rest

protectedText : SortedSet Int -> List (String, String) -> List String
protectedText protected ls =
  map (fst . snd) $ filter (\(i, _) => contains i protected) $
    zip [0 .. cast (length ls)] ls

formatCodeLine : Bool -> List (List Char) -> FormattingOptions
              -> SortedSet Int -> Int -> String -> String
formatCodeLine enabled ops opts protected line text =
  if contains line protected then text else transformLine enabled ops opts text

trailingEndings : List (String, String) -> List String
trailingEndings ls = case reverse ls of
  ("", "") :: rest => go rest
  _ => []
  where
    go : List (String, String) -> List String
    go [] = []
    go (("", ending) :: rest) = ending :: go rest
    go ((_, ending) :: _) = [ending]

endingOptions : FormattingOptions -> String -> String -> String
endingOptions opts eol src =
  case trailingEndings (sourceLines src) of
    [] => if opts.insertFinalNewline == Just True then src ++ eol else src
    _ :: extra =>
      if opts.trimFinalNewlines == Just True
        then let chars = unpack src
                 count = sum (map (length . unpack) extra)
              in pack (take (minus (length chars) count) chars)
        else src

export
formatIdrisSource : (doPerLine : Bool) -> (doStructural : Bool) -> (doAlignment : Bool)
                 -> List (List Char) -> FormattingOptions -> String -> (literate : Bool) -> String
formatIdrisSource perLine structural alignment ops opts src literate =
  if literate then src else case lexicalProtection src of
    Nothing => src
    Just (protected, comments) =>
      let ls = sourceLines src
          endings = filter (/= "") (map snd ls)
          eol = fromMaybe "\n" (head' endings)
          transformed = zipWith (\i, (text, ending) =>
                           (formatCodeLine perLine ops opts protected i text, ending))
                         [0 .. cast (length ls)] ls
          lineResult = concatMap (uncurry (++)) transformed
          body = dropWhileEnd ((== "") . fst) transformed
          structured = normalizeAroundComments structural alignment comments (map fst body)
          candidate = if all (== eol) endings && (structural || alignment)
                        then concat (intersperse eol (dropWhileEnd ((== "") . trim) structured)) ++
                             concat (reverse (trailingEndings transformed))
                        else lineResult
          safe = case protectedLines candidate of
            Just after => if protectedText protected ls == protectedText after (sourceLines candidate)
                            then candidate else lineResult
            Nothing => lineResult
       in endingOptions opts eol safe

export
formatIdrisSourceRange : (doPerLine : Bool) -> List (List Char) -> FormattingOptions
                      -> String -> (literate : Bool) -> String
formatIdrisSourceRange perLine ops opts src literate =
  formatIdrisSource perLine False False ops opts src literate

commonPrefix : List Char -> List Char -> List Char
commonPrefix (x :: xs) (y :: ys) = if x == y then x :: commonPrefix xs ys else []
commonPrefix _ _ = []

-- Use a valid EOF coordinate even when the original has no final newline.
export
computeEdits : String -> String -> List TextEdit
computeEdits original formatted =
  if original == formatted then [] else
    let ls = sourceLines original
        line = foldl (\_, (text, _) => text) "" ls
        eof = MkPosition (cast (length ls) - 1) (utf16Length (unpack line))
     in [MkTextEdit (MkRange (MkPosition 0 0) eof) formatted]

lineEdit : Int -> String -> String -> Maybe TextEdit
lineEdit line before after =
  if before == after then Nothing else
    let old = unpack before
        new = unpack after
        sharedStart = commonPrefix old new
        oldRest = drop (length sharedStart) old
        newRest = drop (length sharedStart) new
        suffix = commonPrefix (reverse oldRest) (reverse newRest)
        start = MkPosition line (utf16Length sharedStart)
        end = MkPosition line (utf16Length old - utf16Length suffix)
     in Just $ MkTextEdit (MkRange start end) (pack (take (minus (length newRest) (length suffix)) newRest))

export
formatRangeEdits : List (List Char) -> FormattingOptions -> String -> Range -> List TextEdit
formatRangeEdits ops opts src range =
  let ls = sourceLines src in
  if not (validPosition ls range.start && validPosition ls range.end) then [] else
  case protectedLines src of
    Nothing => []
    Just protected =>
      let selected = take (cast (max 0 (range.end.line - range.start.line + 1))) $
                       drop (cast range.start.line) ls
          edits = zipWith (\line, (text, _) =>
                    lineEdit line text (formatCodeLine True ops opts protected line text))
                    [range.start.line .. range.end.line] selected
       in filter (\edit =>
            (range.start.line, range.start.character) <=
              (edit.range.start.line, edit.range.start.character) &&
            (edit.range.end.line, edit.range.end.character) <=
              (range.end.line, range.end.character) &&
            (edit.range.start.line, edit.range.start.character) <
              (range.end.line, range.end.character)) (catMaybes edits)

export
formatOnTypeEdits : List (List Char) -> FormattingOptions -> String -> Position -> Char
                 -> List TextEdit
formatOnTypeEdits ops opts src pos ch = fromMaybe [] $ do
  let ls = sourceLines src
  True <- pure (validPosition ls pos) | False => Nothing
  let line = if ch == '\n' && pos.line > 0 then pos.line - 1 else pos.line
  (text, _) <- lineAt line ls
  protected <- protectedLines src
  pure $ maybe [] pure $ lineEdit line text (formatCodeLine True ops opts protected line text)
