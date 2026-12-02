module Server.DocumentText

import Data.List
import Data.Maybe
import Data.OneOf
import Data.String
import Language.LSP.Message.Location
import Language.LSP.Message.TextDocument

-- Keep separators separate from the text and retain the empty line at EOF.
export
sourceLines : String -> List (String, String)
sourceLines = split [] . unpack
  where
    split : List Char -> List Char -> List (String, String)
    split acc [] = [(pack (reverse acc), "")]
    split acc ('\r' :: '\n' :: rest) = (pack (reverse acc), "\r\n") :: split [] rest
    split acc ('\r' :: rest) = (pack (reverse acc), "\r") :: split [] rest
    split acc ('\n' :: rest) = (pack (reverse acc), "\n") :: split [] rest
    split acc (c :: rest) = split (c :: acc) rest

utf16Width : Char -> Int
utf16Width c = if ord c > 65535 then 2 else 1

export
utf16Length : List Char -> Int
utf16Length = sum . map utf16Width

export
lineAt : Int -> List a -> Maybe a
lineAt n xs = if n < 0 then Nothing else head' (drop (cast n) xs)

columnOffset : Int -> List Char -> Maybe Nat
columnOffset 0 _ = Just 0
columnOffset col [] = Nothing
columnOffset col (c :: cs) =
  if col < 0 then Nothing else S <$> columnOffset (col - utf16Width c) cs

export
validPosition : List (String, String) -> Position -> Bool
validPosition ls pos = case lineAt pos.line ls of
  Nothing => False
  Just (text, _) => isJust (columnOffset pos.character (unpack text))

positionOffset : List (String, String) -> Position -> Maybe Nat
positionOffset ls pos = do
  let (earlier, remaining) = splitAt (cast pos.line) ls
  (line, _) <- if pos.line < 0 then Nothing else head' remaining
  col <- columnOffset pos.character (unpack line)
  pure (sum (map (\(text, eol) => length (unpack text) + length (unpack eol)) earlier) + col)

applyChange : Maybe String
           -> OneOf [TextDocumentContentChangeEvent, TextDocumentContentChangeEventWithRange]
           -> Either String (Maybe String)
applyChange _ (Here (MkTextDocumentContentChangeEvent text)) = Right (Just text)
applyChange Nothing (There (Here _)) = Left "No synchronized text for incremental change"
applyChange (Just source) (There (Here (MkTextDocumentContentChangeEventWithRange range _ text))) = do
  let ls = sourceLines source
  Just start <- pure (positionOffset ls range.start) | Nothing => Left "Invalid change start"
  Just end <- pure (positionOffset ls range.end) | Nothing => Left "Invalid change end"
  if start > end then Left "Reversed change range"
    else let chars = unpack source
          in Right $ Just $ pack (take start chars) ++ text ++ pack (drop end chars)

applyChange _ _ = Left "Unsupported content change"

export
changeDocument : List (OneOf [TextDocumentContentChangeEvent, TextDocumentContentChangeEventWithRange])
              -> Maybe String -> Either String String
changeDocument changes content = do
  Just result <- foldlM applyChange content changes | Nothing => Left "No synchronized text"
  pure result
