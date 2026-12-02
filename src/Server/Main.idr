||| Implementation of a Idris2 LSP Server.
|||
||| (C) The Idris Community, 2021
module Server.Main

import Core.Context
import Core.Core
import Core.Options
import Core.Directory
import Core.InitPrimitives
import Core.Metadata
import Core.UnifyState
import Compiler.Common
import Data.List1
import Data.String
import Idris.CommandLine
import Idris.Env
import Idris.REPL.Opts
import Idris.REPL.Common
import Idris.Package.Types
import Idris.SetOptions
import Idris.Syntax
import Idris.Version
import IdrisPaths
import Data.URI
import Language.JSON
import Language.LSP.Message
import Language.LSP.Utils
import Libraries.Utils.Path
import Server.Configuration
import Server.Folders
import Server.Log
import Server.ProcessMessage
import Server.Response
import Server.Utils
import Server.Version
import Idris.Version
import System
import System.Directory
import System.File

data Header = ContentLength Int | ContentType String | StartContent

Show Header where
  show (ContentLength l) = "Content-Length: " ++ show l
  show (ContentType s) = "Content-Type: " ++ s
  show StartContent = "stop"

headerPart : List Header -> String
headerPart [] = ""
headerPart (ContentLength l :: xs) = "Content-Length: " ++ show l ++ headerLineEnd ++ headerPart xs
headerPart (ContentType s :: xs) = "Content-Type: " ++ s ++ headerLineEnd ++ headerPart xs
headerPart (StartContent :: _) = headerLineEnd

parseHeader : String -> Maybe Header
parseHeader "\r\n" = Just StartContent
parseHeader str =
  if "Content-Length:" `isPrefixOf` str
     then let (_ ::: xs) = split (== ':') str in
              ContentLength <$> parseInteger (fastConcat xs)
     else if "Content-Type:" `isPrefixOf` str
             then let (_ ::: xs) = split (== ':') str in
                      Just $ ContentType (fastConcat xs)
             else Nothing

parseHeaderPart : (h : File) -> Core (Either FileError (Maybe Int))
parseHeaderPart h = do
  Right line <- coreLift $ fGetHeader h
    | Left err => pure $ Left err
  case parseHeader line of
    Just (ContentLength l) => parseHeaderPart h *> pure (Right (Just l))
    Just (ContentType s) => parseHeaderPart h
    Just StartContent => pure $ Right Nothing
    Nothing => pure $ Right Nothing

-- Extract the target workspace folder for a message, if multi-root routing
-- should apply.  Returns `Nothing` (so `withFolder` takes the fast path)
-- when fewer than two roots are advertised, or when the message has no
-- usable `params.textDocument.uri`.  Otherwise, returns the owning folder
-- via longest-prefix match.
extractTargetFolder : Ref LSPConf LSPConfiguration
                   => List (String, JSON) -> Core (Maybe String)
extractTargetFolder fields = do
  roots <- gets LSPConf workspaceRoots
  case roots of
    []     => pure Nothing
    [_]    => pure Nothing
    _ :: _ => pure $ do
      JObject ps <- lookup "params" fields
        | _ => Nothing
      JObject td <- lookup "textDocument" ps
        | _ => Nothing
      JString u <- lookup "uri" td
        | _ => Nothing
      let Right uri = escapeAndParseURI u
        | _ => Nothing
      folderForPath roots (uriPathToSystemPath uri.path)

handleMessage : Ref LSPConf LSPConfiguration
            => Ref Ctxt Defs
            => Ref UST UState
            => Ref Syn SyntaxInfo
            => Ref MD Metadata
            => Ref ROpts REPLOpts
            => Ref PostS PostSession
            => Ref Folders FolderStore
            => Core ()
handleMessage = do
  inputHandle <- gets LSPConf inputHandle
  Right (Just l) <- parseHeaderPart inputHandle
    | _ => do logD Channel "Cannot parse message header"
              sendUnknownResponseMessage parseError
              coreLift $ exitWith (ExitFailure 1)
  False <- coreLift $ fEOF inputHandle
    | True => coreLift $ exitWith (ExitFailure 1)
  Right msg <- coreLift $ fGetChars inputHandle l
    | Left err => do
        logE Server "Cannot retrieve body of message: \{show err}"
        sendUnknownResponseMessage $ internalError "Error while recovering the content part of a message"
        coreLift $ exitWith (ExitFailure 1)
  logD Channel "Received message: \{msg}"
  let Just msg = parse msg
    | _ => do logE Channel "Cannot parse message"
              sendUnknownResponseMessage parseError
  let JObject fields = msg
    | _ => do logE Channel "Message is not a JSON object"
              sendUnknownResponseMessage $ invalidRequest "Message is not object"
  let Just (JString "2.0") = lookup "jsonrpc" fields
    | _ => do logE Channel "Message has no jsonrpc field"
              sendUnknownResponseMessage (invalidRequest "jsonrpc is not \"2.0\"")
  -- Determine the target folder for this message (multi-root only).
  -- `Nothing` means `withFolder` takes the fast path: single-root clients
  -- or messages without a routable URI see no swap.
  target <- extractTargetFolder fields
  case lookup "method" fields of
    Just methodJSON => do -- request or notification
      case lookup "id" fields of
        Just idJSON => do -- request
          let Just id = fromJSON {a=OneOf [Int, String]} idJSON
            | _ => do logE Channel "Message id is not of the correct type"
                      sendUnknownResponseMessage (invalidRequest "id is not int or string")
          let Just method = fromJSON {a=Method Client Request} methodJSON
            | _ => do logE Channel "Method not found"
                      sendResponseMessage Initialize $ Failure (extend id) methodNotFound
          logI Channel "Received request for method \{show (toJSON method)}"
          let Just params = fromMaybeJSONParameters method (lookup "params" fields)
            | _ => do logE Channel "Message with method \{show (toJSON method)} has invalid parameters"
                      sendResponseMessage method $ Failure (extend id) (invalidParams "Invalid params for send \{show methodJSON}")
          -- handleRequest can be modified to use a callback if needed
          result <- withFolder target $ catch (handleRequest method params) $ \err => do
            logE Server "Error while handling request: \{show err}"
            resetContext (Virtual Interactive)
            pure $ Left (MkResponseError (Custom 4) (show err) JNull)
          sendResponseMessage method $ case result of
            Left error => Failure (extend id) error
            Right result => Success (extend id) result

        Nothing => do -- notification
          let Just method = fromJSON {a=Method Client Notification} methodJSON
            | _ => do logE Channel "Method not found"
                      sendUnknownResponseMessage methodNotFound
          logI Channel "Received notification for method \{show (toJSON method)}"
          let Just params = fromMaybeJSONParameters method (lookup "params" fields)
            | _ => do logE Channel "Message with method \{show (toJSON method)} has invalid parameters"
                      sendUnknownResponseMessage $ invalidParams "Invalid params for send \{show methodJSON}"
          withFolder target $ catch (handleNotification method params) $ \err => do
            logE Server "Error while handling notification: \{show err}"
            resetContext (Virtual Interactive)

    Nothing => do -- response
      let Just idJSON = lookup "id" fields
        | _ => do logE Channel "Received message with neither method nor id"
                  sendUnknownResponseMessage (invalidRequest "Message does not have method or id")
      logW Server "Ignoring response with id \{show idJSON}"

runServer : Ref LSPConf LSPConfiguration
         => Ref Ctxt Defs
         => Ref UST UState
         => Ref Syn SyntaxInfo
         => Ref MD Metadata
         => Ref ROpts REPLOpts
         => Ref PostS PostSession
         => Ref Folders FolderStore
         => Core ()
runServer = handleMessage >> runServer

startServer : IO ()
startServer =
  coreRun (do l <- newRef LSPConf defaultConfig
              Just cwd <- coreLift $ currentDir
                | Nothing => throw (InternalError "Can't get current directory")
              -- Run the compiler startup path once, against the process cwd.
              -- Subsequent folders (when withFolder is wired in) will call
              -- the same factory with their own paths.
              fs <- initFolderState cwd
              c <- newRef Ctxt fs.defs
              u <- newRef UST fs.ust
              m <- newRef MD fs.md
              s <- newRef Syn fs.syn
              o <- newRef ROpts fs.ropts
              -- Seed the folder store with cwd's state, so it's recognised
              -- as already-loaded and future withFolder calls for cwd take
              -- the fast path.
              f <- newRef Folders (seedFolderStore cwd fs)
              p <- newRef PostS defaultPost
              runServer)
    (\err => fPutStrLn stderr ("CRITICAL UNCAUGHT ERROR " ++ show err) *> exitWith (ExitFailure 1))
    (\res => pure ())

printVersion : IO ()
printVersion = do
  putStrLn "Idris2 LSP: \{ show Server.Version.version }"
  putStrLn "Idris2 API: \{ show Idris.Version.version }"

main : IO ()
main = do
  (_::args) <- getArgs
    | _ => putStrLn "Invalid command line"
  case args of
    ["--version"] => printVersion
    [] => startServer
    _ => putStrLn "Invalid Arguments"
