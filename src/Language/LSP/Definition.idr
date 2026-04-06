module Language.LSP.Definition

import Core.Context
import Core.Core
import Core.Directory
import Core.Env
import Core.FC
import Core.Metadata
import Core.Name.Namespace
import Core.Options
import Data.List
import Data.SortedMap
import Data.String
import Data.String.Parser
import Data.URI
import Language.LSP.Message
import Language.LSP.Utils
import Libraries.Data.PosMap
import Server.Configuration
import Server.Log
import Server.Utils
import System.File
import System.Path

mkLocation' : Ref Ctxt Defs
           => Ref LSPConf LSPConfiguration
           => OriginDesc -> (Int, Int) -> (Int, Int) -> Core (Maybe Location)
mkLocation' origin (sline, scol) (eline, ecol) = do
  defs <- get Ctxt
  let PhysicalIdrSrc modIdent = origin
    | _ => logD GotoDefinition "Origin doesn't have an Idris file attached to it \{show origin}" >> pure Nothing
  let wdir = defs.options.dirs.working_dir
  let pkg_dirs = filter (/= ".") (defs.options.dirs.extra_dirs ++ defs.options.dirs.package_dirs)
  let exts = show <$> listOfExtensions
  Just fname_abs <- catch
      (Just . (wdir </>) <$> nsToSource replFC modIdent) -- Try local source first
      -- if not found, try looking for the file amongst the loaded packages.
      (const $ firstAvailable $ do
        pkg_dir <- pkg_dirs
        -- Assume that if the package dir is relative, then it must be relative to
        -- the working directory of the running Idris2 instance.
        let pkg_dir_abs = ifThenElse (isRelative pkg_dir) (wdir </> pkg_dir) pkg_dir
        ext <- exts
        pure (pkg_dir_abs </> toPath modIdent <.> ext))
    | _ => logD GotoDefinition "Can't find file for module \{show modIdent}" >> pure Nothing

  let fname_abs_uri = "file://\{systemPathToURIPath fname_abs}"

  -- Escape is needed, filename may contain characters reserved in URI, like whitespace
  let Right uri = escapeAndParseURI fname_abs_uri
    | Left err => do logE GotoDefinition "URI parse error: \{err} \{show (fname_abs_uri, sline, scol)}"
                     pure Nothing

  pure $ Just $ MkLocation uri (MkRange (MkPosition sline scol) (MkPosition eline ecol))

export
mkLocation : Ref Ctxt Defs
          => Ref LSPConf LSPConfiguration
          => FC -> Core (Maybe Location)
mkLocation (MkFC f s e) = mkLocation' f s e
mkLocation (MkVirtualFC f s e) = mkLocation' f s e
mkLocation _ = pure Nothing

gotoImportDefinition : Ref Ctxt Defs
                    => Ref MD Metadata
                    => Ref LSPConf LSPConfiguration
                    => DocumentURI -> (line : Int) -> (col : Int) -> Core (Maybe Location)
gotoImportDefinition uri line col = do
  Just content <- gets LSPConf (map snd . lookup uri . virtualDocuments)
    | Nothing => do logD GotoDefinition "No virtual document for \{show uri}"
                    pure Nothing
  let (_, rest) = splitAt (cast line) (lines content)
  let Just importLine = Data.List.head' rest
    | Nothing => pure Nothing
  -- Parse the module name out of the import line so goto works from anywhere
  -- on the line (import keyword, whitespace, or the module name itself).
  -- Handles: import Foo.Bar, import public Foo.Bar, import Foo.Bar as F
  let ws = words importLine
  let Just modStr = case ws of
        ("import" :: "public" :: mn :: _) => Just mn
        ("import" :: mn :: _)             => Just mn
        _                                 => Nothing
    | Nothing => do logD GotoDefinition "Not an import line: \{importLine}"
                    pure Nothing
  let modIdent = nsAsModuleIdent (mkNamespace modStr)
  logI GotoDefinition "Resolving import module \{modStr}"
  mkLocation' (PhysicalIdrSrc modIdent) (0, 0) (0, 0)

export
gotoDefinition : Ref Ctxt Defs
              => Ref MD Metadata
              => Ref LSPConf LSPConfiguration
              => DefinitionParams -> Core (Maybe Location)
gotoDefinition params = do
  logI GotoDefinition "Checking for \{show params.textDocument.uri} at \{show params.position}"
  -- Check actual doc
  Just (actualUri, _) <- gets LSPConf openFile
    | Nothing => logE GotoDefinition "No open file" >> pure Nothing
  let True = actualUri == params.textDocument.uri
      | False => do
          logD GotoDefinition "Expected request for the currently opened file \{show actualUri}, instead received \{show params.textDocument.uri}"
          pure Nothing

  let line = params.position.line
  let col  = params.position.character

  nameLocs <- gets MD nameLocMap
  let Just (_, name) = findPointInTreeLoc (line, col) nameLocs
    | Nothing => do
        logD GotoDefinition "No name in nameLocMap at \{show line}:\{show col}, trying import resolution"
        gotoImportDefinition params.textDocument.uri line col
  logI GotoDefinition "Found name \{show name}"

  Nothing <- findTypeAt $ anyWithName name $ within (line, col)
    | Just _ => do
        -- Local variable: jump to its binding site (first occurrence in metadata)
        logD GotoDefinition "\{show name} is a local name, searching for binding site"
        nameLocs <- gets MD nameLocMap
        let allOccurrences = filter (\(_, n) => n == name) (toList nameLocs)
        case allOccurrences of
          ((fc, _) :: _) => do
            logI GotoDefinition "Found binding site for local \{show name}"
            mkLocation (justFC fc)
          [] => do logD GotoDefinition "No binding site found for \{show name}"
                   pure Nothing

  context <- gets Ctxt gamma
  Just globalDef <- lookupCtxtExact name context
    | Nothing => logD GotoDefinition "\{show name} is not in the global context" >> pure Nothing
  logI GotoDefinition "Found definition of \{show name}"

  mkLocation globalDef.location
