module Language.LSP.CodeLens

import Core.Context
import Core.Core
import Core.Metadata
import Idris.REPL.Opts
import Idris.Syntax
import Language.JSON
import Language.LSP.Message
import Language.LSP.Metavars
import Server.Configuration
import Server.Log
import Server.Utils

-- Build two code lenses (Generate definition + Expression search)
-- for a single hole metavariable.
holeToLenses : Metavar -> List CodeLens
holeToLenses h =
  case h.location of
    Nothing  => []
    Just loc =>
      let rng = loc.range
          mkLens : String -> String -> CodeLens
          mkLens title kind = MkCodeLens
            { range   = rng
            , command = Just $ MkCommand
                { title     = title
                , command   = "editor.action.codeAction"
                , arguments = Just [JObject [("kind", JString kind)]]
                }
            , data_   = Nothing
            }
      in [ mkLens "Generate definition" "refactor.rewrite.GenerateDef"
         , mkLens "Expression search"   "refactor.rewrite.ExprSearch"
         ]

export
codeLens : Ref Ctxt Defs
        => Ref Syn SyntaxInfo
        => Ref ROpts REPLOpts
        => Ref MD Metadata
        => Ref LSPConf LSPConfiguration
        => CodeLensParams -> Core (List CodeLens)
codeLens params = do
  logI Channel "Code lenses for \{show params.textDocument.uri}"
  holes  <- metavarsCmd
  let lenses = holes >>= holeToLenses
  logI Channel "Code lens: produced \{show (length lenses)} lenses for \{show (length holes)} holes"
  pure lenses
