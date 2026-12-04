module Server.QuickFix

import Core.Context
import Core.Context.Context
import Core.Name
import Core.Core
import Core.Env
import Core.FC
import Core.Metadata
import Data.List
import Data.List1
import Data.String
import Idris.Pretty
import Idris.REPL.Opts
import Idris.Resugar
import Idris.Syntax
import Language.LSP.Message
import Language.JSON
import Server.Configuration
import Server.Diagnostics
import Server.Utils
import Server.Log

pShowMN : {vars : _} -> Term vars -> Env Term vars -> Doc IdrisAnn -> Doc IdrisAnn
pShowMN (Local _ _ _ p) env acc =
  case dropAllNS (nameAt p) of
       MN {} => acc <++> parens ("implicitly bound at" <++> pretty0 (getBinderLoc p env))
       _     => acc
pShowMN _ _ acc = acc

pshow : {vars : _}
     -> Ref Ctxt Defs
     => Ref Syn SyntaxInfo
     => Env Term vars
     -> Term vars
     -> Core String
pshow env tm = do
  defs <- get Ctxt
  ntm <- normaliseHoles defs env tm
  itm <- resugar env ntm
  pure $ show (pShowMN ntm env $ prettyTerm itm)

addMissingCases : Ref Ctxt Defs
               => Ref Syn SyntaxInfo
               => String -> List ClosedTerm -> Nat -> Core String
addMissingCases n [] k = pure ""
addMissingCases n (x :: xs) k =
  [| pure "\{!(pshow [] x)} = ?\{n}_missing_case_\{show k}\n" ++ addMissingCases n xs (S k) |]

findBlankLine : List String -> Int -> Int
findBlankLine [] acc = acc
findBlankLine (x :: xs) acc = if trim x == "" then acc else findBlankLine xs (acc + 1)

buildQuickfix : URI -> String -> Diagnostic -> TextEdit -> CodeAction
buildQuickfix uri msg diagnostic edit = MkCodeAction
  { title       = "QuickFix: \{msg}"
  , kind        = Just QuickFix
  , diagnostics = Just [diagnostic]
  , isPreferred = Just True
  , disabled    = Nothing
  , edit        = Just $ MkWorkspaceEdit
      { changes           = Just (singleton uri [edit])
      , documentChanges   = Nothing
      , changeAnnotations = Nothing
      }
  , command     = Nothing
  , data_       = Nothing
  }

-- The whole right-hand side of a parameterless definition has the declared
-- type. Restrict stubs to that case, with no local environment to reconstruct.
defineMissingValue : Ref LSPConf LSPConfiguration =>
                     Ref Ctxt Defs => Ref Syn SyntaxInfo => Ref ROpts REPLOpts =>
                     Maybe PublishDiagnosticsClientCapabilities ->
                     URI -> Name -> Error -> Core ()
defineMissingValue caps uri enclosing err@(UndefinedName loc name@(UN (Basic short))) = do
  Just fc <- pure (isNonEmptyFC loc) | Nothing => pure ()
  line <- getSourceLine (startLine fc + 1)
  True <- pure (line == Just (show (dropNS enclosing) ++ " = " ++ short)) | False => pure ()
  defs <- get Ctxt
  Just def <- lookupCtxtExact enclosing defs.gamma | Nothing => pure ()
  Just decl <- pure (isNonEmptyFC def.location) | Nothing => pure ()
  True <- pure (origin decl == origin fc && startCol decl == 0 && startLine decl < startLine fc)
    | False => pure ()
  previous <- getSourceLine (startLine decl)
  let False = maybe False (isPrefixOf "|||" . trim) previous | True => pure ()
  case def.type of
    Bind _ _ (Pi _ _ _ _) _ => pure ()
    ty => do
      rendered <- pshow [] ty
      diagnostic <- errorToDiagnostic caps uri Nothing err
      let pos = MkPosition (startLine decl) 0
      let stub = short ++ " : " ++ rendered ++ "\n" ++ short ++ " = ?" ++ short ++ "_rhs\n\n"
      let action = buildQuickfix uri ("Create definition " ++ short) diagnostic
                                  (MkTextEdit (MkRange pos pos) stub)
      update LSPConf { quickfixes $= ({isPreferred := Nothing} action ::) }
defineMissingValue caps uri enclosing (MaybeMisspelling err _) =
  defineMissingValue caps uri enclosing err
defineMissingValue _ _ _ _ = pure ()

qualifyNameActions : Ref LSPConf LSPConfiguration =>
                     Ref Ctxt Defs => Ref Syn SyntaxInfo => Ref ROpts REPLOpts =>
                     Maybe PublishDiagnosticsClientCapabilities ->
                     URI -> Error -> FC -> List Name -> Core ()
qualifyNameActions caps uri err loc names = do
  Just fc <- pure (isNonEmptyFC loc) | Nothing => pure ()
  True <- pure (startLine fc == endLine fc) | False => pure ()
  Just line <- getSourceLine (startLine fc + 1) | Nothing => pure ()
  let token = strSubstr (cast (startCol fc)) (cast (endCol fc - startCol fc)) line
  let qualified = filter (\case NS _ (UN (Basic name)) => name == token; _ => False)
                         (nub names)
  if length qualified < 2 then pure () else do
    diagnostic <- errorToDiagnostic caps uri Nothing err
    let actions = map (\name =>
          { isPreferred := Nothing } $
          buildQuickfix uri ("Qualify as " ++ show name) diagnostic
                        (MkTextEdit (cast fc) (show name))) qualified
    update LSPConf { quickfixes $= (actions ++) }

export
findQuickfix : Ref LSPConf LSPConfiguration
            => Ref Ctxt Defs
            => Ref Syn SyntaxInfo
            => Ref ROpts REPLOpts
            => Ref MD Metadata
            => (caps : Maybe PublishDiagnosticsClientCapabilities)
            -> (uri : URI)
            -> Error
            -> Core ()
findQuickfix caps uri (Fatal err) = findQuickfix caps uri err
findQuickfix caps uri (WhenUnifying fc _ _ x y err) = findQuickfix caps uri err
findQuickfix caps uri (InType _ _ err) = findQuickfix caps uri err
findQuickfix caps uri (InCon _ err) = findQuickfix caps uri err
findQuickfix caps uri (InLHS _ _ err) = findQuickfix caps uri err
findQuickfix caps uri (InRHS _ enclosing err) = do
  findQuickfix caps uri err
  defineMissingValue caps uri enclosing err
findQuickfix caps uri err@(PatternVariableUnifies fc fct env n tm) =
  whenJust (isNonEmptyFC fct) $ \fc => do
    diagnostic <- errorToDiagnostic caps uri Nothing err
    let textEdit = MkTextEdit (cast fc) (nameRoot n)
    let codeAction = buildQuickfix uri "Unify pattern names" diagnostic textEdit
    update LSPConf ({ quickfixes $= (codeAction ::) })
findQuickfix caps uri err@(ValidCase fc _ (Left tm)) =
  whenJust (isNonEmptyFC fc) $ \fc => do
    Just (f, args) <- (Utils.uncons' <=< init' <=< map words) <$> (getSourceLine (startLine fc + 1))
      | Nothing => logE QuickFix "Error while fetching source line" >> pure ()
    let line = unwords $ f :: args ++ ["=", "?\{f}_rhs_not_impossible"]
    diagnostic <- errorToDiagnostic caps uri Nothing err
    let textEdit = MkTextEdit (cast fc) line
    let codeAction = buildQuickfix uri "Remove impossible keyword" diagnostic textEdit
    update LSPConf ({ quickfixes $= (codeAction ::) })
findQuickfix caps uri err@(NotCovering fc n (MissingCases cs)) =
  whenJust (isNonEmptyFC fc) $ \fc => do
    cases <- addMissingCases !(prettyName n) cs 1
    let startline = startLine fc
    let endline = endLine fc
    src <- String.lines <$> getSource
    let blank = findBlankLine (drop (integerToNat (cast endline)) src) endline
    diagnostic <- errorToDiagnostic caps uri Nothing err
    let range = MkRange (MkPosition blank 0) (MkPosition blank 0)
    let textEdit = MkTextEdit range cases
    let missingCodeAction = buildQuickfix uri "Add missing cases" diagnostic textEdit
    let range = MkRange (MkPosition startline 0) (MkPosition startline 0)
    let textEdit = MkTextEdit range "partial\n"
    let partialCodeAction = buildQuickfix uri "Add partial annotation" diagnostic textEdit
    update LSPConf ({ quickfixes $= ([missingCodeAction, partialCodeAction] ++) })
findQuickfix caps uri err@(NotCovering fc n _) =
  whenJust (isNonEmptyFC fc) $ \fc => do
    diagnostic <- errorToDiagnostic caps uri Nothing err
    let startline = startLine fc
    let range = MkRange (MkPosition startline 0) (MkPosition startline 0)
    let textEdit = MkTextEdit range "partial\n"
    let codeAction = buildQuickfix uri "Add partial annotation" diagnostic textEdit
    update LSPConf ({ quickfixes $= (codeAction ::) })
findQuickfix caps uri err@(NotTotal fc n _) =
  whenJust (isNonEmptyFC fc) $ \fc => do
    diagnostic <- errorToDiagnostic caps uri Nothing err
    let startline = startLine fc
    let range = MkRange (MkPosition startline 0) (MkPosition startline 0)
    let textEdit = MkTextEdit range "covering\n"
    let codeAction = buildQuickfix uri "Add covering annotation" diagnostic textEdit
    update LSPConf ({ quickfixes $= (codeAction ::) })
findQuickfix caps uri err@(AmbiguousName loc names) =
  qualifyNameActions caps uri err loc names
findQuickfix caps uri err@(AmbiguousElab loc _ alternatives) = do
  names <- traverse (\(gamma, term) => case term of
    Ref _ _ name => Just <$> full gamma name
    _ => pure Nothing) alternatives
  qualifyNameActions caps uri err loc (catMaybes names)
findQuickfix caps uri err@(UndefinedName fc name@(UN _)) = do
  Just (PhysicalIdrSrc mod, _, _) <- pure (isNonEmptyFC fc) | _ => pure ()
  diagnostic <- errorToDiagnostic caps uri Nothing err
  update LSPConf { unresolvedImports $= ((mod, name, diagnostic) ::) }
findQuickfix caps uri (MaybeMisspelling err ns) =
  do findQuickfix caps uri err
     whenJust (isNonEmptyFC =<< getErrorLoc err) $ \fc => do
       diagnostic <- errorToDiagnostic caps uri Nothing err
       let range = cast fc
       let codeActions = map (\n => buildQuickfix uri "Replace with \{show n}" diagnostic (MkTextEdit range n)) . forget $ ns
       update LSPConf ({ quickfixes $= (codeActions ++) })
findQuickfix _ _ _ = pure ()
