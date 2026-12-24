import Lean
import Conformance.Oracle

open Lean Elab Command

namespace Conformance.Link

/-- Constants from the Lean core are trusted, so the walk stops at them. -/
def isCoreConstant (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some idx =>
    let root := env.header.moduleNames[idx.toNat]!.getRoot
    root == `Init || root == `Std || root == `Lean
  | none => false

/-- Walks the definitions reachable from `roots` outside the Lean core and returns the first one
that is swapped for another implementation at run time (`implemented_by`, `extern`) or that the
kernel does not unfold (`opaque`; for `partial def`, which produces one, the stored value is only an
`Inhabited` default, not the code that runs). -/
def findReplacedConstant (env : Environment) (roots : Array Name) : Option Name := Id.run do
  let mut visited : NameSet := {}
  let mut pending := roots
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if visited.contains name || isCoreConstant env name then
      continue
    visited := visited.insert name
    if (Lean.Compiler.getImplementedBy? env name).isSome || Lean.isExtern env name then
      return some name
    match env.find? name with
    | some (.opaqueInfo _) => return some name
    | some (.defnInfo info) =>
      pending := pending ++ info.type.getUsedConstants ++ info.value.getUsedConstants
    | _ => pure ()
  return none

/-- Splits a statement `∀ x, rel x (model x)` into the relation constant `rel` and the application
`rel … x (model x)` under the binder, or gives the reason it is not one. -/
def splitStatement (type : Expr) : Except String (Name × Expr) := do
  match type.consumeMData with
  | .forallE _ _ body _ =>
    let body := body.consumeMData
    if body.isForall then
      throw "the statement has more than one universal quantifier"
    match body.getAppFn.consumeMData with
    | .const rel _ => return (rel, body)
    | _ => throw "the body of the statement is not headed by a relation constant"
  | _ => throw "the statement is not a universal statement over one input"

def theoremType (env : Environment) (name : Name) : Except String Expr :=
  match env.find? name with
  | some (.thmInfo info) => .ok info.type
  | some _ => .error s!"{name} is not a theorem"
  | none => .error s!"unknown constant {name}"

/-- Whether `body` is `rel p… x (model q… x)` for the bound variable `x` (loose bound variable 0),
where the leading arguments `p…` and `q…` (parameters, instances) do not mention `x`. -/
def appliesRelationToModel (body : Expr) (rel model : Name) : Bool :=
  let args := body.getAppArgs
  if !body.getAppFn.consumeMData.isConstOf rel || args.size < 2 then
    false
  else
    let modelApp := args.back!.consumeMData
    let modelArgs := modelApp.getAppArgs
    let inputIsBoundVar (e : Expr) : Bool := e.consumeMData matches .bvar 0
    inputIsBoundVar args[args.size - 2]! && modelApp.getAppFn.consumeMData.isConstOf model &&
      modelArgs.size > 0 && inputIsBoundVar modelArgs.back! &&
      (args.extract 0 (args.size - 2)).all (!·.hasLooseBVars) &&
      (modelArgs.extract 0 (modelArgs.size - 1)).all (!·.hasLooseBVars)

private def resolveName (stx : Syntax) : CommandElabM Name :=
  liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx

/-- `#require_relation thm rel model` fails unless `thm : ∀ x, rel x (model x)` and neither `rel` nor
`model` relies on a definition that is replaced at run time. -/
elab "#require_relation " thm:ident rel:ident model:ident : command => do
  let env ← getEnv
  let thmName ← resolveName thm
  let relName ← resolveName rel
  let modelName ← resolveName model
  let type ← match theoremType env thmName with
    | .ok type => pure type
    | .error message => throwErrorAt thm message
  let (_, body) ← match splitStatement type with
    | .ok result => pure result
    | .error message => throwErrorAt thm "{thmName}: {message}"
  unless appliesRelationToModel body relName modelName do
    throwErrorAt thm "{thmName} does not state `{relName} x ({modelName} x)` for its input x"
  if let some bad := findReplacedConstant env #[relName, modelName] then
    throwErrorAt thm "{thmName}: {bad} is replaced at run time (implemented_by, extern or opaque)"
  logInfo "link ok"

/-- `#require_oracle entry thm` fails unless `entry` hands the relation of `thm` to
`Conformance.oracleMain` and nothing it relies on is replaced at run time. -/
elab "#require_oracle " entry:ident thm:ident : command => do
  let env ← getEnv
  let entryName ← resolveName entry
  let thmName ← resolveName thm
  let type ← match theoremType env thmName with
    | .ok type => pure type
    | .error message => throwErrorAt thm message
  let (relName, _) ← match splitStatement type with
    | .ok result => pure result
    | .error message => throwErrorAt thm "{thmName}: {message}"
  let some (.defnInfo info) := env.find? entryName
    | throwErrorAt entry "{entryName} is not a definition"
  let value := info.value.consumeMData
  let args := value.getAppArgs
  -- `@oracleMain I O codec gen R inst`: the relation is the fifth argument.
  unless value.getAppFn.consumeMData.isConstOf ``Conformance.oracleMain && args.size == 6 &&
      args[4]!.consumeMData.isConstOf relName do
    throwErrorAt entry "{entryName} is not `Conformance.oracleMain` applied to the relation {relName}"
  if let some bad := findReplacedConstant env #[entryName] then
    throwErrorAt entry "{entryName}: {bad} is replaced at run time (implemented_by, extern or opaque)"
  logInfo "link ok"

end Conformance.Link