import Lean.Elab.Command
import Lean.Data.Json
import Lean.Meta.Basic
import PhysicsLogic

/-! Export actual elaborated route records, including parameterized source maps.
This is a documentation projection, not a replacement for the fidelity audit. -/

open Lean Meta Elab Command PhysicsLogic.Logic

set_option maxRecDepth 10000
set_option maxHeartbeats 16000000

private structure ExportedRoute where
  identifier : String
  kind : String
  predecessors : Array String
  steps : Array String
  outputs : Array String
deriving ToJson

private structure ExportedPaper where
  paper : String
  routes : Array ExportedRoute
deriving ToJson

private partial def listValues (value : Expr) : MetaM (Array Expr) := do
  let value ← whnf value
  if value.isAppOf ``List.nil then return #[]
  unless value.isAppOf ``List.cons do
    throwError "Route export expected an elaborated list: {value}"
  let args := value.getAppArgs
  unless args.size == 3 do throwError "Malformed route list: {value}"
  return #[args[1]!] ++ (← listValues args[2]!)

private def constructorLabel (value : Expr) : MetaM String := do
  let value ← whnf value
  let .const name _ := value.getAppFn
    | throwError "Route export expected a concrete identifier: {value}"
  let .ctorInfo constructor ← getConstInfo name
    | throwError "Route export expected a constructor: {name}"
  unless constructor.numFields == 0 do
    throwError "Route identifier {name} has fields; a lossless encoding is required"
  return name.getString!

private def identifierList (projection : Name) (route : Expr) : MetaM (Array String) := do
  (← listValues (← mkAppM projection #[route])).mapM constructorLabel

private def paperRoutes (paper : Name) : MetaM (Array ExportedRoute) := do
  let environment ← getEnv
  let direct := Name.str paper "routedArgument"
  let nested := Name.str (Name.str paper "SourceMap") "routedArgument"
  let name := if environment.contains direct then direct else nested
  let value ← mkConstWithFreshMVarLevels name
  forallTelescope (← inferType value) fun parameters _ => do
    let routes ← listValues (← mkAppM ``RoutedArgument.routes #[mkAppN value parameters])
    routes.mapM fun route => do
      return {
        identifier := ← constructorLabel (← mkAppM ``ArgumentRoute.id #[route])
        kind := ← constructorLabel (← mkAppM ``ArgumentRoute.kind #[route])
        predecessors := ← identifierList ``ArgumentRoute.dependsOn route
        steps := ← identifierList ``ArgumentRoute.steps route
        outputs := ← identifierList ``ArgumentRoute.outputs route
      }

run_cmd do
  let environment ← getEnv
  let modules := environment.allImportedModuleNames.filter fun name =>
    let parts := name.toString.splitOn "."
    parts.length == 4 && name.toString.startsWith "PhysicsLogic.Papers." &&
      name.toString.endsWith ".Fidelity"
  if modules.isEmpty then throwError "Route export found no active fidelity modules"
  let mut papers : Array ExportedPaper := #[]
  for module in modules do
    let paper := module.getPrefix
    let routes ← liftTermElabM <| paperRoutes paper
    if routes.isEmpty then throwError "Route export found no routes for {paper}"
    papers := papers.push { paper := paper.getString!, routes := routes }
  liftIO <| IO.println s!"PHYSICSLOGIC_ROUTE_DETAILS|{(toJson papers).compress}"
