import PhysicsLogic.Logic.Argument
import Mathlib.Data.List.Nodup

/-!
# Argument Routes

A paper may contain several derivations, computations, counterexamples, or
interpretive extensions. Routes group paper-local steps without imposing a
global taxonomy on their scientific content.
-/

set_option autoImplicit false

namespace PhysicsLogic.Logic

universe u v w x y

structure ArgumentRoute
    (RouteId : Type u) (RouteKind : Type v)
    (StepId : Type w) (ClaimId : Type x) where
  id : RouteId
  kind : RouteKind
  /--
  Immediate predecessor routes. Claims established by their transitive
  predecessors are inherited by the dependency closure.
  -/
  dependsOn : List RouteId
  steps : List StepId
  outputs : List ClaimId
deriving Repr

structure RoutedArgument
    (ClaimId : Type u) (StepId : Type v) (Atom : Type w)
    (RouteId : Type x) (RouteKind : Type y) where
  argument : PaperArgument ClaimId StepId Atom
  routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId)
deriving Repr

namespace RoutedArgument

variable
  {ClaimId : Type u} {StepId : Type v} {Atom : Type w}
  {RouteId : Type x} {RouteKind : Type y}

def routeIds
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind) :
    List RouteId :=
  routed.routes.map ArgumentRoute.id

def routeStepIds
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind) :
    List StepId :=
  (routed.routes.map ArgumentRoute.steps).flatten

private def findRoute? [DecidableEq RouteId] (id : RouteId) :
    List (ArgumentRoute RouteId RouteKind StepId ClaimId) →
      Option (ArgumentRoute RouteId RouteKind StepId ClaimId)
  | [] => none
  | route :: rest =>
      if route.id = id then
        some route
      else
        findRoute? id rest

/-- The source-mapped route with the requested identifier, when present. -/
def route? [DecidableEq RouteId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind)
    (id : RouteId) :
    Option (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  findRoute? id routed.routes

private theorem findRoute?_eq_some_of_mem
    [DecidableEq RouteId]
    (routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId))
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (routeMem : route ∈ routes)
    (routeIdsNodup : (routes.map ArgumentRoute.id).Nodup) :
    findRoute? route.id routes = some route := by
  induction routes with
  | nil =>
      simp at routeMem
  | cons first rest inductionHypothesis =>
      simp only [findRoute?]
      split
      · rename_i sameId
        have firstEqRoute : first = route :=
          List.inj_on_of_nodup_map routeIdsNodup
            (by simp) routeMem sameId
        simp [firstEqRoute]
      · rename_i differentId
        apply inductionHypothesis
        · rcases List.mem_cons.mp routeMem with firstEq | restMem
          · subst route
            exact False.elim (differentId rfl)
          · exact restMem
        · exact routeIdsNodup.tail

/--
In a route table with unique identifiers, looking up a declared route by its
own identifier returns that exact route object.
-/
theorem route?_eq_some_of_mem
    [DecidableEq RouteId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (routeMem : route ∈ routed.routes)
    (routeIdsNodup : routed.routeIds.Nodup) :
    routed.route? route.id = some route :=
  findRoute?_eq_some_of_mem
    routed.routes route routeMem routeIdsNodup

private def routeOrderValidFrom [DecidableEq RouteId]
    (available : List RouteId) :
    List (ArgumentRoute RouteId RouteKind StepId ClaimId) → Bool
  | [] => true
  | route :: rest =>
      route.dependsOn.all available.contains &&
        routeOrderValidFrom (route.id :: available) rest

def routeOrderValid [DecidableEq RouteId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind) : Bool :=
  routeOrderValidFrom [] routed.routes

def routeOutputsProduced [DecidableEq StepId] [DecidableEq ClaimId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind) : Bool :=
  routed.routes.all fun route =>
    let routeConclusions :=
      (routed.argument.steps.filter fun step =>
        route.steps.contains step.id).map ArgumentStep.conclusion
    route.outputs.all routeConclusions.contains

/--
Expand a set of route identifiers by one dependency edge, iterated with
enough fuel to traverse any acyclic graph on the declared routes.
-/
private def expandRouteDependencies [DecidableEq RouteId]
    (routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId)) :
    Nat → List RouteId → List RouteId
  | 0, routeIds => routeIds
  | fuel + 1, routeIds =>
      let discovered :=
        (routes.filter fun route => routeIds.contains route.id).flatMap
          ArgumentRoute.dependsOn
      if discovered.all routeIds.contains then
        routeIds
      else
        expandRouteDependencies routes fuel
          (routeIds ++ discovered).eraseDups

private theorem expandRouteDependencies_nil
    [DecidableEq RouteId]
    (routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId))
    (fuel : Nat) :
    expandRouteDependencies routes fuel [] = [] := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
      simp only [expandRouteDependencies]
      have noSelected :
          routes.filter (fun route =>
            ([] : List RouteId).contains route.id) = [] := by
        induction routes with
        | nil => rfl
        | cons route rest _ =>
            simp
      rw [noSelected]
      rfl

/--
All direct and inherited route dependencies. The route-order check separately
ensures that the declared graph is acyclic and topologically ordered.
-/
def routeDependencyIds [DecidableEq RouteId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId) :
    List RouteId :=
  expandRouteDependencies routed.routes routed.routes.length route.dependsOn

/--
The public semantic interface inherited from predecessor routes. Descendants
receive only declared route outputs, not every internal intermediate claim.
Outputs still carrying a temporary reductio origin are excluded.
-/
def routeDependencyClaims
    [DecidableEq RouteId] [DecidableEq StepId] [DecidableEq ClaimId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId) :
    List ClaimId :=
  let dependencyIds := routed.routeDependencyIds route
  (routed.routes.filter fun candidate =>
    dependencyIds.contains candidate.id).flatMap fun candidate =>
      candidate.outputs.filter fun claimId =>
        !routed.argument.claimDependsOnJustification
          claimId .reductioHypothesis

theorem routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
    [DecidableEq RouteId] [DecidableEq StepId] [DecidableEq ClaimId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (noDependencies : route.dependsOn = []) :
    routed.routeDependencyClaims route = [] := by
  unfold routeDependencyClaims routeDependencyIds
  rw [noDependencies, expandRouteDependencies_nil]
  simp

def reductioScopesAreRouteLocal
    [DecidableEq StepId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind) : Bool :=
  routed.routes.all fun route =>
    route.steps.all fun stepId =>
      match routed.argument.step? stepId with
      | none => false
      | some step =>
          step.discharges.all route.steps.contains

def routeOutputsDischargeTemporaryAssumptions
    [DecidableEq ClaimId] [DecidableEq StepId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind) : Bool :=
  routed.routes.all fun route =>
    route.outputs.all fun claimId =>
      !routed.argument.claimDependsOnJustification
        claimId .reductioHypothesis

def routeOutputJustificationBasis
    [DecidableEq RouteId] [DecidableEq ClaimId] [DecidableEq StepId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind)
    (id : RouteId) :
    List (ClaimId × List JustificationStatus) :=
  match routed.route? id with
  | none => []
  | some route =>
      route.outputs.map fun claimId =>
        (claimId, routed.argument.claimJustifications claimId)

def routeOutputDependsOnJustification
    [DecidableEq RouteId] [DecidableEq ClaimId] [DecidableEq StepId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind)
    (id : RouteId) (status : JustificationStatus) : Bool :=
  (routed.routeOutputJustificationBasis id).any fun output =>
    output.2.contains status

def claimsAfterSteps
    [DecidableEq StepId]
    (paper : PaperArgument ClaimId StepId Atom) :
    List ClaimId → List StepId → List ClaimId
  | available, [] => available
  | available, stepId :: rest =>
      match paper.step? stepId with
      | none => claimsAfterSteps paper available rest
      | some step =>
          claimsAfterSteps paper (step.conclusion :: available) rest

def stepsDerivableFrom
    [DecidableEq StepId] [DecidableEq ClaimId]
    (paper : PaperArgument ClaimId StepId Atom)
    (available : List ClaimId) : List StepId → Bool
  | [] => true
  | stepId :: rest =>
      match paper.step? stepId with
      | none => false
      | some step =>
          step.premises.all available.contains &&
            stepsDerivableFrom paper
              (step.conclusion :: available) rest

def stepsContainNoReductio
    [DecidableEq StepId]
    (paper : PaperArgument ClaimId StepId Atom)
    (stepIds : List StepId) : Bool :=
  stepIds.all fun stepId =>
    match paper.step? stepId with
    | none => false
    | some step =>
        step.justification != .reductioHypothesis

def routeDependenciesSuffice
    [DecidableEq RouteId] [DecidableEq StepId] [DecidableEq ClaimId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind) : Bool :=
  routed.routes.all fun route =>
    stepsDerivableFrom routed.argument
      (routed.routeDependencyClaims route) route.steps

def routeOutputsAvailableAfterSteps
    [DecidableEq RouteId] [DecidableEq StepId] [DecidableEq ClaimId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind) : Bool :=
  routed.routes.all fun route =>
    let available :=
      claimsAfterSteps routed.argument
        (routed.routeDependencyClaims route) route.steps
    route.outputs.all available.contains

def wellFormed
    [DecidableEq RouteId] [DecidableEq StepId] [DecidableEq ClaimId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind) : Bool :=
  routed.routeIds.Nodup &&
    routed.routeStepIds.Nodup &&
    routed.argument.stepIds.all routed.routeStepIds.contains &&
    routed.routeStepIds.all routed.argument.stepIds.contains &&
    routed.routes.all (fun route =>
      !route.steps.isEmpty && !route.outputs.isEmpty) &&
    routed.routes.all (fun route =>
      route.dependsOn.all routed.routeIds.contains) &&
    routed.routes.all (fun route =>
      route.outputs.all routed.argument.claimIds.contains) &&
    routed.routeOrderValid &&
    routed.routeOutputsProduced &&
    routed.reductioScopesAreRouteLocal &&
    routed.routeOutputsDischargeTemporaryAssumptions &&
    routed.routeDependenciesSuffice &&
    routed.routeOutputsAvailableAfterSteps

theorem wellFormed_implies_routeOrderValid
    [DecidableEq RouteId] [DecidableEq StepId] [DecidableEq ClaimId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind)
    (wellFormed : routed.wellFormed = true) :
    routed.routeOrderValid = true := by
  unfold RoutedArgument.wellFormed at wellFormed
  cases routeOrder : routed.routeOrderValid with
  | false => simp [routeOrder] at wellFormed
  | true => rfl

theorem wellFormed_implies_routeDependenciesSuffice
    [DecidableEq RouteId] [DecidableEq StepId] [DecidableEq ClaimId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind)
    (wellFormed : routed.wellFormed = true) :
    routed.routeDependenciesSuffice = true := by
  unfold RoutedArgument.wellFormed at wellFormed
  cases dependencies : routed.routeDependenciesSuffice with
  | false => simp [dependencies] at wellFormed
  | true => rfl

theorem wellFormed_implies_temporary_assumptions_do_not_escape
    [DecidableEq RouteId] [DecidableEq StepId] [DecidableEq ClaimId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind)
    (wellFormed : routed.wellFormed = true) :
    routed.reductioScopesAreRouteLocal = true ∧
      routed.routeOutputsDischargeTemporaryAssumptions = true := by
  unfold RoutedArgument.wellFormed at wellFormed
  constructor
  · cases scopeCheck : routed.reductioScopesAreRouteLocal with
    | false => simp [scopeCheck] at wellFormed
    | true => rfl
  · cases discharged :
      routed.routeOutputsDischargeTemporaryAssumptions with
    | false => simp [discharged] at wellFormed
    | true => rfl

end RoutedArgument

end PhysicsLogic.Logic
