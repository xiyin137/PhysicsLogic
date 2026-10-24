import PhysicsLogic.Logic.Route
import Mathlib.Data.List.Nodup

/-!
# Semantic Realization of Paper Arguments

Source maps describe what a paper claims and how it orders its steps. This
module connects that syntax to propositions without asserting that any physical
claim is true. Paper modules prove the semantic rules for their declared steps
from explicit hypotheses. For ordinary non-reductio routes, the shared executor
then derives route outputs from those rules and the checked argument order.
-/

set_option autoImplicit false

namespace PhysicsLogic.Logic

universe u v w x y

namespace PaperArgument

variable {ClaimId : Type u} {StepId : Type v} {Atom : Type w}

private def findClaimFormula? [DecidableEq ClaimId] (id : ClaimId) :
    List (Claim ClaimId Atom) → Option (Formula Atom)
  | [] => none
  | claim :: rest =>
      if claim.id = id then
        some claim.formula
      else
        findClaimFormula? id rest

/-- The formula declared for a claim identifier, when that claim is present. -/
def claimFormula? [DecidableEq ClaimId]
    (argument : PaperArgument ClaimId StepId Atom)
    (id : ClaimId) : Option (Formula Atom) :=
  findClaimFormula? id argument.claims

/--
A source-mapped claim holds when its declared formula evaluates under the
given paper-local semantic interpretation.
-/
def ClaimHolds [DecidableEq ClaimId]
    (argument : PaperArgument ClaimId StepId Atom)
    (interpret : Atom → Prop) (id : ClaimId) : Prop :=
  match argument.claimFormula? id with
  | some formula => formula.eval interpret
  | none => False

/-- Every claim in the supplied identifier list holds. -/
def ClaimsHold [DecidableEq ClaimId]
    (argument : PaperArgument ClaimId StepId Atom)
    (interpret : Atom → Prop) (ids : List ClaimId) : Prop :=
  ∀ id ∈ ids, argument.ClaimHolds interpret id

/--
A source-mapped step is semantically sound when the interpreted premises
imply the interpreted conclusion. Physical principles and imported
calculations therefore remain explicit hypotheses of paper-specific
certificates rather than acquiring truth from their source-map labels.

A reductio hypothesis is different: it introduces a temporary assumption into
a subargument and therefore is not required to hold globally. Its later uses
remain ordinary premise-sensitive steps, and discharging it into a negated
conclusion remains an ordinary semantic obligation.
-/
def StepSound [DecidableEq StepId] [DecidableEq ClaimId]
    (argument : PaperArgument ClaimId StepId Atom)
    (interpret : Atom → Prop) (id : StepId) : Prop :=
  ∀ step ∈ argument.steps,
    step.id = id →
      argument.ClaimsHold interpret step.premises →
        if step.justification = .reductioHypothesis then
          True
        else
          argument.ClaimHolds interpret step.conclusion

/-- Every step in the supplied identifier list is semantically sound. -/
def StepsSound [DecidableEq StepId] [DecidableEq ClaimId]
    (argument : PaperArgument ClaimId StepId Atom)
    (interpret : Atom → Prop) (ids : List StepId) : Prop :=
  ∀ id ∈ ids, argument.StepSound interpret id

/--
Certify a step from the semantic rule attached to its uniquely declared
source-map entry. The no-duplicate identifier hypothesis is supplied by the
argument's structural well-formedness proof.
-/
theorem stepSound_of_lookup
    [DecidableEq StepId] [DecidableEq ClaimId]
    (argument : PaperArgument ClaimId StepId Atom)
    (interpret : Atom → Prop) (id : StepId)
    (expected : ArgumentStep StepId ClaimId)
    (stepIdsNodup : argument.stepIds.Nodup)
    (lookup : argument.step? id = some expected)
    (rule :
      argument.ClaimsHold interpret expected.premises →
        argument.ClaimHolds interpret expected.conclusion) :
    argument.StepSound interpret id := by
  intro declared declaredMem declaredId premises
  have expectedMem :=
    argument.step_mem_of_step?_eq_some id expected lookup
  have expectedId :=
    argument.step_id_eq_of_step?_eq_some id expected lookup
  have sameId : declared.id = expected.id :=
    declaredId.trans expectedId.symm
  have declaredEqExpected : declared = expected :=
    List.inj_on_of_nodup_map stepIdsNodup
      declaredMem expectedMem sameId
  subst declared
  split
  · trivial
  · exact rule premises

/--
Certify the introduction of a temporary reductio hypothesis without asserting
that the hypothesis is globally true under the paper interpretation.
-/
theorem stepSound_of_reductio_hypothesis_lookup
    [DecidableEq StepId] [DecidableEq ClaimId]
    (argument : PaperArgument ClaimId StepId Atom)
    (interpret : Atom → Prop) (id : StepId)
    (stepIdsNodup : argument.stepIds.Nodup)
    (lookup :
      (argument.step? id).map ArgumentStep.justification =
        some .reductioHypothesis) :
    argument.StepSound interpret id := by
  cases stepLookup : argument.step? id with
  | none =>
      simp [stepLookup] at lookup
  | some expected =>
      have expectedJustification :
          expected.justification = .reductioHypothesis := by
        simpa [stepLookup] using lookup
      intro declared declaredMem declaredId _
      have expectedMem :=
        argument.step_mem_of_step?_eq_some id expected stepLookup
      have expectedId :=
        argument.step_id_eq_of_step?_eq_some id expected stepLookup
      have sameId : declared.id = expected.id :=
        declaredId.trans expectedId.symm
      have declaredEqExpected : declared = expected :=
        List.inj_on_of_nodup_map stepIdsNodup
          declaredMem expectedMem sameId
      subst declared
      simp [expectedJustification]

/--
Certify a step by its looked-up premise list and conclusion. This is the
normal interface for paper coverage proofs: the source map fixes the rule,
while the caller proves its paper-local semantic implication.
-/
theorem stepSound_of_rule_lookup
    [DecidableEq StepId] [DecidableEq ClaimId]
    (argument : PaperArgument ClaimId StepId Atom)
    (interpret : Atom → Prop) (id : StepId)
    (premiseIds : List ClaimId) (conclusionId : ClaimId)
    (stepIdsNodup : argument.stepIds.Nodup)
    (lookup :
      argument.stepRule? id = some (premiseIds, conclusionId))
    (rule :
      argument.ClaimsHold interpret premiseIds →
        argument.ClaimHolds interpret conclusionId) :
    argument.StepSound interpret id := by
  cases stepLookup : argument.step? id with
  | none =>
      simp [PaperArgument.stepRule?, stepLookup] at lookup
  | some expected =>
      have ruleFields :
          (expected.premises, expected.conclusion) =
            (premiseIds, conclusionId) := by
        simpa [PaperArgument.stepRule?, stepLookup] using lookup
      have premisesEq : expected.premises = premiseIds :=
        congrArg Prod.fst ruleFields
      have conclusionEq : expected.conclusion = conclusionId :=
        congrArg Prod.snd ruleFields
      apply stepSound_of_lookup
        argument interpret id expected stepIdsNodup stepLookup
      intro premises
      rw [premisesEq] at premises
      rw [conclusionEq]
      exact rule premises

/--
Certify a premise-free declared step when its conclusion has been supplied as
an explicit setup assumption, definition, calculation output, or open
obligation. Steps with premises must use `stepSound_of_rule_lookup`.
-/
theorem stepSound_of_conclusion_lookup
    [DecidableEq StepId] [DecidableEq ClaimId]
    (argument : PaperArgument ClaimId StepId Atom)
    (interpret : Atom → Prop) (id : StepId)
    (conclusionId : ClaimId)
    (stepIdsNodup : argument.stepIds.Nodup)
    (lookup :
      argument.stepRule? id = some ([], conclusionId))
    (conclusion : argument.ClaimHolds interpret conclusionId) :
    argument.StepSound interpret id :=
  stepSound_of_rule_lookup
    argument interpret id [] conclusionId stepIdsNodup lookup
      (fun _premises => conclusion)

theorem claimHolds_of_formula
    [DecidableEq ClaimId]
    (argument : PaperArgument ClaimId StepId Atom)
    (interpret : Atom → Prop) (id : ClaimId) (formula : Formula Atom)
    (lookup : argument.claimFormula? id = some formula)
    (holds : formula.eval interpret) :
    argument.ClaimHolds interpret id := by
  simp [ClaimHolds, lookup, holds]

/-- Recover the interpreted formula from a checked source-map claim. -/
theorem formula_eval_of_claimHolds
    [DecidableEq ClaimId]
    (argument : PaperArgument ClaimId StepId Atom)
    (interpret : Atom → Prop) (id : ClaimId) (formula : Formula Atom)
    (lookup : argument.claimFormula? id = some formula)
    (holds : argument.ClaimHolds interpret id) :
    formula.eval interpret := by
  simpa [ClaimHolds, lookup] using holds

end PaperArgument

namespace RoutedArgument

variable
  {ClaimId : Type u} {StepId : Type v} {Atom : Type w}
  {RouteId : Type x} {RouteKind : Type y}

/--
Semantic truth propagates through an ordered, structurally derivable sequence
of sound steps when the sequence contains no temporary reductio introduction.
The resulting claim list is exactly the one computed by `claimsAfterSteps`.
-/
theorem claimsHold_after_nonreductio_steps
    [DecidableEq StepId] [DecidableEq ClaimId]
    (paper : PaperArgument ClaimId StepId Atom)
    (interpret : Atom → Prop)
    (available : List ClaimId) (stepIds : List StepId)
    (availableHolds : paper.ClaimsHold interpret available)
    (stepsSound : paper.StepsSound interpret stepIds)
    (derivable :
      stepsDerivableFrom paper available stepIds = true)
    (noReductio :
      stepsContainNoReductio paper stepIds = true) :
    paper.ClaimsHold interpret
      (claimsAfterSteps paper available stepIds) := by
  induction stepIds generalizing available with
  | nil =>
      simpa [claimsAfterSteps] using availableHolds
  | cons stepId rest inductionHypothesis =>
      cases stepLookup : paper.step? stepId with
      | none =>
          simp [stepsDerivableFrom, stepLookup] at derivable
      | some step =>
          have derivableParts :
              step.premises.all available.contains = true ∧
                stepsDerivableFrom paper
                  (step.conclusion :: available) rest = true := by
            simpa [stepsDerivableFrom, stepLookup] using derivable
          have premisesHold :
              paper.ClaimsHold interpret step.premises := by
            intro premise premiseMem
            apply availableHolds premise
            apply List.contains_iff_mem.mp
            exact
              (List.all_eq_true.mp derivableParts.1)
                premise premiseMem
          have selectedSound :=
            stepsSound stepId (by simp)
          have conclusionHolds :=
            selectedSound step
              (paper.step_mem_of_step?_eq_some
                stepId step stepLookup)
              (paper.step_id_eq_of_step?_eq_some
                stepId step stepLookup)
              premisesHold
          have noReductioHead :
              step.justification ≠ .reductioHypothesis := by
            unfold stepsContainNoReductio at noReductio
            have selected :
                (match paper.step? stepId with
                  | none => false
                  | some selectedStep =>
                      selectedStep.justification !=
                        .reductioHypothesis) = true :=
              (List.all_eq_true.mp noReductio)
                stepId (by simp)
            simpa [stepLookup] using selected
          have selectedConclusion :
              paper.ClaimHolds interpret step.conclusion := by
            simpa [noReductioHead] using conclusionHolds
          have extendedHolds :
              paper.ClaimsHold interpret
                (step.conclusion :: available) := by
            intro claim claimMem
            simp only [List.mem_cons] at claimMem
            rcases claimMem with rfl | claimMem
            · exact selectedConclusion
            · exact availableHolds claim claimMem
          have restSound :
              paper.StepsSound interpret rest := by
            intro restId restMem
            exact stepsSound restId (by simp [restMem])
          have restNoReductio :
              stepsContainNoReductio paper rest = true := by
            unfold stepsContainNoReductio at noReductio ⊢
            apply List.all_eq_true.mpr
            intro restId restMem
            exact
              (List.all_eq_true.mp noReductio)
                restId (by simp [restMem])
          simpa [claimsAfterSteps, stepLookup] using
            inductionHypothesis
              (available := step.conclusion :: available)
              extendedHolds restSound derivableParts.2
                restNoReductio

/--
Every declared output of a named source route holds under the semantic
interpretation. This is the proof obligation discharged by paper-specific
Lean theorems.
-/
def RouteOutputsHold [DecidableEq RouteId] [DecidableEq ClaimId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind)
    (interpret : Atom → Prop) (id : RouteId) : Prop :=
  match routed.route? id with
  | some route => routed.argument.ClaimsHold interpret route.outputs
  | none => False

/-- Every source-mapped inference step in a named route is semantically sound. -/
def RouteStepsSound
    [DecidableEq RouteId] [DecidableEq StepId] [DecidableEq ClaimId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind)
    (interpret : Atom → Prop) (id : RouteId) : Prop :=
  match routed.route? id with
  | some route => routed.argument.StepsSound interpret route.steps
  | none => False

/--
A route is fully certified only when both its individual steps and its
declared outputs are semantically checked.
-/
def RouteSemanticallyCertified
    [DecidableEq RouteId] [DecidableEq StepId] [DecidableEq ClaimId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind)
    (interpret : Atom → Prop) (id : RouteId) : Prop :=
  routed.RouteStepsSound interpret id ∧
    routed.RouteOutputsHold interpret id

/-- Every route named in the supplied identifier list is semantically certified. -/
def RoutesSemanticallyCertified
    [DecidableEq RouteId] [DecidableEq StepId] [DecidableEq ClaimId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind)
    (interpret : Atom → Prop) (ids : List RouteId) : Prop :=
  ∀ id ∈ ids, routed.RouteSemanticallyCertified interpret id

/-- A claim is part of the declared public output interface of a route. -/
def RouteDeclaresOutput
    [DecidableEq RouteId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind)
    (id : RouteId) (claim : ClaimId) : Prop :=
  match routed.route? id with
  | some route => claim ∈ route.outputs
  | none => False

theorem routeDeclaresOutput_of_lookup
    [DecidableEq RouteId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind)
    (id : RouteId) (claim : ClaimId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routed.route? id = some route)
    (outputMem : claim ∈ route.outputs) :
    routed.RouteDeclaresOutput id claim := by
  simp [RouteDeclaresOutput, lookup, outputMem]

/--
Recover a declared output proposition from a semantic route certificate.
This is the paper-facing elimination rule for route interfaces: descendants
can consume predecessor physics without asking callers to restate it.
-/
theorem claimHolds_of_route_certificate
    [DecidableEq RouteId] [DecidableEq StepId] [DecidableEq ClaimId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind)
    (interpret : Atom → Prop) (id : RouteId) (claim : ClaimId)
    (certificate : routed.RouteSemanticallyCertified interpret id)
    (declared : routed.RouteDeclaresOutput id claim) :
    routed.argument.ClaimHolds interpret claim := by
  have outputsHold : routed.RouteOutputsHold interpret id :=
    certificate.2
  unfold RouteDeclaresOutput at declared
  cases lookup : routed.route? id with
  | none =>
      simp [lookup] at declared
  | some route =>
      have routeOutputs :
          routed.argument.ClaimsHold interpret route.outputs := by
        simpa [RouteOutputsHold, lookup] using outputsHold
      have claimMem : claim ∈ route.outputs := by
        simpa [lookup] using declared
      exact routeOutputs claim claimMem

/--
Recover the interpreted formula of a declared output directly from a route
certificate and the checked claim table.
-/
theorem formula_eval_of_route_certificate
    [DecidableEq RouteId] [DecidableEq StepId] [DecidableEq ClaimId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind)
    (interpret : Atom → Prop) (id : RouteId) (claim : ClaimId)
    (formula : Formula Atom)
    (certificate : routed.RouteSemanticallyCertified interpret id)
    (declared : routed.RouteDeclaresOutput id claim)
    (formulaLookup :
      routed.argument.claimFormula? claim = some formula) :
    formula.eval interpret :=
  PaperArgument.formula_eval_of_claimHolds
    routed.argument interpret claim formula formulaLookup
      (claimHolds_of_route_certificate
        routed interpret id claim certificate declared)

theorem routeOutputsHold_of_lookup
    [DecidableEq RouteId] [DecidableEq ClaimId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind)
    (interpret : Atom → Prop) (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routed.route? id = some route)
    (outputsHold :
      routed.argument.ClaimsHold interpret route.outputs) :
    routed.RouteOutputsHold interpret id := by
  simp [RouteOutputsHold, lookup, outputsHold]

/--
Certified predecessor routes make every inherited public output semantically
available. This theorem is the bridge from the route dependency graph to the
claim-level executor.
-/
theorem routeDependencyClaimsHold_of_certified_routes
    [DecidableEq RouteId] [DecidableEq StepId] [DecidableEq ClaimId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind)
    (interpret : Atom → Prop)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (routeIdsNodup : routed.routeIds.Nodup)
    (dependenciesCertified :
      routed.RoutesSemanticallyCertified interpret
        (routed.routeDependencyIds route)) :
    routed.argument.ClaimsHold interpret
      (routed.routeDependencyClaims route) := by
  intro claim claimMem
  unfold routeDependencyClaims at claimMem
  rcases List.mem_flatMap.mp claimMem with
    ⟨dependencyRoute, dependencyRouteMem, claimInFilteredOutputs⟩
  have dependencyRouteData :=
    List.mem_filter.mp dependencyRouteMem
  have dependencyIdMem :
      dependencyRoute.id ∈ routed.routeDependencyIds route :=
    List.contains_iff_mem.mp dependencyRouteData.2
  have dependencyCertificate :=
    dependenciesCertified dependencyRoute.id dependencyIdMem
  have dependencyLookup :
      routed.route? dependencyRoute.id = some dependencyRoute :=
    routed.route?_eq_some_of_mem
      dependencyRoute dependencyRouteData.1 routeIdsNodup
  have dependencyOutputsHold :
      routed.argument.ClaimsHold interpret dependencyRoute.outputs := by
    simpa [RouteOutputsHold, dependencyLookup] using
      dependencyCertificate.2
  exact
    dependencyOutputsHold claim
      (List.mem_filter.mp claimInFilteredOutputs).1

/--
For a non-reductio route, semantic truth of the dependency claims propagates
through its ordered sound steps to every structurally available output.
Unlike `routeOutputsHold_of_lookup`, this theorem does not take an independent
proof of the outputs: their truth is computed from the route graph.
-/
theorem routeOutputsHold_of_sound_nonreductio_steps
    [DecidableEq RouteId] [DecidableEq StepId] [DecidableEq ClaimId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind)
    (interpret : Atom → Prop) (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routed.route? id = some route)
    (dependencyClaimsHold :
      routed.argument.ClaimsHold interpret
        (routed.routeDependencyClaims route))
    (stepsSound :
      routed.argument.StepsSound interpret route.steps)
    (derivable :
      stepsDerivableFrom routed.argument
        (routed.routeDependencyClaims route) route.steps = true)
    (noReductio :
      stepsContainNoReductio routed.argument route.steps = true)
    (outputsAvailable :
      route.outputs.all
        (claimsAfterSteps routed.argument
          (routed.routeDependencyClaims route) route.steps).contains =
        true) :
    routed.RouteOutputsHold interpret id := by
  apply routeOutputsHold_of_lookup
    routed interpret id route lookup
  have allAvailableClaimsHold :=
    claimsHold_after_nonreductio_steps
      routed.argument interpret
        (routed.routeDependencyClaims route) route.steps
        dependencyClaimsHold stepsSound derivable noReductio
  intro output outputMem
  apply allAvailableClaimsHold output
  apply List.contains_iff_mem.mp
  exact
    (List.all_eq_true.mp outputsAvailable)
      output outputMem

/--
Compositional certification for an ordinary route. Once its dependency claims
hold and each declared step is sound, the checked route structure supplies the
output half of `RouteSemanticallyCertified`.
-/
theorem routeSemanticallyCertified_of_sound_nonreductio_steps
    [DecidableEq RouteId] [DecidableEq StepId] [DecidableEq ClaimId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind)
    (interpret : Atom → Prop) (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routed.route? id = some route)
    (dependencyClaimsHold :
      routed.argument.ClaimsHold interpret
        (routed.routeDependencyClaims route))
    (stepsSound :
      routed.argument.StepsSound interpret route.steps)
    (derivable :
      stepsDerivableFrom routed.argument
        (routed.routeDependencyClaims route) route.steps = true)
    (noReductio :
      stepsContainNoReductio routed.argument route.steps = true)
    (outputsAvailable :
      route.outputs.all
        (claimsAfterSteps routed.argument
          (routed.routeDependencyClaims route) route.steps).contains =
        true) :
    routed.RouteSemanticallyCertified interpret id := by
  constructor
  · simpa [RouteStepsSound, lookup] using stepsSound
  · exact
      routeOutputsHold_of_sound_nonreductio_steps
        routed interpret id route lookup dependencyClaimsHold
          stepsSound derivable noReductio outputsAvailable

/--
Graph-level compositional certification for an ordinary route. Certificates
for its transitive predecessor routes supply the inherited claims; sound local
steps then derive this route's outputs.
-/
theorem routeSemanticallyCertified_of_certified_dependencies
    [DecidableEq RouteId] [DecidableEq StepId] [DecidableEq ClaimId]
    (routed : RoutedArgument ClaimId StepId Atom RouteId RouteKind)
    (interpret : Atom → Prop) (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routed.route? id = some route)
    (routeIdsNodup : routed.routeIds.Nodup)
    (dependenciesCertified :
      routed.RoutesSemanticallyCertified interpret
        (routed.routeDependencyIds route))
    (stepsSound :
      routed.argument.StepsSound interpret route.steps)
    (derivable :
      stepsDerivableFrom routed.argument
        (routed.routeDependencyClaims route) route.steps = true)
    (noReductio :
      stepsContainNoReductio routed.argument route.steps = true)
    (outputsAvailable :
      route.outputs.all
        (claimsAfterSteps routed.argument
          (routed.routeDependencyClaims route) route.steps).contains =
        true) :
    routed.RouteSemanticallyCertified interpret id :=
  routeSemanticallyCertified_of_sound_nonreductio_steps
    routed interpret id route lookup
      (routeDependencyClaimsHold_of_certified_routes
        routed interpret route routeIdsNodup dependenciesCertified)
      stepsSound derivable noReductio outputsAvailable

end RoutedArgument

end PhysicsLogic.Logic
