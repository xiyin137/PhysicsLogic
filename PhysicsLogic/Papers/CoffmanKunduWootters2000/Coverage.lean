import PhysicsLogic.Papers.CoffmanKunduWootters2000
import PhysicsLogic.Papers.CoffmanKunduWootters2000.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Coffman-Kundu-Wootters 2000

Every source-map atom is interpreted by paper-local semantics, and every
declared route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.CoffmanKunduWootters2000

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : CKWTypes) where
  framework : DistributedEntanglementFramework T

namespace SemanticContext

variable {T : CKWTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .openingScope =>
      context.framework.OpeningScope
  | .tangleDefinitionCalculation =>
      context.framework.TangleDefinitionCalculation
  | .spinFlipTraceFormula =>
      context.framework.SpinFlipTraceFormulaAt
  | .pureStateSelection =>
      context.framework.PureStateSelection
  | .pureThreeQubitSetup =>
      context.framework.PureThreeQubitSetup
  | .pairTraceBoundCalculation =>
      context.framework.PairTraceBoundCalculation
  | .traceDeterminantIdentity =>
      context.framework.TraceDeterminantIdentityCalculation
  | .compositeTangleIdentification =>
      context.framework.CompositeTangleIdentification
  | .pureMonogamyBound =>
      context.framework.PureMonogamyBound
  | .sharedTripartiteConstraint =>
      context.framework.toTripartiteSharingContext
        |>.EstablishedTripartiteSharingConstraintAt
          context.framework.sharedTripartiteSharingModel
  | .mixedStateAveragingCalculation =>
      context.framework.MixedStateAveragingCalculation
  | .mixedMonogamyBound =>
      context.framework.MixedMonogamyBound
  | .saturatingFamilyCalculation =>
      context.framework.SaturatingFamilyCalculation
  | .pureBoundSharp =>
      context.framework.PureMonogamyBoundIsSharp
  | .alternativeMeasureAssessment =>
      context.framework.AlternativeMeasureAssessment
  | .alternativeMeasureResult =>
      context.framework.AlternativeMeasureResult
  | .entanglementOfFormationCounterexample =>
      context.framework.EntanglementOfFormationCounterexample
  | .residualTangleDefinition =>
      context.framework.ResidualTangleDefinition
  | .residualPolynomialCalculation =>
      context.framework.ResidualPolynomialCalculation
  | .threeWayTangleInterpretationContract =>
      context.framework.ThreeWayTangleInterpretation
  | .threeWayTangleInterpretation =>
      context.framework.ThreeWayTangleDecomposition
  | .threeWayTangleDecomposition =>
      context.framework.ResidualTangleDecompositionEquation
  | .ghzExample =>
      context.framework.GHZExampleCalculation
  | .wFamilyExample =>
      context.framework.WFamilyExampleCalculation
  | .arbitraryNQubitConjecture =>
      context.framework.arbitraryNQubitMonogamyConjecture
        context.framework.selectedRegime

def interpretFormula
    (context : SemanticContext T) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext T) : List (ClaimId × Prop) :=
  claims.map fun claim => (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context : SemanticContext T) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

private theorem atomClaim
    (context : SemanticContext T) (id : ClaimId) (atom : Atom)
    (lookup : argument.claimFormula? id = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.ClaimHolds context.interpretAtom id :=
  PaperArgument.claimHolds_of_formula
    argument context.interpretAtom id (.atom atom) lookup holds

private theorem certifyPremiseFreeStep
    (context : SemanticContext T)
    (id : StepId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some ([], conclusion))
    (holds : argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom id conclusion
      (by decide) lookup holds

private theorem certifyPremiseFreeAtomStep
    (context : SemanticContext T)
    (id : StepId) (conclusion : ClaimId) (atom : Atom)
    (stepLookup : argument.stepRule? id = some ([], conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  certifyPremiseFreeStep context id conclusion stepLookup
    (atomClaim context conclusion atom formulaLookup holds)

private theorem atomOfPremise
    (context : SemanticContext T)
    {premiseIds : List ClaimId}
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup :
      argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds
    argument context.interpretAtom id (.atom atom)
      formulaLookup (premises id membership)

private theorem certifyPremiseAwareStep
    (context : SemanticContext T)
    (id : StepId) (premiseIds : List ClaimId)
    (conclusion : ClaimId) (atom : Atom)
    (stepLookup :
      argument.stepRule? id = some (premiseIds, conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (derive :
      argument.ClaimsHold context.interpretAtom premiseIds ->
        context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premiseIds conclusion
      (by decide) stepLookup (fun premises =>
        atomClaim context conclusion atom formulaLookup (derive premises))

private theorem certifyIndependentRoute
    (context : SemanticContext T)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (noDependencies : route.dependsOn = [])
    (stepsSound : argument.StepsSound context.interpretAtom route.steps)
    (derivable :
      RoutedArgument.stepsDerivableFrom argument
        (routedArgument.routeDependencyClaims route) route.steps = true)
    (noReductio :
      RoutedArgument.stepsContainNoReductio argument route.steps = true)
    (outputs :
      route.outputs.all
        (RoutedArgument.claimsAfterSteps argument
          (routedArgument.routeDependencyClaims route)
            route.steps).contains = true) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom id := by
  apply
    RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
      routedArgument context.interpretAtom id route lookup
  · rw [
      routedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        route noDependencies]
    intro claim claimMem
    simp at claimMem
  · exact stepsSound
  · exact derivable
  · exact noReductio
  · exact outputs

theorem pure_monogamy_route_is_semantically_realized
    (context : SemanticContext T)
    (opening : context.framework.OpeningScope)
    (tangleDefinition : context.framework.TangleDefinitionCalculation)
    (spinFlipFormula : context.framework.SpinFlipTraceFormulaAt)
    (pureState :
      context.framework.pureStateOf
        context.framework.selectedPureState context.framework.selectedSystem)
    (composite : context.framework.CompositeTangleIdentification) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .pureMonogamy := by
  have stepsSound :
      argument.StepsSound context.interpretAtom pureRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScope, .defineTangle, .stateSpinFlipTraceFormula,
       .statePureState, .establishPureSetup,
       .calculatePairTraceBounds, .calculateTraceIdentity,
       .identifyCompositeTangle, .derivePureMonogamy,
       .establishSharedConstraint]
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateScope
        .scope .openingScope (by decide) (by rfl) opening
    · exact certifyPremiseFreeAtomStep context .defineTangle
        .tangleDefinition .tangleDefinitionCalculation
          (by decide) (by rfl) tangleDefinition
    · exact certifyPremiseFreeAtomStep context .stateSpinFlipTraceFormula
        .spinFlipFormula .spinFlipTraceFormula
          (by decide) (by rfl) spinFlipFormula
    · exact certifyPremiseFreeAtomStep context .statePureState
        .pureState .pureStateSelection (by decide) (by rfl) pureState
    · exact certifyPremiseAwareStep context .establishPureSetup
        [.scope, .pureState, .tangleDefinition]
        .pureSetup .pureThreeQubitSetup
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.opening_scope_pure_state_and_tangle_definition_establish_pure_setup
                (atomOfPremise context premises .scope
                  .openingScope (by simp) (by rfl))
                (atomOfPremise context premises .pureState
                  .pureStateSelection (by simp) (by rfl))
                (atomOfPremise context premises .tangleDefinition
                  .tangleDefinitionCalculation (by simp) (by rfl))
    · exact certifyPremiseAwareStep context .calculatePairTraceBounds
        [.spinFlipFormula] .pairTraceBounds .pairTraceBoundCalculation
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.spin_flip_trace_formula_establishes_pair_trace_bounds
                (atomOfPremise context premises .spinFlipFormula
                  .spinFlipTraceFormula (by simp) (by rfl))
    · exact certifyPremiseAwareStep context .calculateTraceIdentity
        [.spinFlipFormula] .traceIdentity .traceDeterminantIdentity
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.spin_flip_trace_formula_establishes_trace_determinant_identity
                (atomOfPremise context premises .spinFlipFormula
                  .spinFlipTraceFormula (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .identifyCompositeTangle
        .compositeIdentification .compositeTangleIdentification
          (by decide) (by rfl) composite
    · exact certifyPremiseAwareStep context .derivePureMonogamy
        [.pairTraceBounds, .traceIdentity, .compositeIdentification]
        .pureMonogamy .pureMonogamyBound
          (by decide) (by rfl) fun premises =>
            context.framework.pure_three_qubit_tangle_is_monogamous
              (atomOfPremise context premises .pairTraceBounds
                .pairTraceBoundCalculation (by simp) (by rfl))
              (atomOfPremise context premises .traceIdentity
                .traceDeterminantIdentity (by simp) (by rfl))
              (atomOfPremise context premises .compositeIdentification
                .compositeTangleIdentification (by simp) (by rfl))
    · exact certifyPremiseAwareStep context .establishSharedConstraint
        [.pureSetup, .pureMonogamy] .sharedConstraint
        .sharedTripartiteConstraint
          (by decide) (by rfl) fun premises =>
            let setup :=
              atomOfPremise context premises .pureSetup
                .pureThreeQubitSetup (by simp) (by rfl)
            context.framework.pure_monogamy_establishes_shared_constraint
              setup.1 setup.2.1
              (atomOfPremise context premises .pureMonogamy
                .pureMonogamyBound (by simp) (by rfl))
  exact certifyIndependentRoute
    context .pureMonogamy pureRoute (by rfl) (by rfl)
      stepsSound (by decide) (by decide) (by decide)

theorem mixed_extension_route_is_semantically_realized
    (context : SemanticContext T)
    (calculation : context.framework.MixedStateAveragingCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .mixedExtension := by
  have stepsSound :
      argument.StepsSound context.interpretAtom mixedRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateMixedAverage, .deriveMixedMonogamy]
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with rfl | rfl
    · exact certifyPremiseFreeAtomStep context .calculateMixedAverage
        .mixedCalculation .mixedStateAveragingCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveMixedMonogamy
        [.mixedCalculation] .mixedMonogamy .mixedMonogamyBound
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.optimal_decomposition_and_convexity_give_mixed_monogamy
                (atomOfPremise context premises .mixedCalculation
                  .mixedStateAveragingCalculation (by simp) (by rfl))
  exact certifyIndependentRoute
    context .mixedExtension mixedRoute (by rfl) (by rfl)
      stepsSound (by decide) (by decide) (by decide)

theorem sharpness_and_measures_route_is_semantically_realized
    (context : SemanticContext T)
    (saturating : context.framework.SaturatingFamilyCalculation)
    (assessment : context.framework.AlternativeMeasureAssessment)
    (formation :
      context.framework.EntanglementOfFormationCounterexample) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .sharpnessAndMeasures := by
  have stepsSound :
      argument.StepsSound context.interpretAtom sharpnessRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateSaturatingFamily, .establishSharpness,
       .stateAlternativeMeasureAssessment, .assessAlternativeMeasures,
       .calculateFormationCounterexample]
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .calculateSaturatingFamily
        .saturatingCalculation .saturatingFamilyCalculation
          (by decide) (by rfl) saturating
    · exact certifyPremiseAwareStep context .establishSharpness
        [.saturatingCalculation] .sharpness .pureBoundSharp
          (by decide) (by rfl) fun premises =>
            context.framework.saturating_family_establishes_sharpness
              (atomOfPremise context premises .saturatingCalculation
                .saturatingFamilyCalculation (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context
        .stateAlternativeMeasureAssessment .alternativeMeasureAssessment
        .alternativeMeasureAssessment
          (by decide) (by rfl) assessment
    · exact certifyPremiseAwareStep context .assessAlternativeMeasures
        [.sharpness, .alternativeMeasureAssessment]
        .alternativeMeasure .alternativeMeasureResult
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.sharpness_and_alternative_measure_assessment_establish_result
                (atomOfPremise context premises .sharpness
                  .pureBoundSharp (by simp) (by rfl))
                (atomOfPremise context premises .alternativeMeasureAssessment
                  .alternativeMeasureAssessment (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context
        .calculateFormationCounterexample .formationCounterexample
        .entanglementOfFormationCounterexample
          (by decide) (by rfl) formation
  exact certifyIndependentRoute
    context .sharpnessAndMeasures sharpnessRoute (by rfl) (by rfl)
      stepsSound (by decide) (by decide) (by decide)

theorem residual_three_way_route_is_semantically_realized
    (context : SemanticContext T)
    (definition : context.framework.ResidualTangleDefinition)
    (calculation : context.framework.ResidualPolynomialCalculation)
    (interpretation : context.framework.ThreeWayTangleInterpretation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .residualThreeWayTangle := by
  have stepsSound :
      argument.StepsSound context.interpretAtom residualRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.defineResidualTangle, .calculateResidualPolynomial,
       .deriveThreeWayDecomposition, .stateThreeWayInterpretation,
       .interpretThreeWayTangle]
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .defineResidualTangle
        .residualDefinition .residualTangleDefinition
          (by decide) (by rfl) definition
    · exact certifyPremiseFreeAtomStep context .calculateResidualPolynomial
        .residualCalculation .residualPolynomialCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveThreeWayDecomposition
        [.residualDefinition, .residualCalculation]
        .threeWayDecomposition .threeWayTangleDecomposition
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.residual_calculation_gives_permutation_invariant_decomposition
                (atomOfPremise context premises .residualDefinition
                  .residualTangleDefinition (by simp) (by rfl))
                (atomOfPremise context premises .residualCalculation
                  .residualPolynomialCalculation (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .stateThreeWayInterpretation
        .threeWayInterpretationContract .threeWayTangleInterpretationContract
          (by decide) (by rfl) interpretation
    · exact certifyPremiseAwareStep context .interpretThreeWayTangle
        [.threeWayDecomposition, .threeWayInterpretationContract]
        .threeWayInterpretation .threeWayTangleInterpretation
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.invariant_residual_is_interpreted_as_three_way_tangle
                (atomOfPremise context premises .threeWayDecomposition
                  .threeWayTangleDecomposition (by simp) (by rfl))
                (atomOfPremise context premises
                  .threeWayInterpretationContract
                  .threeWayTangleInterpretationContract
                    (by simp) (by rfl))
  exact certifyIndependentRoute
    context .residualThreeWayTangle residualRoute (by rfl) (by rfl)
      stepsSound (by decide) (by decide) (by decide)

theorem residual_calculation_atom_retains_printed_coefficient_polynomial
    (context : SemanticContext T)
    (calculation :
      context.interpretAtom .residualPolynomialCalculation) :
    context.framework.residualTangleFormulaReadout.DiagonalCoefficientFormulaAt ∧
      context.framework.residualTangleFormulaReadout.PlanarCoefficientFormulaAt ∧
        context.framework.residualTangleFormulaReadout.TetrahedralCoefficientFormulaAt ∧
          context.framework.residualTangleFormulaReadout.PrintedResidualFormulaAt ∧
            context.framework.residualPolynomialValue
                  context.framework.selectedPureState =
                4 *
                  context.framework.residualTangleFormulaReadout.coefficientVector.residualPolynomialMagnitude ∧
              0 ≤ context.framework.residualPolynomialValue
                  context.framework.selectedPureState ∧
                context.framework.residualTanglePermutationInvariant
                  context.framework.selectedPureState := by
  change context.framework.ResidualPolynomialCalculation at calculation
  obtain ⟨diagonal, planar, tetrahedral, printed, value, nonnegative⟩ :=
    context.framework.residual_coefficient_formula_retains_all_printed_source_equations
      calculation.1
  exact
    ⟨diagonal, planar, tetrahedral, printed, value, nonnegative,
      context.framework.residual_calculation_establishes_permutation_invariance
        calculation⟩

theorem examples_and_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (ghz : context.framework.GHZExampleCalculation)
    (wFamily : context.framework.WFamilyExampleCalculation)
    (conjecture :
      context.framework.arbitraryNQubitMonogamyConjecture
        context.framework.selectedRegime) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .examplesAndScope := by
  have stepsSound :
      argument.StepsSound context.interpretAtom examplesRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.calculateGHZExample, .calculateWFamilyExample,
       .stateNQubitConjecture]
    intro stepId stepIn
    simp at stepIn
    rcases stepIn with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .calculateGHZExample
        .ghz .ghzExample (by decide) (by rfl) ghz
    · exact certifyPremiseFreeAtomStep context .calculateWFamilyExample
        .wFamily .wFamilyExample (by decide) (by rfl) wFamily
    · exact certifyPremiseFreeAtomStep context .stateNQubitConjecture
        .nQubitConjecture .arbitraryNQubitConjecture
          (by decide) (by rfl) conjecture
  exact certifyIndependentRoute
    context .examplesAndScope examplesRoute (by rfl) (by rfl)
      stepsSound (by decide) (by decide) (by decide)

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (pure :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .pureMonogamy)
    (mixed :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .mixedExtension)
    (sharpness :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .sharpnessAndMeasures)
    (residual :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .residualThreeWayTangle)
    (examples :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .examplesAndScope) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  intro routeId
  cases routeId <;> assumption

end SemanticContext

end PhysicsLogic.Papers.CoffmanKunduWootters2000
