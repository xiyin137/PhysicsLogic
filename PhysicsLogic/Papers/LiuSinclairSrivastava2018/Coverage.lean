import PhysicsLogic.Papers.LiuSinclairSrivastava2018
import PhysicsLogic.Papers.LiuSinclairSrivastava2018.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Liu, Sinclair, and Srivastava 2018

Every source-map atom receives proposition-valued paper-local semantics.
Route certificates establish dependency availability only; every dependent
result reopens the exact declared premise map and reconstructs its semantics
from those premises.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.LiuSinclairSrivastava2018

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : FisherZeroTypes) where
  framework : FisherZeroFramework T
  witnessGraph : T.Graph
  witnessVertex : T.Vertex
  witnessInteraction : T.Interaction

namespace SemanticContext

variable {T : FisherZeroTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .finiteIsingModelSetup =>
      context.framework.IsingGraphSetupAt context.witnessGraph
  | .treeUniquenessInput =>
      context.framework.treeHasUniqueGibbsMeasureAt
        context.framework.infiniteRegularTreeDescription
        context.framework.selectedDegree
        context.framework.selectedRealInteraction
  | .uniquenessRegimeSelectionCalculation =>
      context.framework.UniquenessRegimeSelectionCalculation
  | .uniquenessRegimeSetup =>
      context.framework.UniquenessIntervalSetup
  | .correlationDecayCalculation =>
      context.framework.CorrelationDecayCalculation
  | .correlationDecayResult =>
      context.framework.CorrelationDecayResult
  | .complexContractionExtension =>
      context.framework.ComplexContractionExtensionCalculation
  | .invariantDomainConstruction =>
      context.framework.InvariantDomainConstructionCalculation
  | .invariantDomainResult =>
      context.framework.ComplexInvariantDomainResult
  | .sawTreeCalculation =>
      context.framework.SAWTreeRecurrenceCalculation
  | .sawTreeResult =>
      context.framework.SAWTreeRecurrenceResult
  | .pinnedBaseCalculation =>
      context.framework.PinnedBaseCaseCalculation
  | .recurrenceDomainControl =>
      context.framework.RecurrenceDomainControlsPinnedRatio
  | .pinnedCancellationCalculation =>
      context.framework.PinnedCancellationCalculation
  | .pinnedInductionStep =>
      context.framework.PinnedInductionStepCalculation
  | .fisherZeroFreeNeighborhood =>
      context.framework.FisherZeroFreeNeighborhood
  | .ferromagneticSetup =>
      context.framework.ferromagneticInteraction
        context.framework.selectedRealInteraction
  | .externalAlgorithmicBridge =>
      context.framework.BarvinokPatelRegtsApproximationBridge
  | .polynomialTimeApproximation =>
      context.framework.deterministicPolynomialTimeApproximationAt
        context.framework.selectedAlgorithm
        context.framework.zeroFieldIsingDescription
        context.framework.selectedRealInteraction
  | .scopeAssessment =>
      context.framework.ScopeAssessment
  | .scopeConclusion =>
      context.framework.concernsFisherInteractionZeros
          context.framework.zeroFieldIsingDescription ∧
        ¬context.framework.concernsLeeYangFieldZeros
          context.framework.zeroFieldIsingDescription ∧
        ¬context.framework.establishesThermodynamicAnalyticity
          context.framework.zeroFieldIsingDescription ∧
        ¬context.framework.establishesPhaseTransition
          context.framework.zeroFieldIsingDescription ∧
        ¬context.framework.establishesZeroFreeImpliesCorrelationDecay
          context.framework.zeroFieldIsingDescription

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
    (context : SemanticContext T)
    (id : ClaimId) (atom : Atom)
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
      argument.ClaimsHold context.interpretAtom premiseIds →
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

private theorem certifyRoute
    (context : SemanticContext T)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds route))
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
    routedArgument.RouteSemanticallyCertified context.interpretAtom id :=
  RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom id route lookup
      (by decide) dependencies stepsSound derivable noReductio outputs

theorem model_and_uniqueness_route_is_semantically_realized
    (context : SemanticContext T)
    (modelSetup :
      context.framework.IsingGraphSetupAt context.witnessGraph)
    (treeUniqueness :
      context.framework.treeHasUniqueGibbsMeasureAt
        context.framework.infiniteRegularTreeDescription
        context.framework.selectedDegree
        context.framework.selectedRealInteraction)
    (selection :
      context.framework.UniquenessRegimeSelectionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .modelAndUniqueness := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        modelAndUniquenessRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateModelSetup, .importTreeUniqueness,
        .supplyUniquenessSelection, .deriveUniquenessSetup]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateModelSetup
        .modelSetup .finiteIsingModelSetup
          (by decide) (by rfl) modelSetup
    · exact certifyPremiseFreeAtomStep context .importTreeUniqueness
        .uniquenessInput .treeUniquenessInput
          (by decide) (by rfl) treeUniqueness
    · exact certifyPremiseFreeAtomStep context .supplyUniquenessSelection
        .uniquenessSelection .uniquenessRegimeSelectionCalculation
          (by decide) (by rfl) selection
    · exact certifyPremiseAwareStep context .deriveUniquenessSetup
        [.uniquenessInput, .uniquenessSelection]
        .uniquenessSetup .uniquenessRegimeSetup
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.tree_uniqueness_and_regime_selection_establish_setup
                (atomOfPremise context premises .uniquenessInput
                  .treeUniquenessInput (by simp) (by rfl))
                (atomOfPremise context premises .uniquenessSelection
                  .uniquenessRegimeSelectionCalculation
                    (by simp) (by rfl))
  exact
    certifyIndependentRoute context .modelAndUniqueness
      modelAndUniquenessRoute (by rfl) (by rfl)
        stepsSound (by rfl) (by rfl) (by rfl)

theorem real_correlation_decay_route_is_semantically_realized
    (context : SemanticContext T)
    (modelCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .modelAndUniqueness)
    (calculation : context.framework.CorrelationDecayCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .realCorrelationDecay := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        realCorrelationDecayRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyDecayCalculation, .deriveDecayResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context .supplyDecayCalculation
        .decayCalculation .correlationDecayCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveDecayResult
        [.uniquenessSetup, .decayCalculation]
        .decayResult .correlationDecayResult
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.uniqueness_interval_calculation_establishes_real_correlation_decay
                (atomOfPremise context premises .uniquenessSetup
                  .uniquenessRegimeSetup (by simp) (by rfl))
                (atomOfPremise context premises .decayCalculation
                  .correlationDecayCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds realCorrelationDecayRoute) := by
    intro routeId routeMem
    change routeId ∈ [.modelAndUniqueness] at routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact modelCertificate
  exact
    certifyRoute context .realCorrelationDecay
      realCorrelationDecayRoute (by rfl)
        dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem complex_invariant_domain_route_is_semantically_realized
    (context : SemanticContext T)
    (modelCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .modelAndUniqueness)
    (decayCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .realCorrelationDecay)
    (extension :
      context.framework.ComplexContractionExtensionCalculation)
    (construction :
      context.framework.InvariantDomainConstructionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .complexInvariantDomain := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        complexInvariantDomainRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyComplexExtension, .supplyDomainConstruction,
        .deriveDomainResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .supplyComplexExtension
        .extensionCalculation .complexContractionExtension
          (by decide) (by rfl) extension
    · exact certifyPremiseFreeAtomStep context .supplyDomainConstruction
        .domainCalculation .invariantDomainConstruction
          (by decide) (by rfl) construction
    · exact certifyPremiseAwareStep context .deriveDomainResult
        [.decayResult, .extensionCalculation, .domainCalculation]
        .domainResult .invariantDomainResult
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.real_contraction_and_complex_approximation_build_invariant_domain
                (atomOfPremise context premises .decayResult
                  .correlationDecayResult (by simp) (by rfl))
                (atomOfPremise context premises .extensionCalculation
                  .complexContractionExtension (by simp) (by rfl))
                (atomOfPremise context premises .domainCalculation
                  .invariantDomainConstruction (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds complexInvariantDomainRoute) := by
    intro routeId routeMem
    change routeId ∈
      [.realCorrelationDecay, .modelAndUniqueness] at routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact decayCertificate
    · exact modelCertificate
  exact
    certifyRoute context .complexInvariantDomain
      complexInvariantDomainRoute (by rfl)
        dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem saw_tree_recurrence_route_is_semantically_realized
    (context : SemanticContext T)
    (calculation : context.framework.SAWTreeRecurrenceCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .sawTreeRecurrence := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        sawTreeRecurrenceRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.importSawCalculation, .deriveSawResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context .importSawCalculation
        .sawCalculation .sawTreeCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveSawResult
        [.sawCalculation] .sawResult .sawTreeResult
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.weitz_calculation_supplies_the_pinned_ratio_recurrence
                (atomOfPremise context premises .sawCalculation
                  .sawTreeCalculation (by simp) (by rfl))
  exact
    certifyIndependentRoute context .sawTreeRecurrence
      sawTreeRecurrenceRoute (by rfl) (by rfl)
        stepsSound (by rfl) (by rfl) (by rfl)

theorem pinned_zero_free_induction_route_is_semantically_realized
    (context : SemanticContext T)
    (modelCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .modelAndUniqueness)
    (decayCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .realCorrelationDecay)
    (domainCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .complexInvariantDomain)
    (sawCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .sawTreeRecurrence)
    (base : context.framework.PinnedBaseCaseCalculation)
    (controls : context.framework.RecurrenceDomainControlsPinnedRatio)
    (cancellation : context.framework.PinnedCancellationCalculation)
    (step : context.framework.PinnedInductionStepCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .pinnedZeroFreeInduction := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        pinnedZeroFreeInductionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyPinnedBase, .supplyRecurrenceControl,
        .supplyCancellationCalculation, .supplyInductionStep,
        .deriveZeroFreeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .supplyPinnedBase
        .baseCalculation .pinnedBaseCalculation
          (by decide) (by rfl) base
    · exact certifyPremiseFreeAtomStep context .supplyRecurrenceControl
        .recurrenceControl .recurrenceDomainControl
          (by decide) (by rfl) controls
    · exact certifyPremiseFreeAtomStep context .supplyCancellationCalculation
        .cancellationCalculation .pinnedCancellationCalculation
          (by decide) (by rfl) cancellation
    · exact certifyPremiseFreeAtomStep context .supplyInductionStep
        .inductionStep .pinnedInductionStep
          (by decide) (by rfl) step
    · exact certifyPremiseAwareStep context .deriveZeroFreeResult
        [.sawResult, .domainResult, .recurrenceControl,
          .cancellationCalculation, .baseCalculation, .inductionStep]
        .zeroFreeResult .fisherZeroFreeNeighborhood
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.pinned_induction_establishes_uniform_fisher_zero_free_neighborhood
                (atomOfPremise context premises .sawResult
                  .sawTreeResult (by simp) (by rfl))
                (atomOfPremise context premises .domainResult
                  .invariantDomainResult (by simp) (by rfl))
                (atomOfPremise context premises .recurrenceControl
                  .recurrenceDomainControl (by simp) (by rfl))
                (atomOfPremise context premises .cancellationCalculation
                  .pinnedCancellationCalculation (by simp) (by rfl))
                (atomOfPremise context premises .baseCalculation
                  .pinnedBaseCalculation (by simp) (by rfl))
                (atomOfPremise context premises .inductionStep
                  .pinnedInductionStep (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          pinnedZeroFreeInductionRoute) := by
    intro routeId routeMem
    change routeId ∈
      [.complexInvariantDomain, .sawTreeRecurrence,
        .realCorrelationDecay, .modelAndUniqueness] at routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact domainCertificate
    · exact sawCertificate
    · exact decayCertificate
    · exact modelCertificate
  exact
    certifyRoute context .pinnedZeroFreeInduction
      pinnedZeroFreeInductionRoute (by rfl)
        dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem algorithmic_consequence_route_is_semantically_realized
    (context : SemanticContext T)
    (modelCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .modelAndUniqueness)
    (decayCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .realCorrelationDecay)
    (domainCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .complexInvariantDomain)
    (sawCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .sawTreeRecurrence)
    (zeroFreeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .pinnedZeroFreeInduction)
    (ferromagnetic :
      context.framework.ferromagneticInteraction
        context.framework.selectedRealInteraction)
    (bridge : context.framework.BarvinokPatelRegtsApproximationBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .algorithmicConsequence := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        algorithmicConsequenceRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFerromagneticSetup, .importAlgorithmicBridge,
        .deriveAlgorithmResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateFerromagneticSetup
        .ferromagneticSetup .ferromagneticSetup
          (by decide) (by rfl) ferromagnetic
    · exact certifyPremiseFreeAtomStep context .importAlgorithmicBridge
        .algorithmBridge .externalAlgorithmicBridge
          (by decide) (by rfl) bridge
    · exact certifyPremiseAwareStep context .deriveAlgorithmResult
        [.zeroFreeResult, .ferromagneticSetup, .algorithmBridge]
        .algorithmResult .polynomialTimeApproximation
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.zero_free_neighborhood_and_external_algorithmic_bridge_give_approximation
                (atomOfPremise context premises .zeroFreeResult
                  .fisherZeroFreeNeighborhood (by simp) (by rfl))
                (atomOfPremise context premises .ferromagneticSetup
                  .ferromagneticSetup (by simp) (by rfl))
                (atomOfPremise context premises .algorithmBridge
                  .externalAlgorithmicBridge (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          algorithmicConsequenceRoute) := by
    intro routeId routeMem
    change routeId ∈
      [.pinnedZeroFreeInduction, .complexInvariantDomain,
        .sawTreeRecurrence, .realCorrelationDecay,
        .modelAndUniqueness] at routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact zeroFreeCertificate
    · exact domainCertificate
    · exact sawCertificate
    · exact decayCertificate
    · exact modelCertificate
  exact
    certifyRoute context .algorithmicConsequence
      algorithmicConsequenceRoute (by rfl)
        dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem scope_route_is_semantically_realized
    (context : SemanticContext T)
    (assessment : context.framework.ScopeAssessment) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom .scope := by
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScopeAssessment, .deriveScopeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateScopeAssessment
        .scopeAssessment .scopeAssessment
          (by decide) (by rfl) assessment
    · exact certifyPremiseAwareStep context .deriveScopeResult
        [.scopeAssessment] .scopeResult .scopeConclusion
          (by decide) (by rfl) fun premises =>
            context.framework
              |>.paper_scope_keeps_zero_freeness_distinct_from_phase_and_converse
                (atomOfPremise context premises .scopeAssessment
                  .scopeAssessment (by simp) (by rfl))
  exact
    certifyIndependentRoute context .scope scopeRoute
      (by rfl) (by rfl) stepsSound (by rfl) (by rfl) (by rfl)

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (modelSetup :
      context.framework.IsingGraphSetupAt context.witnessGraph)
    (treeUniqueness :
      context.framework.treeHasUniqueGibbsMeasureAt
        context.framework.infiniteRegularTreeDescription
        context.framework.selectedDegree
        context.framework.selectedRealInteraction)
    (selection :
      context.framework.UniquenessRegimeSelectionCalculation)
    (decayCalculation :
      context.framework.CorrelationDecayCalculation)
    (extension :
      context.framework.ComplexContractionExtensionCalculation)
    (construction :
      context.framework.InvariantDomainConstructionCalculation)
    (sawCalculation :
      context.framework.SAWTreeRecurrenceCalculation)
    (base : context.framework.PinnedBaseCaseCalculation)
    (controls : context.framework.RecurrenceDomainControlsPinnedRatio)
    (cancellation : context.framework.PinnedCancellationCalculation)
    (step : context.framework.PinnedInductionStepCalculation)
    (ferromagnetic :
      context.framework.ferromagneticInteraction
        context.framework.selectedRealInteraction)
    (bridge : context.framework.BarvinokPatelRegtsApproximationBridge)
    (assessment : context.framework.ScopeAssessment) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have model :=
    model_and_uniqueness_route_is_semantically_realized
      context modelSetup treeUniqueness selection
  have decay :=
    real_correlation_decay_route_is_semantically_realized
      context model decayCalculation
  have domain :=
    complex_invariant_domain_route_is_semantically_realized
      context model decay extension construction
  have saw :=
    saw_tree_recurrence_route_is_semantically_realized
      context sawCalculation
  have zeroFree :=
    pinned_zero_free_induction_route_is_semantically_realized
      context model decay domain saw base controls cancellation step
  have algorithm :=
    algorithmic_consequence_route_is_semantically_realized
      context model decay domain saw zeroFree ferromagnetic bridge
  have scope :=
    scope_route_is_semantically_realized context assessment
  intro routeId
  cases routeId
  · exact model
  · exact decay
  · exact domain
  · exact saw
  · exact zeroFree
  · exact algorithm
  · exact scope

end SemanticContext

end PhysicsLogic.Papers.LiuSinclairSrivastava2018
