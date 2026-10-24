import PhysicsLogic.Papers.HalperinNelson1978
import PhysicsLogic.Papers.HalperinNelson1978.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Halperin-Nelson 1978

Every source-map atom is interpreted by paper-local proposition-valued
semantics. Dependent routes inherit certified predecessor outputs through the
shared route semantics.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.HalperinNelson1978

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : MeltingTypes) where
  framework : MeltingFramework T

namespace SemanticContext

variable {T : MeltingTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .smoothSolidSetup =>
      context.framework.SmoothSolidSetup
  | .smoothSolidCalculation =>
      context.framework.SmoothSolidCalculation
  | .smoothSolidResult =>
      context.framework.SmoothSolidResult
  | .dislocationRGCalculation =>
      context.framework.DislocationRGCalculation
  | .dislocationFormula =>
      context.framework.EquationsThreeThroughFiveRecursionFormulaAt
  | .dislocationUnbindingBridge =>
      context.framework.DislocationUnbindingBridge
  | .dislocationUnbindingResult =>
      context.framework.DislocationUnbindingResult
  | .criticalBehaviorCalculation =>
      context.framework.CriticalBehaviorCalculation
  | .criticalFormula =>
      context.framework.CriticalCouplingAndEquationSevenFormulaAt
  | .criticalBehaviorResult =>
      context.framework.criticalCouplingEquals context.framework.elasticCoupling
          context.framework.sixteenPiCriticalValue /\
        context.framework.correlationLengthHasEssentialDivergence
          context.framework.aboveMelting /\
        context.framework.specificHeatHasOnlyEssentialSingularity
          context.framework.aboveMelting /\
        context.framework.renormalizedElasticConstantsApproachFiniteLimit
          context.framework.lowTemperature /\
        context.framework.universalElasticRelationAtTransition
          context.framework.firstMeltingTransition /\
        context.framework.SelectedPrintedEssentialMeltingLengthAt
  | .orientationalCalculation =>
      context.framework.OrientationalCalculation
  | .orientationalExpectation =>
      context.framework.OrientationalTransitionExpectation
  | .orientationalTransitionResult =>
      context.framework.orientationalStiffnessInfiniteJustAboveMelting
          context.framework.orientationalStiffness /\
        context.framework.orientationalStiffnessDecreasesWithTemperature
          context.framework.orientationalStiffness /\
        context.framework.sixfoldExponentDeterminedByOrientationalStiffness
          context.framework.sixfoldOrientationalCorrelation
          context.framework.orientationalStiffness
          context.framework.intermediateTemperature /\
        context.framework.defectPairsUnbind context.framework.disclination
          context.framework.aboveOrientationalTransition /\
        context.framework.exponentialDecay
          context.framework.translationalCorrelation
          context.framework.isotropicFluid
          context.framework.aboveOrientationalTransition /\
        context.framework.exponentialDecay
          context.framework.sixfoldOrientationalCorrelation
          context.framework.isotropicFluid
          context.framework.aboveOrientationalTransition /\
        context.framework.phaseOccursIn context.framework.isotropicFluid
          context.framework.aboveOrientationalTransition
          context.framework.smoothSubstrate /\
        context.framework.phaseIsomorphicToTwoDimensionalSuperfluid
          context.framework.orientationalLiquidCrystal /\
        context.framework.defectPlaysVortexRole context.framework.disclination
          context.framework.orientationalLiquidCrystal /\
        context.framework.freeDislocationsScreenDisclinationBinding
          context.framework.intermediateTemperature /\
        context.framework.dislocationIsTightlyBoundDisclinationPair
          context.framework.dislocation context.framework.disclination /\
        context.framework.OrientationalTransitionExpectation /\
        context.framework.SelectedPrintedHexaticSixfoldCorrelationsAt
  | .periodicSubstrateSetup =>
      context.framework.substrateSelected context.framework.periodicSubstrate
  | .periodicSubstrateCalculation =>
      context.framework.PeriodicSubstrateCalculation
  | .periodicSubstrateResult =>
      context.framework.phaseOccursIn context.framework.epitaxialSolid
          context.framework.lowTemperature context.framework.periodicSubstrate /\
        context.framework.phaseOccursIn context.framework.floatingSolid
          context.framework.intermediateTemperature
          context.framework.periodicSubstrate /\
        context.framework.floatingSolidHasPowerLawBraggSingularities
          context.framework.floatingSolid /\
        context.framework.epitaxialSolidHasSubstrateBraggPeaks
          context.framework.epitaxialSolid /\
        context.framework.substratePerturbationRelevant
          context.framework.lowTemperature /\
        context.framework.directEpitaxialToFluidTransition
          context.framework.epitaxialSolid context.framework.isotropicFluid /\
        context.framework.stableAgainstSubstrateAndDislocationPerturbations
          context.framework.intermediateTemperature /\
        context.framework.floatingTransitionsAreDual
          context.framework.floatingSolid context.framework.epitaxialSolid /\
        Not (context.framework.transitionNatureEstablishedAwayFromDualPoint
          context.framework.epitaxialSolid context.framework.floatingSolid) /\
        context.framework.floatingToFluidQualitativelyMatchesDislocationUnbinding
          context.framework.floatingSolid context.framework.isotropicFluid /\
        context.framework.substrateBiasAltersOrientationalTransition
          context.framework.periodicSubstrate
          context.framework.orientationalLiquidCrystal /\
        context.framework.SelectedPrintedFloatingAndPinnedSubstrateTestsAt
  | .perturbativeScopeSetup =>
      context.framework.PerturbativeScopeSetup
  | .scopeAssessment =>
      context.framework.ScopeAssessment
  | .scopedConclusion =>
      context.framework.toValidityContext.validAt
          context.framework.perturbativeDescription
          context.framework.perturbativeFugacityRegime /\
        context.framework.perturbativeInDislocationFugacity
          context.framework.perturbativeDescription /\
        context.framework.theoryStableAndSelfConsistent
          context.framework.perturbativeDescription /\
        Not (context.framework.otherMeltingMechanismsRuledOut
          context.framework.perturbativeDescription) /\
        context.framework.firstOrderMeltingPossible
          context.framework.perturbativeDescription /\
        context.framework.prematureDisclinationUnbindingPossible
          context.framework.disclination context.framework.dislocation /\
        Not (context.framework.detailedDerivationContainedInLetter
          context.framework.perturbativeDescription)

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

private theorem atomOfPremise
    (context : SemanticContext T)
    (premiseIds : List ClaimId)
    (premises :
      argument.ClaimsHold context.interpretAtom premiseIds)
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
    (id : StepId) (premises : List ClaimId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some (premises, conclusion))
    (rule :
      argument.ClaimsHold context.interpretAtom premises ->
        argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premises conclusion
      (by decide) lookup rule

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

private theorem certifyDependentRoute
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

theorem smooth_solid_result_atom_retains_shared_neutral_dislocation_configuration
    (context : SemanticContext T)
    (setup : context.framework.SmoothSolidSetup)
    (calculation : context.framework.SmoothSolidCalculation) :
    context.framework.toNeutralDefectConfigurationContext
      |>.ScopedNeutralDefectConfigurationAt :=
  context.framework
    |>.smooth_solid_result_realizes_shared_neutral_dislocation_configuration
      setup (calculation setup)

theorem smooth_solid_result_atom_retains_shared_logarithmic_defect_thermodynamics
    (context : SemanticContext T)
    (setup : context.framework.SmoothSolidSetup)
    (calculation : context.framework.SmoothSolidCalculation) :
    context.framework.toLogarithmicDefectThermodynamicsContext
      |>.ScopedLogarithmicDefectThermodynamicsAt :=
  context.framework
    |>.smooth_solid_result_realizes_shared_logarithmic_defect_thermodynamics
      setup (calculation setup)

theorem smooth_solid_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.SmoothSolidSetup)
    (calculation : context.framework.SmoothSolidCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .smoothSolid := by
  have setupClaim :=
    atomClaim context .smoothSetup .smoothSolidSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .smoothCalculation .smoothSolidCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom smoothRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSmoothSetup, .supplySmoothCalculation, .deriveSmoothResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSmoothSetup
        .smoothSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplySmoothCalculation
        .smoothCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveSmoothResult
        [.smoothSetup, .smoothCalculation] .smoothResult
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.smoothSetup, .smoothCalculation] premises
          .smoothSetup .smoothSolidSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.smoothSetup, .smoothCalculation] premises
          .smoothCalculation .smoothSolidCalculation (by simp) (by rfl)
      exact atomClaim context .smoothResult .smoothSolidResult (by rfl)
        (context.framework
          |>.bound_dislocations_yield_the_smooth_solid_long_wavelength_structure
            setupFromPremises calculationFromPremises)
  exact
    certifyIndependentRoute context .smoothSolid smoothRoute
      (by rfl) (by rfl) stepsSound (by rfl) (by rfl) (by rfl)

theorem dislocation_unbinding_route_is_semantically_realized
    (context : SemanticContext T)
    (smoothCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .smoothSolid)
    (calculation : context.framework.DislocationRGCalculation)
    (bridge : context.framework.DislocationUnbindingBridge) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dislocationUnbinding := by
  have calculationClaim :=
    atomClaim context .dislocationCalculation .dislocationRGCalculation
      (by rfl) calculation
  have bridgeClaim :=
    atomClaim context .dislocationBridge .dislocationUnbindingBridge
      (by rfl) bridge
  have stepsSound :
      argument.StepsSound context.interpretAtom dislocationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyDislocationCalculation, .retainDislocationFormula,
        .stateDislocationBridge, .deriveDislocationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyDislocationCalculation
        .dislocationCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .retainDislocationFormula
        [.smoothResult, .dislocationCalculation]
          .dislocationFormula (by decide)
      intro premises
      have smoothResultFromPremises := atomOfPremise context
        [.smoothResult, .dislocationCalculation]
          premises .smoothResult .smoothSolidResult (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.smoothResult, .dislocationCalculation]
          premises .dislocationCalculation .dislocationRGCalculation
            (by simp) (by rfl)
      exact atomClaim context .dislocationFormula .dislocationFormula
        (by rfl)
        (context.framework
          |>.dislocation_rg_calculation_retains_equations_three_through_five
            smoothResultFromPremises calculationFromPremises)
    · exact certifyPremiseFreeStep context .stateDislocationBridge
        .dislocationBridge (by decide) bridgeClaim
    · apply certifyPremiseAwareStep context .deriveDislocationResult
        [.smoothResult, .dislocationCalculation, .dislocationBridge]
          .dislocationResult (by decide)
      intro premises
      have smoothResultFromPremises := atomOfPremise context
        [.smoothResult, .dislocationCalculation, .dislocationBridge]
          premises .smoothResult .smoothSolidResult (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.smoothResult, .dislocationCalculation, .dislocationBridge]
          premises .dislocationCalculation .dislocationRGCalculation
            (by simp) (by rfl)
      have bridgeFromPremises := atomOfPremise context
        [.smoothResult, .dislocationCalculation, .dislocationBridge]
          premises .dislocationBridge .dislocationUnbindingBridge
            (by simp) (by rfl)
      exact atomClaim context .dislocationResult
        .dislocationUnbindingResult (by rfl)
        (context.framework
          |>.dislocation_rg_instability_yields_orientational_liquid_crystal
            smoothResultFromPremises calculationFromPremises
              bridgeFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds dislocationRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.smoothSolid]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact smoothCertificate
  exact
    certifyDependentRoute context .dislocationUnbinding dislocationRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem critical_behavior_route_is_semantically_realized
    (context : SemanticContext T)
    (smoothCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .smoothSolid)
    (dislocationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dislocationUnbinding)
    (calculation : context.framework.CriticalBehaviorCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .criticalBehavior := by
  have calculationClaim :=
    atomClaim context .criticalCalculation .criticalBehaviorCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom criticalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyCriticalCalculation, .retainCriticalFormula,
        .deriveCriticalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyCriticalCalculation
        .criticalCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .retainCriticalFormula
        [.smoothResult, .dislocationCalculation, .criticalCalculation]
          .criticalFormula (by decide)
      intro premises
      have smoothResultFromPremises := atomOfPremise context
        [.smoothResult, .dislocationCalculation, .criticalCalculation]
          premises .smoothResult .smoothSolidResult (by simp) (by rfl)
      have rgFromPremises := atomOfPremise context
        [.smoothResult, .dislocationCalculation, .criticalCalculation]
          premises .dislocationCalculation .dislocationRGCalculation
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.smoothResult, .dislocationCalculation, .criticalCalculation]
          premises .criticalCalculation .criticalBehaviorCalculation
            (by simp) (by rfl)
      exact atomClaim context .criticalFormula .criticalFormula (by rfl)
        (context.framework
          |>.critical_calculation_retains_critical_coupling_and_equation_seven
            smoothResultFromPremises rgFromPremises
              calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveCriticalResult
        [.smoothResult, .dislocationCalculation, .criticalCalculation]
          .criticalResult (by decide)
      intro premises
      have smoothResultFromPremises := atomOfPremise context
        [.smoothResult, .dislocationCalculation, .criticalCalculation]
          premises .smoothResult .smoothSolidResult (by simp) (by rfl)
      have rgFromPremises := atomOfPremise context
        [.smoothResult, .dislocationCalculation, .criticalCalculation]
          premises .dislocationCalculation .dislocationRGCalculation
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.smoothResult, .dislocationCalculation, .criticalCalculation]
          premises .criticalCalculation .criticalBehaviorCalculation
            (by simp) (by rfl)
      exact atomClaim context .criticalResult .criticalBehaviorResult
        (by rfl)
        (context.framework
          |>.recursion_analysis_yields_critical_melting_behavior
            smoothResultFromPremises rgFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds criticalRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.dislocationUnbinding, .smoothSolid]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact dislocationCertificate
    · exact smoothCertificate
  exact
    certifyDependentRoute context .criticalBehavior criticalRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem orientational_phase_route_is_semantically_realized
    (context : SemanticContext T)
    (smoothCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .smoothSolid)
    (dislocationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dislocationUnbinding)
    (calculation : context.framework.OrientationalCalculation)
    (expectation : context.framework.OrientationalTransitionExpectation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .orientationalPhase := by
  have calculationClaim :=
    atomClaim context .orientationalCalculation .orientationalCalculation
      (by rfl) calculation
  have expectationClaim :=
    atomClaim context .orientationalExpectation .orientationalExpectation
      (by rfl) expectation
  have stepsSound :
      argument.StepsSound context.interpretAtom orientationalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyOrientationalCalculation, .stateOrientationalExpectation,
        .deriveOrientationalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyOrientationalCalculation
        .orientationalCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .stateOrientationalExpectation
        .orientationalExpectation (by decide) expectationClaim
    · apply certifyPremiseAwareStep context .deriveOrientationalResult
        [.dislocationResult, .orientationalCalculation,
          .orientationalExpectation] .orientationalResult (by decide)
      intro premises
      have dislocationResultFromPremises := atomOfPremise context
        [.dislocationResult, .orientationalCalculation,
          .orientationalExpectation] premises
          .dislocationResult .dislocationUnbindingResult
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.dislocationResult, .orientationalCalculation,
          .orientationalExpectation] premises
          .orientationalCalculation .orientationalCalculation
            (by simp) (by rfl)
      have expectationFromPremises := atomOfPremise context
        [.dislocationResult, .orientationalCalculation,
          .orientationalExpectation] premises
          .orientationalExpectation .orientationalExpectation
            (by simp) (by rfl)
      exact atomClaim context .orientationalResult
        .orientationalTransitionResult (by rfl)
        (context.framework
          |>.disclination_unbinding_yields_isotropic_fluid_with_separate_expectations
            dislocationResultFromPremises calculationFromPremises
              expectationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds orientationalRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.dislocationUnbinding, .smoothSolid]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact dislocationCertificate
    · exact smoothCertificate
  exact
    certifyDependentRoute context .orientationalPhase orientationalRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem periodic_substrate_route_is_semantically_realized
    (context : SemanticContext T)
    (smoothCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .smoothSolid)
    (dislocationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dislocationUnbinding)
    (substrate :
      context.framework.substrateSelected context.framework.periodicSubstrate)
    (calculation : context.framework.PeriodicSubstrateCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .periodicSubstrate := by
  have setupClaim :=
    atomClaim context .substrateSetup .periodicSubstrateSetup
      (by rfl) substrate
  have calculationClaim :=
    atomClaim context .substrateCalculation .periodicSubstrateCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom substrateRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSubstrateSetup, .supplySubstrateCalculation,
        .deriveSubstrateResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSubstrateSetup
        .substrateSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplySubstrateCalculation
        .substrateCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveSubstrateResult
        [.substrateSetup, .dislocationResult, .substrateCalculation]
          .substrateResult (by decide)
      intro premises
      have substrateFromPremises := atomOfPremise context
        [.substrateSetup, .dislocationResult, .substrateCalculation]
          premises .substrateSetup .periodicSubstrateSetup
            (by simp) (by rfl)
      have dislocationResultFromPremises := atomOfPremise context
        [.substrateSetup, .dislocationResult, .substrateCalculation]
          premises .dislocationResult .dislocationUnbindingResult
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.substrateSetup, .dislocationResult, .substrateCalculation]
          premises .substrateCalculation .periodicSubstrateCalculation
            (by simp) (by rfl)
      exact atomClaim context .substrateResult .periodicSubstrateResult
        (by rfl)
        (context.framework
          |>.periodic_substrate_yields_floating_and_epitaxial_phase_alternatives
            substrateFromPremises dislocationResultFromPremises
              calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds substrateRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.smoothSolid, .dislocationUnbinding]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact smoothCertificate
    · exact dislocationCertificate
  exact
    certifyDependentRoute context .periodicSubstrate substrateRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem scope_and_alternatives_route_is_semantically_realized
    (context : SemanticContext T)
    (scope : context.framework.PerturbativeScopeSetup)
    (assessment : context.framework.ScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopeAndAlternatives := by
  have scopeClaim :=
    atomClaim context .scopeSetup .perturbativeScopeSetup
      (by rfl) scope
  have assessmentClaim :=
    atomClaim context .scopeAssessment .scopeAssessment
      (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScopeSetup, .stateScopeAssessment, .retainScopedConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateScopeSetup
        .scopeSetup (by decide) scopeClaim
    · exact certifyPremiseFreeStep context .stateScopeAssessment
        .scopeAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .retainScopedConclusion
        [.scopeSetup, .scopeAssessment] .scopeResult (by decide)
      intro premises
      have scopeFromPremises := atomOfPremise context
        [.scopeSetup, .scopeAssessment] premises
          .scopeSetup .perturbativeScopeSetup (by simp) (by rfl)
      have assessmentFromPremises := atomOfPremise context
        [.scopeSetup, .scopeAssessment] premises
          .scopeAssessment .scopeAssessment (by simp) (by rfl)
      exact atomClaim context .scopeResult .scopedConclusion (by rfl)
        (context.framework
          |>.paper_scope_retains_perturbative_validity_and_open_alternatives
            scopeFromPremises assessmentFromPremises)
  exact
    certifyIndependentRoute context .scopeAndAlternatives scopeRoute
      (by rfl) (by rfl) stepsSound (by rfl) (by rfl) (by rfl)

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (smoothCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .smoothSolid)
    (dislocationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dislocationUnbinding)
    (criticalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .criticalBehavior)
    (orientationalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .orientationalPhase)
    (substrateCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .periodicSubstrate)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .scopeAndAlternatives) :
    forall routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  intro routeId
  cases routeId with
  | smoothSolid => exact smoothCertificate
  | dislocationUnbinding => exact dislocationCertificate
  | criticalBehavior => exact criticalCertificate
  | orientationalPhase => exact orientationalCertificate
  | periodicSubstrate => exact substrateCertificate
  | scopeAndAlternatives => exact scopeCertificate

end SemanticContext

end PhysicsLogic.Papers.HalperinNelson1978
