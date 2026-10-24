import PhysicsLogic.Papers.AlbrechtSteinhardt1982
import PhysicsLogic.Papers.AlbrechtSteinhardt1982.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Albrecht-Steinhardt 1982

Every source-map atom has paper-local semantics. Each selected result step
recovers its inputs from a checked premise map before applying the paper-local
theorem that justifies it.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.AlbrechtSteinhardt1982

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : CosmologyTypes) where
  framework : NewInflationFramework T
  initial : T.InitialCondition
  region : T.Region
  field : T.FieldValue

namespace SemanticContext

variable {T : CosmologyTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .hotBigBangPuzzleSetup =>
      context.framework.HotBigBangPuzzleSetup
  | .hotBigBangPuzzleCalculation =>
      context.framework.HotBigBangPuzzleCalculation
  | .threeCosmologicalPuzzles =>
      context.framework.specialInitialHomogeneityRequired
          context.framework.selectedModel ∧
        context.framework.specialInitialFlatnessRequired
          context.framework.selectedModel ∧
        context.framework.typicalGUTTransitionProducesExcessMonopoles
          context.framework.selectedModel
  | .thermalPotentialSetup =>
      context.framework.ThermalPotentialSetup
  | .thermalPhaseCalculation =>
      context.framework.ThermalPhaseStructureCalculation
  | .firstOrderPhaseStructure =>
      context.framework.firstOrderTransition
          context.framework.symmetricPhase context.framework.brokenPhase ∧
        context.framework.symmetricPhaseGlobalMinimumAbove
          context.framework.thermalPotential context.framework.symmetricPhase
            context.framework.criticalTemperature ∧
        context.framework.phasesDegenerateAt
          context.framework.thermalPotential context.framework.symmetricPhase
            context.framework.brokenPhase
              context.framework.criticalTemperature ∧
        context.framework.symmetricPhaseMetastableBelow
          context.framework.thermalPotential context.framework.symmetricPhase
            context.framework.criticalTemperature ∧
        context.framework.brokenPhaseStableBelow
          context.framework.thermalPotential context.framework.brokenPhase
            context.framework.criticalTemperature ∧
        context.framework.potentialBarrierSeparates
          context.framework.thermalPotential context.framework.symmetricPhase
            context.framework.brokenPhase
              context.framework.criticalTemperature
  | .standardNucleationSetup =>
      context.framework.StandardNucleationSetup
  | .standardNucleationCalculation =>
      context.framework.StandardNucleationCalculation
  | .standardNucleationResult =>
      context.framework.StandardNucleationResult
  | .oldInflationExpansionSetup =>
      context.framework.OldInflationExpansionSetup context.initial
  | .oldInflationFailureCalculation =>
      context.framework.OldInflationFailureCalculation context.initial
  | .oldInflationFailure =>
      ¬context.framework.bubblesCoalesceToCompleteTransition
          context.initial ∧
        context.framework.observedUniverseMustLieInSingleRareBubble
          context.initial ∧
        ¬context.framework.highEntropyGenerationUnderstood context.initial ∧
        context.framework.sideEffect
          context.framework.standardBubbleMechanism
          context.framework.selectedModel context.initial
            context.framework.incompleteTransitionConsequence
  | .fluctuationBreakdownSetup =>
      context.framework.breakdownOccursBeforeTransitionCompletion
          context.framework.steepestDescentBreakdownTemperature ∧
        ¬context.framework.bubblesCoalesceToCompleteTransition
          context.initial
  | .fluctuationRegimeCalculation =>
      context.framework.FluctuationRegimeCalculation
        context.region context.field
  | .generalFluctuationRegion =>
      context.framework.manyFluctuationPathsRelevantAt
          context.framework.steepestDescentBreakdownTemperature ∧
        context.framework.potentialBarrierNegligibleAt
          context.framework.steepestDescentBreakdownTemperature ∧
        context.framework.unstableEquilibriumNearSymmetricPhaseAt
          context.framework.steepestDescentBreakdownTemperature ∧
        context.framework.thermalFluctuationCreatesRegionAt
          context.region
            context.framework.steepestDescentBreakdownTemperature ∧
        context.framework.fieldApproximatelyConstantIn
          context.field context.region ∧
        context.framework.fieldMagnitudeOfTemperatureOrder
          context.field
            context.framework.steepestDescentBreakdownTemperature ∧
        context.framework.regionSizeOfInverseTemperatureOrder
          context.region
            context.framework.steepestDescentBreakdownTemperature ∧
        context.framework.SourceSteepestDescentBreakdownFormulaAt ∧
        context.framework.SourceThermalFluctuationScalingFormulaAt
          context.region context.field
  | .slowFieldSetup =>
      context.framework.fieldApproximatelyConstantIn
          context.field context.region ∧
        context.framework.fieldMovesTowardBrokenMinimum
          context.field context.framework.brokenPhase ∧
        context.framework.effectivePotentialExtremelyFlatAlongMotion
          context.framework.thermalPotential context.field
            context.framework.brokenPhase
  | .slowFieldExpansionCalculation =>
      context.framework.SlowFieldExpansionCalculation
        context.initial context.region context.field
  | .prolongedFluctuationExpansion =>
      context.framework.fieldEvolutionSlowIn context.region ∧
        context.framework.energyDensityApproximatelyConstantIn
          context.region ∧
        context.framework.exponentialExpansionContinuesIn
          context.region context.initial ∧
        context.framework.manyEFoldingsBeforeFieldChanges
          context.region context.initial ∧
        context.framework.SourceHubbleDragSlowFieldFormulaAt
          context.region ∧
        context.framework.SourceInflationaryEFoldingFormulaAt
          context.region
  | .regionSizeCalculation =>
      context.framework.RegionSizeCalculation context.initial context.region
  | .observedRegionContainment =>
      context.framework.regionContainsObservedUniverse
        context.region context.initial ∧
      context.framework.SourceObservedRegionRadiusFormulaAt context.region
  | .tuningAndApproximation =>
      context.framework.classicalFieldEvolutionUsedIn context.region ∧
        context.framework.scaleFactorDragIncludedIn context.region ∧
        context.framework.approximationUsedForRegion
          context.framework.flatSpaceApproximation context.region ∧
        context.framework.finalRegionRadiusCalculated context.region ∧
        context.framework.parameterTunedForObservedContainment
          context.framework.selectedModel ∧
        context.framework.curvatureCouplingBoundRequired
          context.framework.selectedModel
  | .cosmologicalConsequenceSetup =>
      context.framework.specialInitialHomogeneityRequired
          context.framework.selectedModel ∧
        context.framework.specialInitialFlatnessRequired
          context.framework.selectedModel ∧
        context.framework.typicalGUTTransitionProducesExcessMonopoles
          context.framework.selectedModel ∧
        context.framework.admissibleInitial
          context.framework.selectedModel context.initial ∧
        context.framework.mechanismApplies
          context.framework.fluctuationExpansionMechanism
            context.framework.selectedModel context.initial ∧
        context.framework.HomogeneityInterpretationBridge
          context.region context.initial ∧
        context.framework.FlatnessInterpretationBridge
          context.region context.initial
  | .distinctCosmologicalTargets =>
      context.framework.homogeneityTarget ≠
        context.framework.flatnessTarget
  | .cosmologicalConsequenceCalculation =>
      context.framework.CosmologicalConsequencesCalculation
        context.initial context.region context.field
  | .homogeneityAndFlatnessResolution =>
      context.framework.mechanismProduces
          context.framework.fluctuationExpansionMechanism
          context.framework.selectedModel context.initial
            context.framework.homogeneityTarget ∧
        context.framework.mechanismProduces
          context.framework.fluctuationExpansionMechanism
          context.framework.selectedModel context.initial
            context.framework.flatnessTarget
  | .defectAndEntropyConsequences =>
      ¬context.framework.nonthermalMonopolesExpectedInObservedRegion
          context.framework.selectedMonopole context.region ∧
        context.framework.thermalMonopolesPossibleInObservedRegion
          context.framework.selectedMonopole context.region ∧
        context.framework.domainWallSeparationExceedsObservedRegion
          context.framework.selectedDomainWall context.region ∧
        context.framework.scalarPotentialEnergyConvertedToThermalEnergy
          context.region ∧
        context.framework.sizableEntropyDensityProducedIn context.region
  | .deferredPhysicsAssessment =>
      context.framework.DeferredPhysicsAssessment context.region
  | .curvatureThermalizationBaryogenesisOpen =>
      context.framework.approximationUsedForRegion
          context.framework.flatSpaceApproximation context.region ∧
        ¬context.framework.curvatureEffectsIncludedInCalculation
          context.region ∧
        ¬context.framework.thermalEquilibriumEvolutionAnalyzed
          context.region ∧
        ¬context.framework.baryonAsymmetryProductionAnalyzed
          context.region ∧
        context.framework.fullerAnalysisDeferred context.region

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
      argument.ClaimsHold context.interpretAtom premises →
        argument.ClaimHolds context.interpretAtom conclusion) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premises conclusion
      (by decide) lookup rule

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

theorem cosmological_puzzles_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.HotBigBangPuzzleSetup)
    (calculation : context.framework.HotBigBangPuzzleCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .cosmologicalPuzzles := by
  have setupClaim :=
    atomClaim context .puzzleSetup .hotBigBangPuzzleSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .puzzleCalculation .hotBigBangPuzzleCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom puzzleRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePuzzleSetup, .supplyPuzzleCalculation, .derivePuzzleResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .statePuzzleSetup
        .puzzleSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyPuzzleCalculation
        .puzzleCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .derivePuzzleResult
        [.puzzleSetup, .puzzleCalculation] .puzzleResult (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.puzzleSetup, .puzzleCalculation]
          premises .puzzleSetup .hotBigBangPuzzleSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.puzzleSetup, .puzzleCalculation]
          premises .puzzleCalculation .hotBigBangPuzzleCalculation
            (by simp) (by rfl)
      exact atomClaim context .puzzleResult .threeCosmologicalPuzzles
        (by rfl)
          (context.framework
            |>.hot_big_bang_setup_exposes_three_cosmological_puzzles
              setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds puzzleRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .cosmologicalPuzzles
      puzzleRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem thermal_phase_structure_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ThermalPotentialSetup)
    (calculation : context.framework.ThermalPhaseStructureCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thermalPhaseStructure := by
  have setupClaim :=
    atomClaim context .potentialSetup .thermalPotentialSetup
      (by rfl) setup
  have calculationClaim :=
    atomClaim context .phaseCalculation .thermalPhaseCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom thermalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePotentialSetup, .supplyPhaseCalculation,
        .derivePhaseStructure]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .statePotentialSetup
        .potentialSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyPhaseCalculation
        .phaseCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .derivePhaseStructure
        [.potentialSetup, .phaseCalculation] .phaseStructure (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context [.potentialSetup, .phaseCalculation]
          premises .potentialSetup .thermalPotentialSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context [.potentialSetup, .phaseCalculation]
          premises .phaseCalculation .thermalPhaseCalculation
            (by simp) (by rfl)
      exact atomClaim context .phaseStructure .firstOrderPhaseStructure
        (by rfl)
          (context.framework
            |>.radiative_model_calculation_establishes_first_order_phase_structure
              setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds thermalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .thermalPhaseStructure
      thermalRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem old_inflation_failure_route_is_semantically_realized
    (context : SemanticContext T)
    (thermalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .thermalPhaseStructure)
    (nucleationSetup :
      context.framework.StandardNucleationSetup)
    (nucleation :
      context.framework.StandardNucleationCalculation)
    (enoughExpansion :
      context.framework.sufficientExpansionForCosmologicalPuzzles
        context.initial)
    (outpaced :
      context.framework.expansionDominatesBubbleProductionAndGrowth
        context.initial)
    (vacuumExpansion :
      context.framework.EquationTwoVacuumDominatedExpansionFormulaOnSupercoolingTimes)
    (calculation :
      context.framework.OldInflationFailureCalculation context.initial) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oldInflationFailure := by
  have nucleationSetupClaim :=
    atomClaim context .nucleationSetup
      .standardNucleationSetup (by rfl) nucleationSetup
  have nucleationClaim :=
    atomClaim context .nucleationCalculation
      .standardNucleationCalculation (by rfl) nucleation
  have calculationClaim :=
    atomClaim context .oldFailureCalculation
      .oldInflationFailureCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom oldFailureRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateNucleationSetup, .supplyNucleationCalculation,
        .deriveNucleationResult, .stateOldExpansionSetup,
        .supplyOldFailureCalculation, .deriveOldFailure]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateNucleationSetup
        .nucleationSetup (by decide) nucleationSetupClaim
    · exact certifyPremiseFreeStep context .supplyNucleationCalculation
        .nucleationCalculation (by decide) nucleationClaim
    · apply certifyPremiseAwareStep context .deriveNucleationResult
        [.nucleationSetup, .nucleationCalculation]
        .nucleationResult (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.nucleationSetup, .nucleationCalculation]
          premises .nucleationSetup .standardNucleationSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.nucleationSetup, .nucleationCalculation]
          premises .nucleationCalculation .standardNucleationCalculation
            (by simp) (by rfl)
      exact atomClaim context .nucleationResult .standardNucleationResult
        (by rfl)
          (context.framework
            |>.standard_nucleation_calculation_establishes_selected_rate
              setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .stateOldExpansionSetup
        [.phaseStructure] .oldExpansionSetup (by decide)
      intro premises
      have phaseStructureFromPremises :=
        atomOfPremise context [.phaseStructure]
          premises .phaseStructure .firstOrderPhaseStructure
            (by simp) (by rfl)
      exact atomClaim context .oldExpansionSetup .oldInflationExpansionSetup
        (by rfl)
          ⟨phaseStructureFromPremises.1, enoughExpansion, outpaced,
            vacuumExpansion⟩
    · exact certifyPremiseFreeStep context .supplyOldFailureCalculation
        .oldFailureCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveOldFailure
        [.oldExpansionSetup, .oldFailureCalculation]
        .oldFailure (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.oldExpansionSetup, .oldFailureCalculation]
          premises .oldExpansionSetup .oldInflationExpansionSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.oldExpansionSetup, .oldFailureCalculation]
          premises .oldFailureCalculation .oldInflationFailureCalculation
            (by simp) (by rfl)
      exact atomClaim context .oldFailure .oldInflationFailure
        (by rfl)
          (context.framework
            |>.sufficient_old_inflation_expansion_fails_to_complete_transition
              context.initial setupFromPremises.1 setupFromPremises.2.1
                setupFromPremises.2.2.1 calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds oldFailureRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.thermalPhaseStructure]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact thermalCertificate
  exact
    certifyRoute context .oldInflationFailure
      oldFailureRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem fluctuation_slow_expansion_route_is_semantically_realized
    (context : SemanticContext T)
    (thermalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .thermalPhaseStructure)
    (oldFailureCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oldInflationFailure)
    (breakdown :
      context.framework.breakdownOccursBeforeTransitionCompletion
        context.framework.steepestDescentBreakdownTemperature)
    (fluctuationCalculation :
      context.framework.FluctuationRegimeCalculation
        context.region context.field)
    (motion :
      context.framework.fieldMovesTowardBrokenMinimum
        context.field context.framework.brokenPhase)
    (flat :
      context.framework.effectivePotentialExtremelyFlatAlongMotion
        context.framework.thermalPotential context.field
          context.framework.brokenPhase)
    (slowCalculation :
      context.framework.SlowFieldExpansionCalculation
        context.initial context.region context.field) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fluctuationSlowExpansion := by
  have fluctuationCalculationClaim :=
    atomClaim context .fluctuationCalculation
      .fluctuationRegimeCalculation (by rfl) fluctuationCalculation
  have slowCalculationClaim :=
    atomClaim context .slowCalculation .slowFieldExpansionCalculation
      (by rfl) slowCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom fluctuationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFluctuationSetup, .supplyFluctuationCalculation,
        .deriveFluctuationRegion, .stateSlowSetup,
        .supplySlowCalculation, .deriveProlongedExpansion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .stateFluctuationSetup
        [.oldFailure] .fluctuationSetup (by decide)
      intro premises
      have oldFailureFromPremises :=
        atomOfPremise context [.oldFailure]
          premises .oldFailure .oldInflationFailure
            (by simp) (by rfl)
      exact atomClaim context .fluctuationSetup .fluctuationBreakdownSetup
        (by rfl)
          ⟨breakdown, oldFailureFromPremises.1⟩
    · exact certifyPremiseFreeStep context .supplyFluctuationCalculation
        .fluctuationCalculation (by decide) fluctuationCalculationClaim
    · apply certifyPremiseAwareStep context .deriveFluctuationRegion
        [.potentialSetup, .fluctuationSetup, .fluctuationCalculation]
        .fluctuationRegion (by decide)
      intro premises
      have thermalSetupFromPremises :=
        atomOfPremise context
          [.potentialSetup, .fluctuationSetup, .fluctuationCalculation]
          premises .potentialSetup .thermalPotentialSetup
            (by simp) (by rfl)
      have breakdownSetupFromPremises :=
        atomOfPremise context
          [.potentialSetup, .fluctuationSetup, .fluctuationCalculation]
          premises .fluctuationSetup .fluctuationBreakdownSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.potentialSetup, .fluctuationSetup, .fluctuationCalculation]
          premises .fluctuationCalculation .fluctuationRegimeCalculation
            (by simp) (by rfl)
      exact atomClaim context .fluctuationRegion .generalFluctuationRegion
        (by rfl)
          (context.framework
            |>.steepest_descent_breakdown_opens_fluctuation_region_route
              context.region context.field thermalSetupFromPremises
                breakdownSetupFromPremises.1 calculationFromPremises)
    · apply certifyPremiseAwareStep context .stateSlowSetup
        [.fluctuationRegion] .slowSetup (by decide)
      intro premises
      have fluctuationFromPremises :=
        atomOfPremise context [.fluctuationRegion]
          premises .fluctuationRegion .generalFluctuationRegion
            (by simp) (by rfl)
      exact atomClaim context .slowSetup .slowFieldSetup
        (by rfl)
          ⟨fluctuationFromPremises.2.2.2.2.1, motion, flat⟩
    · exact certifyPremiseFreeStep context .supplySlowCalculation
        .slowCalculation (by decide) slowCalculationClaim
    · apply certifyPremiseAwareStep context .deriveProlongedExpansion
        [.fluctuationRegion, .slowSetup, .slowCalculation]
        .prolongedExpansion (by decide)
      intro premises
      have fluctuationFromPremises :=
        atomOfPremise context
          [.fluctuationRegion, .slowSetup, .slowCalculation]
          premises .fluctuationRegion .generalFluctuationRegion
            (by simp) (by rfl)
      have slowSetupFromPremises :=
        atomOfPremise context
          [.fluctuationRegion, .slowSetup, .slowCalculation]
          premises .slowSetup .slowFieldSetup
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.fluctuationRegion, .slowSetup, .slowCalculation]
          premises .slowCalculation .slowFieldExpansionCalculation
            (by simp) (by rfl)
      exact atomClaim context .prolongedExpansion
        .prolongedFluctuationExpansion (by rfl)
          (context.framework
            |>.flat_potential_makes_fluctuation_region_expand_for_many_efoldings
              context.initial context.region context.field
                fluctuationFromPremises.2.2.2.2.1
                  slowSetupFromPremises.2.1 slowSetupFromPremises.2.2
                    calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds fluctuationRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.thermalPhaseStructure, .oldInflationFailure]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact thermalCertificate
    · exact oldFailureCertificate
  exact
    certifyRoute context .fluctuationSlowExpansion
      fluctuationRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem expanded_region_route_is_semantically_realized
    (context : SemanticContext T)
    (thermalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .thermalPhaseStructure)
    (oldFailureCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oldInflationFailure)
    (fluctuationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .fluctuationSlowExpansion)
    (calculation :
      context.framework.RegionSizeCalculation
        context.initial context.region) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .expandedRegion := by
  have calculationClaim :=
    atomClaim context .radiusCalculation .regionSizeCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom regionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyRadiusCalculation, .deriveRegionContainment,
        .retainTuningApproximation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyRadiusCalculation
        .radiusCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveRegionContainment
        [.fluctuationRegion, .prolongedExpansion, .radiusCalculation]
        .regionContainment (by decide)
      intro premises
      have fluctuationFromPremises :=
        atomOfPremise context
          [.fluctuationRegion, .prolongedExpansion, .radiusCalculation]
          premises .fluctuationRegion .generalFluctuationRegion
            (by simp) (by rfl)
      have prolongedFromPremises :=
        atomOfPremise context
          [.fluctuationRegion, .prolongedExpansion, .radiusCalculation]
          premises .prolongedExpansion .prolongedFluctuationExpansion
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.fluctuationRegion, .prolongedExpansion, .radiusCalculation]
          premises .radiusCalculation .regionSizeCalculation
            (by simp) (by rfl)
      rcases
          context.framework
            |>.approximate_radius_calculation_places_observed_universe_in_one_region
              context.initial context.region
                fluctuationFromPremises.2.2.2.2.2.2.1
                  prolongedFromPremises.1 prolongedFromPremises.2.2.2.1
                    calculationFromPremises
        with ⟨_, _, _, _, _, _, coverage, radiusFormula⟩
      exact atomClaim context .regionContainment .observedRegionContainment
        (by rfl) ⟨coverage, radiusFormula⟩
    · apply certifyPremiseAwareStep context .retainTuningApproximation
        [.fluctuationRegion, .prolongedExpansion, .radiusCalculation]
        .tuningApproximation (by decide)
      intro premises
      have fluctuationFromPremises :=
        atomOfPremise context
          [.fluctuationRegion, .prolongedExpansion, .radiusCalculation]
          premises .fluctuationRegion .generalFluctuationRegion
            (by simp) (by rfl)
      have prolongedFromPremises :=
        atomOfPremise context
          [.fluctuationRegion, .prolongedExpansion, .radiusCalculation]
          premises .prolongedExpansion .prolongedFluctuationExpansion
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.fluctuationRegion, .prolongedExpansion, .radiusCalculation]
          premises .radiusCalculation .regionSizeCalculation
            (by simp) (by rfl)
      rcases
          context.framework
            |>.approximate_radius_calculation_places_observed_universe_in_one_region
              context.initial context.region
                fluctuationFromPremises.2.2.2.2.2.2.1
                  prolongedFromPremises.1 prolongedFromPremises.2.2.2.1
                    calculationFromPremises
        with ⟨classical, drag, approximation, radius, tuning,
          curvatureBound, _, _⟩
      exact atomClaim context .tuningApproximation .tuningAndApproximation
        (by rfl)
          ⟨classical, drag, approximation, radius, tuning, curvatureBound⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds regionRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.fluctuationSlowExpansion, .thermalPhaseStructure,
          .oldInflationFailure]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact fluctuationCertificate
    · exact thermalCertificate
    · exact oldFailureCertificate
  exact
    certifyRoute context .expandedRegion
      regionRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem cosmological_resolution_route_is_semantically_realized
    (context : SemanticContext T)
    (puzzleCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .cosmologicalPuzzles)
    (thermalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .thermalPhaseStructure)
    (oldFailureCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .oldInflationFailure)
    (fluctuationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .fluctuationSlowExpansion)
    (regionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .expandedRegion)
    (admissible :
      context.framework.admissibleInitial
        context.framework.selectedModel context.initial)
    (applies :
      context.framework.mechanismApplies
        context.framework.fluctuationExpansionMechanism
          context.framework.selectedModel context.initial)
    (calculation :
      context.framework.CosmologicalConsequencesCalculation
        context.initial context.region context.field)
    (homogeneityBridge :
      context.framework.HomogeneityInterpretationBridge
        context.region context.initial)
    (flatnessBridge :
      context.framework.FlatnessInterpretationBridge
        context.region context.initial)
    (distinctTargets :
      context.framework.homogeneityTarget ≠
        context.framework.flatnessTarget) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .cosmologicalResolution := by
  have distinctClaim :=
    atomClaim context .distinctTargets
      .distinctCosmologicalTargets (by rfl) distinctTargets
  have calculationClaim :=
    atomClaim context .consequenceCalculation
      .cosmologicalConsequenceCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom resolutionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateConsequenceSetup, .stateDistinctTargets,
        .supplyConsequenceCalculation, .deriveCosmologicalResolution,
        .deriveDefectEntropy]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .stateConsequenceSetup
        [.puzzleResult] .consequenceSetup (by decide)
      intro premises
      have puzzlesFromPremises :=
        atomOfPremise context [.puzzleResult]
          premises .puzzleResult .threeCosmologicalPuzzles
            (by simp) (by rfl)
      exact atomClaim context .consequenceSetup
        .cosmologicalConsequenceSetup (by rfl)
          ⟨puzzlesFromPremises.1, puzzlesFromPremises.2.1,
            puzzlesFromPremises.2.2, admissible, applies,
            homogeneityBridge, flatnessBridge⟩
    · exact certifyPremiseFreeStep context .stateDistinctTargets
        .distinctTargets (by decide) distinctClaim
    · exact certifyPremiseFreeStep context .supplyConsequenceCalculation
        .consequenceCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveCosmologicalResolution
        [.consequenceSetup, .fluctuationRegion, .prolongedExpansion,
          .regionContainment, .consequenceCalculation, .distinctTargets]
        .cosmologicalResolution (by decide)
      intro premises
      have setupFromPremises :=
        atomOfPremise context
          [.consequenceSetup, .fluctuationRegion, .prolongedExpansion,
            .regionContainment, .consequenceCalculation, .distinctTargets]
          premises .consequenceSetup .cosmologicalConsequenceSetup
            (by simp) (by rfl)
      have fluctuationFromPremises :=
        atomOfPremise context
          [.consequenceSetup, .fluctuationRegion, .prolongedExpansion,
            .regionContainment, .consequenceCalculation, .distinctTargets]
          premises .fluctuationRegion .generalFluctuationRegion
            (by simp) (by rfl)
      have prolongedFromPremises :=
        atomOfPremise context
          [.consequenceSetup, .fluctuationRegion, .prolongedExpansion,
            .regionContainment, .consequenceCalculation, .distinctTargets]
          premises .prolongedExpansion .prolongedFluctuationExpansion
            (by simp) (by rfl)
      have coverageFromPremises :=
        atomOfPremise context
          [.consequenceSetup, .fluctuationRegion, .prolongedExpansion,
            .regionContainment, .consequenceCalculation, .distinctTargets]
          premises .regionContainment .observedRegionContainment
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.consequenceSetup, .fluctuationRegion, .prolongedExpansion,
            .regionContainment, .consequenceCalculation, .distinctTargets]
          premises .consequenceCalculation .cosmologicalConsequenceCalculation
            (by simp) (by rfl)
      have distinctFromPremises :=
        atomOfPremise context
          [.consequenceSetup, .fluctuationRegion, .prolongedExpansion,
            .regionContainment, .consequenceCalculation, .distinctTargets]
          premises .distinctTargets .distinctCosmologicalTargets
            (by simp) (by rfl)
      have result :=
        context.framework
          |>.expanded_fluctuation_region_yields_scoped_cosmological_conclusions
            context.initial context.region context.field
              setupFromPremises.2.2.2.1 setupFromPremises.2.2.2.2.1
                fluctuationFromPremises.2.2.2.2.1
                  prolongedFromPremises.2.2.1 coverageFromPremises.1
                    calculationFromPremises
                      setupFromPremises.2.2.2.2.2.1
                        setupFromPremises.2.2.2.2.2.2
                          distinctFromPremises
      exact atomClaim context .cosmologicalResolution
        .homogeneityAndFlatnessResolution (by rfl)
          ⟨result.1, result.2.1⟩
    · apply certifyPremiseAwareStep context .deriveDefectEntropy
        [.fluctuationRegion, .regionContainment, .consequenceCalculation]
        .defectEntropy (by decide)
      intro premises
      have fluctuationFromPremises :=
        atomOfPremise context
          [.fluctuationRegion, .regionContainment, .consequenceCalculation]
          premises .fluctuationRegion .generalFluctuationRegion
            (by simp) (by rfl)
      have coverageFromPremises :=
        atomOfPremise context
          [.fluctuationRegion, .regionContainment, .consequenceCalculation]
          premises .regionContainment .observedRegionContainment
            (by simp) (by rfl)
      have calculationFromPremises :=
        atomOfPremise context
          [.fluctuationRegion, .regionContainment, .consequenceCalculation]
          premises .consequenceCalculation .cosmologicalConsequenceCalculation
            (by simp) (by rfl)
      have physical :=
        calculationFromPremises fluctuationFromPremises.2.2.2.2.1
          coverageFromPremises.1
      exact atomClaim context .defectEntropy .defectAndEntropyConsequences
        (by rfl)
          ⟨physical.2.2.1, physical.2.2.2.1,
            physical.2.2.2.2.1, physical.2.2.2.2.2.1,
            physical.2.2.2.2.2.2⟩
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds resolutionRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.cosmologicalPuzzles, .fluctuationSlowExpansion,
          .expandedRegion, .thermalPhaseStructure,
          .oldInflationFailure]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact puzzleCertificate
    · exact fluctuationCertificate
    · exact regionCertificate
    · exact thermalCertificate
    · exact oldFailureCertificate
  exact
    certifyRoute context .cosmologicalResolution
      resolutionRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem scope_route_is_semantically_realized
    (context : SemanticContext T)
    (assessment :
      context.framework.DeferredPhysicsAssessment context.region) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope := by
  have setupClaim :=
    atomClaim context .scopeAssessment .deferredPhysicsAssessment
      (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScopeAssessment, .retainDeferredPhysics]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .stateScopeAssessment
        .scopeAssessment (by decide) setupClaim
    · apply certifyPremiseAwareStep context .retainDeferredPhysics
        [.scopeAssessment] .deferredPhysics (by decide)
      intro premises
      have assessmentFromPremises :=
        atomOfPremise context [.scopeAssessment]
          premises .scopeAssessment .deferredPhysicsAssessment
            (by simp) (by rfl)
      exact atomClaim context .deferredPhysics
        .curvatureThermalizationBaryogenesisOpen (by rfl)
          (context.framework
            |>.flat_space_result_preserves_deferred_curvature_and_reheating_obligations
              context.region assessmentFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .scope
      scopeRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (puzzleSetup : context.framework.HotBigBangPuzzleSetup)
    (puzzleCalculation :
      context.framework.HotBigBangPuzzleCalculation)
    (thermalSetup : context.framework.ThermalPotentialSetup)
    (thermalCalculation :
      context.framework.ThermalPhaseStructureCalculation)
    (nucleationSetup :
      context.framework.StandardNucleationSetup)
    (nucleation :
      context.framework.StandardNucleationCalculation)
    (enoughExpansion :
      context.framework.sufficientExpansionForCosmologicalPuzzles
        context.initial)
    (outpaced :
      context.framework.expansionDominatesBubbleProductionAndGrowth
        context.initial)
    (vacuumExpansion :
      context.framework.EquationTwoVacuumDominatedExpansionFormulaOnSupercoolingTimes)
    (oldFailureCalculation :
      context.framework.OldInflationFailureCalculation context.initial)
    (breakdown :
      context.framework.breakdownOccursBeforeTransitionCompletion
        context.framework.steepestDescentBreakdownTemperature)
    (fluctuationCalculation :
      context.framework.FluctuationRegimeCalculation
        context.region context.field)
    (motion :
      context.framework.fieldMovesTowardBrokenMinimum
        context.field context.framework.brokenPhase)
    (flat :
      context.framework.effectivePotentialExtremelyFlatAlongMotion
        context.framework.thermalPotential context.field
          context.framework.brokenPhase)
    (slowCalculation :
      context.framework.SlowFieldExpansionCalculation
        context.initial context.region context.field)
    (radiusCalculation :
      context.framework.RegionSizeCalculation context.initial context.region)
    (admissible :
      context.framework.admissibleInitial
        context.framework.selectedModel context.initial)
    (applies :
      context.framework.mechanismApplies
        context.framework.fluctuationExpansionMechanism
          context.framework.selectedModel context.initial)
    (consequenceCalculation :
      context.framework.CosmologicalConsequencesCalculation
        context.initial context.region context.field)
    (homogeneityBridge :
      context.framework.HomogeneityInterpretationBridge
        context.region context.initial)
    (flatnessBridge :
      context.framework.FlatnessInterpretationBridge
        context.region context.initial)
    (distinctTargets :
      context.framework.homogeneityTarget ≠
        context.framework.flatnessTarget)
    (scopeAssessment :
      context.framework.DeferredPhysicsAssessment context.region) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have puzzles :=
    cosmological_puzzles_route_is_semantically_realized
      context puzzleSetup puzzleCalculation
  have thermal :=
    thermal_phase_structure_route_is_semantically_realized
      context thermalSetup thermalCalculation
  have oldFailure :=
    old_inflation_failure_route_is_semantically_realized
      context thermal nucleationSetup nucleation enoughExpansion outpaced
        vacuumExpansion oldFailureCalculation
  have fluctuation :=
    fluctuation_slow_expansion_route_is_semantically_realized
      context thermal oldFailure breakdown fluctuationCalculation
        motion flat slowCalculation
  have region :=
    expanded_region_route_is_semantically_realized
      context thermal oldFailure fluctuation radiusCalculation
  have resolution :=
    cosmological_resolution_route_is_semantically_realized
      context puzzles thermal oldFailure fluctuation region
        admissible applies consequenceCalculation
          homogeneityBridge flatnessBridge distinctTargets
  have scopeCertificate :=
    scope_route_is_semantically_realized
      context scopeAssessment
  intro routeId routeMem
  simp [RoutedArgument.routeIds, routedArgument, routes] at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact puzzles
  · exact thermal
  · exact oldFailure
  · exact fluctuation
  · exact region
  · exact resolution
  · exact scopeCertificate

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (puzzleSetup : context.framework.HotBigBangPuzzleSetup)
    (puzzleCalculation :
      context.framework.HotBigBangPuzzleCalculation)
    (thermalSetup : context.framework.ThermalPotentialSetup)
    (thermalCalculation :
      context.framework.ThermalPhaseStructureCalculation)
    (nucleationSetup :
      context.framework.StandardNucleationSetup)
    (nucleation :
      context.framework.StandardNucleationCalculation)
    (enoughExpansion :
      context.framework.sufficientExpansionForCosmologicalPuzzles
        context.initial)
    (outpaced :
      context.framework.expansionDominatesBubbleProductionAndGrowth
        context.initial)
    (vacuumExpansion :
      context.framework.EquationTwoVacuumDominatedExpansionFormulaOnSupercoolingTimes)
    (oldFailureCalculation :
      context.framework.OldInflationFailureCalculation context.initial)
    (breakdown :
      context.framework.breakdownOccursBeforeTransitionCompletion
        context.framework.steepestDescentBreakdownTemperature)
    (fluctuationCalculation :
      context.framework.FluctuationRegimeCalculation
        context.region context.field)
    (motion :
      context.framework.fieldMovesTowardBrokenMinimum
        context.field context.framework.brokenPhase)
    (flat :
      context.framework.effectivePotentialExtremelyFlatAlongMotion
        context.framework.thermalPotential context.field
          context.framework.brokenPhase)
    (slowCalculation :
      context.framework.SlowFieldExpansionCalculation
        context.initial context.region context.field)
    (radiusCalculation :
      context.framework.RegionSizeCalculation context.initial context.region)
    (admissible :
      context.framework.admissibleInitial
        context.framework.selectedModel context.initial)
    (applies :
      context.framework.mechanismApplies
        context.framework.fluctuationExpansionMechanism
          context.framework.selectedModel context.initial)
    (consequenceCalculation :
      context.framework.CosmologicalConsequencesCalculation
        context.initial context.region context.field)
    (homogeneityBridge :
      context.framework.HomogeneityInterpretationBridge
        context.region context.initial)
    (flatnessBridge :
      context.framework.FlatnessInterpretationBridge
        context.region context.initial)
    (distinctTargets :
      context.framework.homogeneityTarget ≠
        context.framework.flatnessTarget)
    (scopeAssessment :
      context.framework.DeferredPhysicsAssessment context.region) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds :=
  all_routes_are_semantically_realizable
    context puzzleSetup puzzleCalculation thermalSetup thermalCalculation
      nucleationSetup nucleation enoughExpansion outpaced vacuumExpansion
        oldFailureCalculation breakdown fluctuationCalculation motion flat
          slowCalculation radiusCalculation admissible applies
            consequenceCalculation homogeneityBridge flatnessBridge
              distinctTargets scopeAssessment

end SemanticContext

end PhysicsLogic.Papers.AlbrechtSteinhardt1982
