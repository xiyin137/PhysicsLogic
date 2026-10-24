import PhysicsLogic.Papers.LeeYang1952
import PhysicsLogic.Papers.LeeYang1952.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Lee and Yang 1952

Every source-map atom is interpreted by a proposition from the paper-local
semantic vocabulary. Each route is then certified from explicit physical,
mathematical, or interpretive hypotheses.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.LeeYang1952

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : LeeYangTypes) where
  framework : LeeYangFramework T
  zeroFreeRegion : T.Region
  analyticActivity : T.Activity
  transitionActivity : T.Activity

namespace SemanticContext

variable {T : LeeYangTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .finiteVolumeSetup =>
      context.framework.FiniteVolumeSetup
        context.framework.latticeGasDescription
  | .finiteGrandPartitionFormula =>
      context.framework.FiniteGrandPartitionFormulaData
        context.framework.latticeGasDescription
  | .finitePositiveActivityZeroExclusion =>
      ∀ size activity,
        context.framework.positiveRealActivity activity →
          ¬context.framework.finitePartitionZeroAt
            (context.framework.finiteDescription
              context.framework.latticeGasDescription size)
            size activity
  | .infiniteVolumePressureCalculation =>
      context.framework.InfiniteVolumePressureCalculation
        context.framework.latticeGasDescription
  | .pressureLimitProperties =>
      ∀ activity,
        context.framework.positiveRealActivity activity →
          context.framework.infiniteVolumePressureExistsAt
              context.framework.latticeGasDescription activity ∧
            context.framework.pressureLimitShapeIndependentAt
              context.framework.latticeGasDescription activity ∧
            context.framework.limitingPressureContinuousAt
              context.framework.latticeGasDescription activity ∧
            context.framework.limitingPressureMonotoneAt
              context.framework.latticeGasDescription activity
  | .zeroFreePositiveAxisRegion =>
      context.framework.positiveRealActivity context.analyticActivity ∧
        context.framework.contains
          context.zeroFreeRegion context.analyticActivity ∧
        context.framework.ZeroFreePositiveAxisRegion
          context.framework.latticeGasDescription context.zeroFreeRegion
  | .zeroFreeAnalyticityCalculation =>
      context.framework.ZeroFreeAnalyticityCalculation
        context.framework.latticeGasDescription
  | .analyticSinglePhaseBridge =>
      context.framework.AnalyticSinglePhaseBridge
        context.framework.latticeGasDescription
  | .analyticSinglePhase =>
      context.framework.limitingPressureAnalyticIn
          context.framework.latticeGasDescription context.zeroFreeRegion ∧
        context.framework.limitingDensityAnalyticIn
          context.framework.latticeGasDescription context.zeroFreeRegion ∧
        context.framework.thermodynamicDerivativesCommuteWithLimitIn
          context.framework.latticeGasDescription context.zeroFreeRegion ∧
        context.framework.singlePhaseAt
          context.framework.latticeGasDescription context.analyticActivity
  | .selectedPhaseTransition =>
      context.framework.positiveRealActivity context.transitionActivity ∧
        context.framework.phaseTransitionAt
          context.framework.latticeGasDescription context.transitionActivity
  | .transitionLocalizationCalculation =>
      context.framework.TransitionRequiresZeroAccumulation
        context.framework.latticeGasDescription
  | .selectedZeroAccumulation =>
      (context.framework.toPhaseLimitContext
        context.framework.latticeGasDescription).ExceptionalPointsAccumulateAt
          context.transitionActivity
  | .accumulationSingularityBridge =>
      context.framework.ZeroAccumulationSingularityBridgeOnPositiveAxis
        context.framework.latticeGasDescription
  | .singularityPhaseBridge =>
      context.framework.SingularityPhaseBoundaryBridge
        context.framework.latticeGasDescription
  | .selectedSingularityAndPhaseBoundary =>
      context.framework.singularAt
          (context.framework.limitingDescription
            context.framework.latticeGasDescription)
          context.transitionActivity ∧
        context.framework.phaseTransitionAt
          context.framework.latticeGasDescription context.transitionActivity
  | .transitionDiscontinuityCalculation =>
      context.framework.TransitionDiscontinuityCalculation
        context.framework.latticeGasDescription
  | .pressureContinuousDensityDiscontinuous =>
      context.framework.limitingPressureContinuousAtTransition
          context.framework.latticeGasDescription context.transitionActivity ∧
        context.framework.limitingDensityDiscontinuousAtTransition
          context.framework.latticeGasDescription context.transitionActivity
  | .isingLatticeGasDictionaryCalculation =>
      context.framework.IsingLatticeGasEquivalenceCalculation
  | .predictionEquivalence =>
      (∀ field size,
        (context.framework.dictionaryFamily.model field size).FiniteDictionary) ∧
      (∀ field, Filter.Tendsto
        (fun size => (context.framework.dictionaryFamily.model field size).pressure)
        context.framework.dictionaryFamily.sizeFilter
        (nhds (context.framework.dictionaryFamily.pressureLimit field))) ∧
      (∀ size activity, context.framework.positiveRealActivity activity →
        context.framework.grandPartitionValueAt context.framework.latticeGasDescription size activity =
          ((context.framework.dictionaryFamily.model
            (context.framework.dictionaryFieldAt activity) size).gasPartition : ℂ) ∧
        context.framework.grandPartitionValueAt context.framework.latticeGasDescription size activity =
          (((context.framework.dictionaryFamily.model
            (context.framework.dictionaryFieldAt activity) size).weightFactor *
            (context.framework.dictionaryFamily.model
              (context.framework.dictionaryFieldAt activity) size).spinPartition : ℝ) : ℂ) ∧
        context.framework.grandPartitionValueAt context.framework.latticeGasDescription size activity ≠ 0) ∧
      (∀ size energy, context.framework.HomogeneousDictionaryCoefficientCalibration size energy →
        context.framework.EquationFourGrandPartitionPolynomialFormulaAt
          context.framework.latticeGasDescription size ∧
        context.framework.PositiveEquationFourCoefficientFormulaAt
          context.framework.latticeGasDescription size) ∧
      context.framework.toPredictionContext.EmpiricallyEquivalent
        context.framework.isingDescription
        context.framework.latticeGasDescription
        context.framework.selectedTemperature
        context.framework.ThermodynamicSector
  | .transitionCorrespondence =>
      ∀ activity,
        context.framework.phaseTransitionAt
            context.framework.isingDescription activity ↔
          context.framework.phaseTransitionAt
            context.framework.latticeGasDescription activity
  | .ferromagneticInteraction =>
      context.framework.ferromagneticPairInteraction
        context.framework.latticeGasDescription
  | .circleTheoremCalculation =>
      context.framework.CircleTheoremForPaperModels
  | .allFiniteZerosOnCircle =>
      context.framework.allFiniteZerosOnUnitCircle
        context.framework.latticeGasDescription
  | .circleAccumulationCalculation =>
      context.framework.CircleAccumulationCalculation
        context.framework.latticeGasDescription
  | .positiveAxisCircleIntersection =>
      context.framework.PositiveAxisCircleIntersectionCalculation
  | .possibleTransitionLocalizedAtUnit =>
      ∀ activity,
        context.framework.positiveRealActivity activity →
          context.framework.phaseTransitionAt
              context.framework.latticeGasDescription activity →
            activity = context.framework.unitActivity ∧
              context.framework.fugacityValueAt context.framework.latticeGasDescription activity =
                (context.framework.fugacityScaleAt context.framework.latticeGasDescription : ℂ)
  | .oneDimensionalFerromagneticInteraction =>
      context.framework.ferromagneticPairInteraction
        context.framework.oneDimensionalIsingDescription
  | .oneDimensionalCircleZeros =>
      context.framework.allFiniteZerosOnUnitCircle
        context.framework.oneDimensionalIsingDescription
  | .oneDimensionalTransitionLocalizationCalculation =>
      context.framework.TransitionRequiresZeroAccumulation
        context.framework.oneDimensionalIsingDescription
  | .oneDimensionalRootGapCalculation =>
      context.framework.OneDimensionalRootGapCalculation
  | .oneDimensionalNoTransition =>
      context.framework.oneDimensionalRootArcAvoidsPhysicalPoint
          context.framework.oneDimensionalIsingDescription ∧
        ∀ activity,
          context.framework.positiveRealActivity activity →
            ¬context.framework.phaseTransitionAt
              context.framework.oneDimensionalIsingDescription activity
  | .belowCriticalTemperature =>
      context.framework.belowCriticalTemperature
        context.framework.selectedTemperature
  | .twoDimensionalExactCalculation =>
      context.framework.TwoDimensionalSquareLatticeCalculation
  | .twoDimensionalMicroscopicSetup =>
      context.framework.TwoDimensionalMicroscopicSetup
  | .twoDimensionalMagnetizationConvergence =>
      context.framework.TwoDimensionalMagnetizationConvergence
  | .twoDimensionalAngularCalculation =>
      context.framework.TwoDimensionalAngularCalculation
  | .spontaneousDiscontinuityPhaseBridge =>
      context.framework.SpontaneousDiscontinuityPhaseBridge
  | .twoDimensionalTransitionAndDensityJump =>
      context.framework.spontaneousMagnetizationDiscontinuousAtZeroField
          context.framework.isingDescription
          context.framework.selectedTemperature ∧
        context.framework.phaseTransitionAt
          context.framework.isingDescription context.framework.unitActivity ∧
        context.framework.phaseTransitionAt
          context.framework.latticeGasDescription
          context.framework.unitActivity ∧
        context.framework.rootDensityNonzeroAtPhysicalPoint
          context.framework.latticeGasDescription
          context.framework.unitActivity ∧
        context.framework.liquidGasDensityJumpMatchesRootDensity
          context.framework.latticeGasDescription
          context.framework.unitActivity
  | .unitActivityPositive =>
      context.framework.positiveRealActivity context.framework.unitActivity
  | .twoDimensionalZeroAccumulation =>
      (context.framework.toPhaseLimitContext
        context.framework.latticeGasDescription).ExceptionalPointsAccumulateAt
          context.framework.unitActivity
  | .scopeAssessment =>
      context.framework.ScopeAssessment
  | .scopeConclusion =>
      context.framework.continuumLimitOfLatticeGasControlled
          context.framework.latticeGasDescription ∧
        ¬context.framework.finiteFieldTwoDimensionalSolutionKnown
          context.framework.isingDescription ∧
        ¬context.framework.fullRootDistributionReconstructed
          context.framework.isingDescription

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

/-- Theorem 3's lattice-gas atom has a root and constrains its actual modulus. -/
theorem circle_zero_atom_retains_inhabited_complex_unit_partition_roots
    (context : SemanticContext T)
    (circle : context.interpretAtom .allFiniteZerosOnCircle) :
    (∃ size activity,
      context.framework.grandPartitionValueAt
        context.framework.latticeGasDescription size activity = 0) ∧
      ∀ size activity,
        context.framework.grandPartitionValueAt
            context.framework.latticeGasDescription size activity = 0 →
          context.framework.finitePartitionZeroAt
              (context.framework.finiteDescription
                context.framework.latticeGasDescription size) size activity ∧
            (context.framework.activityValueAt activity).re ^ 2 +
                (context.framework.activityValueAt activity).im ^ 2 = 1 :=
  circle

/-- The one-dimensional specialization keeps the same nonvacuous circle result. -/
theorem one_dimensional_circle_atom_retains_inhabited_complex_unit_roots
    (context : SemanticContext T)
    (circle : context.interpretAtom .oneDimensionalCircleZeros) :
    (∃ size activity,
      context.framework.grandPartitionValueAt
        context.framework.oneDimensionalIsingDescription size activity = 0) ∧
      ∀ size activity,
        context.framework.grandPartitionValueAt
            context.framework.oneDimensionalIsingDescription size activity =
          0 →
          context.framework.finitePartitionZeroAt
              (context.framework.finiteDescription
                context.framework.oneDimensionalIsingDescription size)
                size activity ∧
            (context.framework.activityValueAt activity).re ^ 2 +
                (context.framework.activityValueAt activity).im ^ 2 = 1 :=
  circle

/-- A lattice-gas circle-theorem claim contains a represented finite root. -/
theorem circle_zero_atom_exhibits_represented_finite_partition_root
    (context : SemanticContext T)
    (circle : context.interpretAtom .allFiniteZerosOnCircle) :
    ∃ size activity,
      context.framework.finitePartitionZeroAt
          (context.framework.finiteDescription
            context.framework.latticeGasDescription size) size activity ∧
        context.framework.grandPartitionValueAt
            context.framework.latticeGasDescription size activity = 0 ∧
          (context.framework.activityValueAt activity).re ^ 2 +
              (context.framework.activityValueAt activity).im ^ 2 = 1 := by
  obtain ⟨⟨size, activity, zero⟩, allRoots⟩ := circle
  obtain ⟨represented, unit⟩ := allRoots size activity zero
  exact ⟨size, activity, represented, zero, unit⟩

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

theorem thermodynamic_limit_route_is_semantically_realized
    (context : SemanticContext T)
    (setup :
      context.framework.FiniteVolumeSetup
        context.framework.latticeGasDescription)
    (formulaData :
      context.framework.FiniteGrandPartitionFormulaData
        context.framework.latticeGasDescription)
    (calculation :
      context.framework.InfiniteVolumePressureCalculation
        context.framework.latticeGasDescription) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thermodynamicLimit := by
  have setupClaim :=
    atomClaim context .finiteSetup .finiteVolumeSetup (by rfl) setup
  have formulaClaim :=
    atomClaim context .finiteFormula .finiteGrandPartitionFormula
      (by rfl) formulaData
  have calculationClaim :=
    atomClaim context .limitCalculation
      .infiniteVolumePressureCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        thermodynamicLimitRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFiniteSetup, .stateFiniteFormula,
        .deriveFiniteNoPositiveZero, .supplyLimitCalculation,
        .deriveLimitResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateFiniteSetup .finiteSetup
        (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateFiniteFormula
        .finiteFormula (by decide) formulaClaim
    · apply certifyPremiseAwareStep context .deriveFiniteNoPositiveZero
        [.finiteSetup, .finiteFormula] .finiteNoPositiveZero (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.finiteSetup, .finiteFormula] premises .finiteSetup
          .finiteVolumeSetup (by simp) (by rfl)
      have formulaFromPremises := atomOfPremise context
        [.finiteSetup, .finiteFormula] premises .finiteFormula
          .finiteGrandPartitionFormula (by simp) (by rfl)
      exact atomClaim context .finiteNoPositiveZero
        .finitePositiveActivityZeroExclusion (by rfl)
        (fun size activity positive =>
          (context.framework
            |>.finite_partition_polynomial_excludes_positive_real_zeros
              context.framework.latticeGasDescription setupFromPremises
                formulaFromPremises size activity positive).2.2)
    · exact certifyPremiseFreeStep context .supplyLimitCalculation
        .limitCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveLimitResult
        [.finiteSetup, .finiteFormula, .limitCalculation] .limitResult
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.finiteSetup, .finiteFormula, .limitCalculation] premises
          .finiteSetup .finiteVolumeSetup (by simp) (by rfl)
      have formulaFromPremises := atomOfPremise context
        [.finiteSetup, .finiteFormula, .limitCalculation] premises
          .finiteFormula .finiteGrandPartitionFormula (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.finiteSetup, .finiteFormula, .limitCalculation] premises
          .limitCalculation .infiniteVolumePressureCalculation
            (by simp) (by rfl)
      exact atomClaim context .limitResult .pressureLimitProperties
        (by rfl)
        (fun activity positive =>
          context.framework
            |>.finite_setup_and_limit_calculation_establish_pressure_limit
              context.framework.latticeGasDescription setupFromPremises
                formulaFromPremises calculationFromPremises activity positive)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds thermodynamicLimitRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .thermodynamicLimit thermodynamicLimitRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem zero_free_analyticity_route_is_semantically_realized
    (context : SemanticContext T)
    (zeroFree :
      context.framework.positiveRealActivity context.analyticActivity ∧
        context.framework.contains
          context.zeroFreeRegion context.analyticActivity ∧
        context.framework.ZeroFreePositiveAxisRegion
          context.framework.latticeGasDescription context.zeroFreeRegion)
    (calculation :
      context.framework.ZeroFreeAnalyticityCalculation
        context.framework.latticeGasDescription)
    (bridge :
      context.framework.AnalyticSinglePhaseBridge
        context.framework.latticeGasDescription) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .zeroFreeAnalyticity := by
  have zeroFreeClaim :=
    atomClaim context .zeroFreeRegion .zeroFreePositiveAxisRegion
      (by rfl) zeroFree
  have calculationClaim :=
    atomClaim context .analyticityCalculation
      .zeroFreeAnalyticityCalculation (by rfl) calculation
  have bridgeClaim :=
    atomClaim context .singlePhaseBridge .analyticSinglePhaseBridge
      (by rfl) bridge
  have stepsSound :
      argument.StepsSound context.interpretAtom
        zeroFreeAnalyticityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateZeroFreeRegion, .supplyAnalyticityCalculation,
        .stateSinglePhaseBridge, .deriveAnalyticPhase]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateZeroFreeRegion
        .zeroFreeRegion (by decide) zeroFreeClaim
    · exact certifyPremiseFreeStep context .supplyAnalyticityCalculation
        .analyticityCalculation
          (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .stateSinglePhaseBridge
        .singlePhaseBridge
          (by decide) bridgeClaim
    · apply certifyPremiseAwareStep context .deriveAnalyticPhase
        [.zeroFreeRegion, .analyticityCalculation, .singlePhaseBridge]
          .analyticPhase (by decide)
      intro premises
      have zeroFreeFromPremises := atomOfPremise context
        [.zeroFreeRegion, .analyticityCalculation, .singlePhaseBridge]
          premises .zeroFreeRegion .zeroFreePositiveAxisRegion
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.zeroFreeRegion, .analyticityCalculation, .singlePhaseBridge]
          premises .analyticityCalculation .zeroFreeAnalyticityCalculation
            (by simp) (by rfl)
      have bridgeFromPremises := atomOfPremise context
        [.zeroFreeRegion, .analyticityCalculation, .singlePhaseBridge]
          premises .singlePhaseBridge .analyticSinglePhaseBridge
            (by simp) (by rfl)
      exact atomClaim context .analyticPhase .analyticSinglePhase
        (by rfl)
        (context.framework.zero_free_region_gives_analytic_single_phase
          context.framework.latticeGasDescription context.zeroFreeRegion
            context.analyticActivity zeroFreeFromPremises.2.2
              calculationFromPremises bridgeFromPremises
                zeroFreeFromPremises.1 zeroFreeFromPremises.2.1)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds zeroFreeAnalyticityRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .zeroFreeAnalyticity zeroFreeAnalyticityRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem transition_zeros_route_is_semantically_realized
    (context : SemanticContext T)
    (selected :
      context.framework.positiveRealActivity context.transitionActivity ∧
        context.framework.phaseTransitionAt
          context.framework.latticeGasDescription context.transitionActivity)
    (localization :
      context.framework.TransitionRequiresZeroAccumulation
        context.framework.latticeGasDescription)
    (singularityBridge :
      context.framework.ZeroAccumulationSingularityBridgeOnPositiveAxis
        context.framework.latticeGasDescription)
    (phaseBridge :
      context.framework.SingularityPhaseBoundaryBridge
        context.framework.latticeGasDescription)
    (discontinuity :
      context.framework.TransitionDiscontinuityCalculation
        context.framework.latticeGasDescription) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .transitionZeros := by
  have selectedClaim :=
    atomClaim context .selectedTransition .selectedPhaseTransition
      (by rfl) selected
  have localizationClaim :=
    atomClaim context .transitionLocalization
      .transitionLocalizationCalculation (by rfl) localization
  have singularityBridgeClaim :=
    atomClaim context .accumulationBridge
      .accumulationSingularityBridge (by rfl) singularityBridge
  have phaseBridgeClaim :=
    atomClaim context .phaseBridge .singularityPhaseBridge
      (by rfl) phaseBridge
  have discontinuityClaim :=
    atomClaim context .discontinuityCalculation
      .transitionDiscontinuityCalculation (by rfl) discontinuity
  have stepsSound :
      argument.StepsSound context.interpretAtom
        transitionZerosRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSelectedTransition, .supplyTransitionLocalization,
        .deriveZeroAccumulation, .stateAccumulationBridge,
        .statePhaseBridge, .deriveSingularPhaseBoundary,
        .supplyDiscontinuityCalculation,
        .deriveTransitionDiscontinuity]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSelectedTransition
        .selectedTransition (by decide) selectedClaim
    · exact certifyPremiseFreeStep context .supplyTransitionLocalization
        .transitionLocalization
          (by decide) localizationClaim
    · apply certifyPremiseAwareStep context .deriveZeroAccumulation
        [.selectedTransition, .transitionLocalization] .zeroAccumulation
          (by decide)
      intro premises
      have selectedFromPremises := atomOfPremise context
        [.selectedTransition, .transitionLocalization] premises
          .selectedTransition .selectedPhaseTransition (by simp) (by rfl)
      have localizationFromPremises := atomOfPremise context
        [.selectedTransition, .transitionLocalization] premises
          .transitionLocalization .transitionLocalizationCalculation
            (by simp) (by rfl)
      exact atomClaim context .zeroAccumulation .selectedZeroAccumulation
        (by rfl)
        (context.framework
          |>.transition_can_occur_only_where_zeros_accumulate
            context.framework.latticeGasDescription
              localizationFromPremises context.transitionActivity
                selectedFromPremises.1 selectedFromPremises.2)
    · exact certifyPremiseFreeStep context .stateAccumulationBridge
        .accumulationBridge
          (by decide) singularityBridgeClaim
    · exact certifyPremiseFreeStep context .statePhaseBridge
        .phaseBridge (by decide) phaseBridgeClaim
    · apply certifyPremiseAwareStep context
        .deriveSingularPhaseBoundary
        [.selectedTransition, .zeroAccumulation, .accumulationBridge,
          .phaseBridge] .singularPhaseBoundary (by decide)
      intro premises
      have selectedFromPremises := atomOfPremise context
        [.selectedTransition, .zeroAccumulation, .accumulationBridge,
          .phaseBridge] premises .selectedTransition
            .selectedPhaseTransition (by simp) (by rfl)
      have accumulationFromPremises := atomOfPremise context
        [.selectedTransition, .zeroAccumulation, .accumulationBridge,
          .phaseBridge] premises .zeroAccumulation
            .selectedZeroAccumulation (by simp) (by rfl)
      have singularityFromPremises := atomOfPremise context
        [.selectedTransition, .zeroAccumulation, .accumulationBridge,
          .phaseBridge] premises .accumulationBridge
            .accumulationSingularityBridge (by simp) (by rfl)
      have phaseFromPremises := atomOfPremise context
        [.selectedTransition, .zeroAccumulation, .accumulationBridge,
          .phaseBridge] premises .phaseBridge .singularityPhaseBridge
            (by simp) (by rfl)
      exact atomClaim context .singularPhaseBoundary
        .selectedSingularityAndPhaseBoundary (by rfl)
        (context.framework
          |>.accumulated_zeros_yield_a_phase_boundary_through_explicit_bridges
            context.framework.latticeGasDescription
              context.transitionActivity selectedFromPremises.1
                accumulationFromPremises singularityFromPremises
                  phaseFromPremises)
    · exact certifyPremiseFreeStep context
        .supplyDiscontinuityCalculation .discontinuityCalculation
          (by decide) discontinuityClaim
    · apply certifyPremiseAwareStep context .deriveTransitionDiscontinuity
        [.selectedTransition, .discontinuityCalculation]
          .transitionDiscontinuity (by decide)
      intro premises
      have selectedFromPremises := atomOfPremise context
        [.selectedTransition, .discontinuityCalculation] premises
          .selectedTransition .selectedPhaseTransition (by simp) (by rfl)
      have discontinuityFromPremises := atomOfPremise context
        [.selectedTransition, .discontinuityCalculation] premises
          .discontinuityCalculation .transitionDiscontinuityCalculation
            (by simp) (by rfl)
      exact atomClaim context .transitionDiscontinuity
        .pressureContinuousDensityDiscontinuous (by rfl)
        (discontinuityFromPremises context.transitionActivity
          selectedFromPremises.1 selectedFromPremises.2)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds transitionZerosRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .transitionZeros transitionZerosRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem model_dictionary_route_is_semantically_realized
    (context : SemanticContext T)
    (calculation :
      context.framework.IsingLatticeGasEquivalenceCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .modelDictionary := by
  have calculationClaim :=
    atomClaim context .dictionaryCalculation
      .isingLatticeGasDictionaryCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        modelDictionaryRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyDictionaryCalculation, .derivePredictionDictionary,
        .deriveTransitionDictionary]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyDictionaryCalculation
        .dictionaryCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .derivePredictionDictionary
        [.dictionaryCalculation] .predictionDictionary (by decide)
      intro premises
      have calculationFromPremises := atomOfPremise context
        [.dictionaryCalculation] premises .dictionaryCalculation
          .isingLatticeGasDictionaryCalculation (by simp) (by rfl)
      exact atomClaim context .predictionDictionary .predictionEquivalence
        (by rfl)
        ⟨context.framework.dictionaryFamily.finite_family_realizes_the_dictionary
            calculationFromPremises.1,
          context.framework.dictionaryFamily.finite_dictionary_transports_the_pressure_limit
            calculationFromPremises.1 calculationFromPremises.2.1,
          context.framework.dictionary_partition_readout_is_the_actual_finite_ensemble
            calculationFromPremises,
          context.framework.homogeneous_microscopic_dictionary_derives_equation_four
            calculationFromPremises.2.2.2.2,
          (context.framework
          |>.ising_lattice_gas_dictionary_realizes_prediction_equivalence
            calculationFromPremises)⟩
    · apply certifyPremiseAwareStep context .deriveTransitionDictionary
        [.dictionaryCalculation] .transitionDictionary (by decide)
      intro premises
      have calculationFromPremises := atomOfPremise context
        [.dictionaryCalculation] premises .dictionaryCalculation
          .isingLatticeGasDictionaryCalculation (by simp) (by rfl)
      exact atomClaim context .transitionDictionary .transitionCorrespondence
        (by rfl)
        (fun activity =>
          context.framework
            |>.ising_lattice_gas_dictionary_transfers_phase_transitions
              calculationFromPremises activity)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds modelDictionaryRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .modelDictionary modelDictionaryRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem circle_theorem_route_is_semantically_realized
    (context : SemanticContext T)
    (calculation : context.framework.CircleTheoremForPaperModels) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .circleTheorem := by
  have calculationClaim :=
    atomClaim context .circleCalculation .circleTheoremCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        circleTheoremRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyCircleCalculation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    exact certifyPremiseFreeStep context .supplyCircleCalculation
      .circleCalculation (by decide) calculationClaim
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds circleTheoremRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .circleTheorem circleTheoremRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem circle_localization_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds circleLocalizationRoute))
    (ferromagnetic :
      context.framework.ferromagneticPairInteraction
        context.framework.latticeGasDescription)
    (circleAccumulation :
      context.framework.CircleAccumulationCalculation
        context.framework.latticeGasDescription)
    (intersection :
      context.framework.PositiveAxisCircleIntersectionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .circleLocalization := by
  have ferromagneticClaim :=
    atomClaim context .ferromagneticSetup .ferromagneticInteraction
      (by rfl) ferromagnetic
  have accumulationClaim :=
    atomClaim context .circleAccumulation
      .circleAccumulationCalculation (by rfl) circleAccumulation
  have intersectionClaim :=
    atomClaim context .circleIntersection .positiveAxisCircleIntersection
      (by rfl) intersection
  have stepsSound :
      argument.StepsSound context.interpretAtom
        circleLocalizationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFerromagneticSetup, .deriveCircleZeros,
        .supplyCircleAccumulation, .supplyCircleIntersection,
        .deriveCircleLocalization]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateFerromagneticSetup
        .ferromagneticSetup (by decide) ferromagneticClaim
    · apply certifyPremiseAwareStep context .deriveCircleZeros
        [.ferromagneticSetup, .circleCalculation] .circleZeros
          (by decide)
      intro premises
      have ferromagneticFromPremises := atomOfPremise context
        [.ferromagneticSetup, .circleCalculation] premises
          .ferromagneticSetup .ferromagneticInteraction
            (by simp) (by rfl)
      have circleFromPremises := atomOfPremise context
        [.ferromagneticSetup, .circleCalculation] premises
          .circleCalculation .circleTheoremCalculation
            (by simp) (by rfl)
      exact atomClaim context .circleZeros .allFiniteZerosOnCircle
        (by rfl)
        (context.framework.circle_theorem_retains_inhabited_unit_modulus_partition_roots
          context.framework.latticeGasDescription ferromagneticFromPremises circleFromPremises.1)
    · exact certifyPremiseFreeStep context .supplyCircleAccumulation
        .circleAccumulation (by decide) accumulationClaim
    · exact certifyPremiseFreeStep context .supplyCircleIntersection
        .circleIntersection (by decide) intersectionClaim
    · apply certifyPremiseAwareStep context .deriveCircleLocalization
        [.transitionLocalization, .ferromagneticSetup,
          .circleCalculation, .circleAccumulation, .circleIntersection]
          .circleLocalization (by decide)
      intro premises
      have localizationFromPremises := atomOfPremise context
        [.transitionLocalization, .ferromagneticSetup,
          .circleCalculation, .circleAccumulation, .circleIntersection]
          premises .transitionLocalization
            .transitionLocalizationCalculation (by simp) (by rfl)
      have ferromagneticFromPremises := atomOfPremise context
        [.transitionLocalization, .ferromagneticSetup,
          .circleCalculation, .circleAccumulation, .circleIntersection]
          premises .ferromagneticSetup .ferromagneticInteraction
            (by simp) (by rfl)
      have circleFromPremises := atomOfPremise context
        [.transitionLocalization, .ferromagneticSetup,
          .circleCalculation, .circleAccumulation, .circleIntersection]
          premises .circleCalculation .circleTheoremCalculation
            (by simp) (by rfl)
      have accumulationFromPremises := atomOfPremise context
        [.transitionLocalization, .ferromagneticSetup,
          .circleCalculation, .circleAccumulation, .circleIntersection]
          premises .circleAccumulation .circleAccumulationCalculation
            (by simp) (by rfl)
      have intersectionFromPremises := atomOfPremise context
        [.transitionLocalization, .ferromagneticSetup,
          .circleCalculation, .circleAccumulation, .circleIntersection]
          premises .circleIntersection .positiveAxisCircleIntersection
            (by simp) (by rfl)
      exact atomClaim context .circleLocalization
        .possibleTransitionLocalizedAtUnit (by rfl)
        (fun activity positive transition =>
          context.framework
            |>.circle_theorem_localizes_the_actual_gas_fugacity
              context.framework.latticeGasDescription
                ferromagneticFromPremises circleFromPremises.1
                  accumulationFromPremises intersectionFromPremises
                    localizationFromPremises activity positive transition)
  exact
    certifyRoute context .circleLocalization circleLocalizationRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem one_dimensional_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds oneDimensionalRoute))
    (ferromagnetic :
      context.framework.ferromagneticPairInteraction
        context.framework.oneDimensionalIsingDescription)
    (localization :
      context.framework.TransitionRequiresZeroAccumulation
        context.framework.oneDimensionalIsingDescription)
    (rootGap : context.framework.OneDimensionalRootGapCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oneDimensionalModel := by
  have ferromagneticClaim :=
    atomClaim context .oneDimensionalFerromagneticSetup
      .oneDimensionalFerromagneticInteraction (by rfl) ferromagnetic
  have localizationClaim :=
    atomClaim context .oneDimensionalTransitionLocalization
      .oneDimensionalTransitionLocalizationCalculation
        (by rfl) localization
  have calculationClaim :=
    atomClaim context .oneDimensionalCalculation
      .oneDimensionalRootGapCalculation (by rfl) rootGap
  have stepsSound :
      argument.StepsSound context.interpretAtom
        oneDimensionalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateOneDimensionalFerromagneticSetup,
        .deriveOneDimensionalCircleZeros,
        .supplyOneDimensionalTransitionLocalization,
        .supplyOneDimensionalCalculation,
        .deriveOneDimensionalConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context
        .stateOneDimensionalFerromagneticSetup
        .oneDimensionalFerromagneticSetup
          (by decide) ferromagneticClaim
    · apply certifyPremiseAwareStep context
        .deriveOneDimensionalCircleZeros
        [.circleCalculation, .oneDimensionalFerromagneticSetup]
          .oneDimensionalCircleZeros (by decide)
      intro premises
      have circleFromPremises := atomOfPremise context
        [.circleCalculation, .oneDimensionalFerromagneticSetup]
          premises .circleCalculation .circleTheoremCalculation
            (by simp) (by rfl)
      have ferromagneticFromPremises := atomOfPremise context
        [.circleCalculation, .oneDimensionalFerromagneticSetup]
          premises .oneDimensionalFerromagneticSetup
            .oneDimensionalFerromagneticInteraction (by simp) (by rfl)
      exact atomClaim context .oneDimensionalCircleZeros
        .oneDimensionalCircleZeros (by rfl)
        (context.framework.circle_theorem_retains_inhabited_unit_modulus_partition_roots
          context.framework.oneDimensionalIsingDescription ferromagneticFromPremises circleFromPremises.2)
    · exact certifyPremiseFreeStep context
        .supplyOneDimensionalTransitionLocalization
        .oneDimensionalTransitionLocalization
          (by decide) localizationClaim
    · exact certifyPremiseFreeStep context
        .supplyOneDimensionalCalculation .oneDimensionalCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context
        .deriveOneDimensionalConclusion
        [.oneDimensionalTransitionLocalization,
          .oneDimensionalCircleZeros, .oneDimensionalCalculation]
          .oneDimensionalConclusion (by decide)
      intro premises
      have localizationFromPremises := atomOfPremise context
        [.oneDimensionalTransitionLocalization,
          .oneDimensionalCircleZeros, .oneDimensionalCalculation]
          premises .oneDimensionalTransitionLocalization
            .oneDimensionalTransitionLocalizationCalculation
              (by simp) (by rfl)
      have circleZerosFromPremises := atomOfPremise context
        [.oneDimensionalTransitionLocalization,
          .oneDimensionalCircleZeros, .oneDimensionalCalculation]
          premises .oneDimensionalCircleZeros .oneDimensionalCircleZeros
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.oneDimensionalTransitionLocalization,
          .oneDimensionalCircleZeros, .oneDimensionalCalculation]
          premises .oneDimensionalCalculation
            .oneDimensionalRootGapCalculation (by simp) (by rfl)
      exact atomClaim context .oneDimensionalConclusion
        .oneDimensionalNoTransition (by rfl) (by
          have gap := LeeYangFramework.one_dimensional_exact_roots_give_gap_and_no_accumulation
            context.framework circleZerosFromPremises
              (calculationFromPremises circleZerosFromPremises)
          refine ⟨gap.1, ?_⟩
          intro activity positive transition
          exact
            gap.2 activity positive
              (localizationFromPremises activity positive transition))
  exact
    certifyRoute context .oneDimensionalModel oneDimensionalRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem two_dimensional_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds twoDimensionalRoute))
    (belowCritical :
      context.framework.belowCriticalTemperature
        context.framework.selectedTemperature)
    (calculation : context.framework.TwoDimensionalExactCalculation)
    (unitPositive :
      context.framework.positiveRealActivity
        context.framework.unitActivity) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .twoDimensionalModel := by
  have belowClaim :=
    atomClaim context .lowTemperatureSetup .belowCriticalTemperature
      (by rfl) belowCritical
  have calculationClaim :=
    atomClaim context .twoDimensionalCalculation
      .twoDimensionalExactCalculation (by rfl) calculation.2.2.1
  have microscopicClaim := atomClaim context .twoDimensionalMicroscopicSetup
    .twoDimensionalMicroscopicSetup (by rfl) calculation.1
  have convergenceClaim := atomClaim context .twoDimensionalMagnetizationLimit
    .twoDimensionalMagnetizationConvergence (by rfl) calculation.2.1
  have angularClaim := atomClaim context .twoDimensionalAngularCalculation
    .twoDimensionalAngularCalculation (by rfl) calculation.2.2.2.1
  have phaseBridgeClaim := atomClaim context .spontaneousDiscontinuityPhaseBridge
    .spontaneousDiscontinuityPhaseBridge (by rfl) calculation.2.2.2.2
  have unitClaim :=
    atomClaim context .unitPositive .unitActivityPositive
      (by rfl) unitPositive
  have stepsSound :
      argument.StepsSound context.interpretAtom
        twoDimensionalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateLowTemperatureSetup, .supplyTwoDimensionalCalculation,
        .stateTwoDimensionalMicroscopicSetup, .supplyTwoDimensionalMagnetizationLimit,
        .supplyTwoDimensionalAngularCalculation,
        .stateSpontaneousDiscontinuityPhaseBridge,
        .deriveTwoDimensionalResult, .stateUnitPositive,
        .deriveTwoDimensionalAccumulation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateLowTemperatureSetup
        .lowTemperatureSetup
          (by decide) belowClaim
    · exact certifyPremiseFreeStep context
        .supplyTwoDimensionalCalculation .twoDimensionalCalculation
          (by decide) calculationClaim
    · exact certifyPremiseFreeStep context .stateTwoDimensionalMicroscopicSetup
        .twoDimensionalMicroscopicSetup (by decide) microscopicClaim
    · exact certifyPremiseFreeStep context .supplyTwoDimensionalMagnetizationLimit
        .twoDimensionalMagnetizationLimit (by decide) convergenceClaim
    · exact certifyPremiseFreeStep context .supplyTwoDimensionalAngularCalculation
        .twoDimensionalAngularCalculation (by decide) angularClaim
    · exact certifyPremiseFreeStep context .stateSpontaneousDiscontinuityPhaseBridge
        .spontaneousDiscontinuityPhaseBridge (by decide) phaseBridgeClaim
    · apply certifyPremiseAwareStep context .deriveTwoDimensionalResult
        [.lowTemperatureSetup, .transitionDictionary,
          .twoDimensionalCalculation, .twoDimensionalMicroscopicSetup,
          .twoDimensionalMagnetizationLimit,
          .twoDimensionalAngularCalculation, .spontaneousDiscontinuityPhaseBridge] .twoDimensionalResult
            (by decide)
      intro premises
      have belowFromPremises := atomOfPremise context
        [.lowTemperatureSetup, .transitionDictionary,
          .twoDimensionalCalculation, .twoDimensionalMicroscopicSetup,
          .twoDimensionalMagnetizationLimit,
          .twoDimensionalAngularCalculation, .spontaneousDiscontinuityPhaseBridge] premises
          .lowTemperatureSetup .belowCriticalTemperature
            (by simp) (by rfl)
      have dictionaryFromPremises := atomOfPremise context
        [.lowTemperatureSetup, .transitionDictionary,
          .twoDimensionalCalculation, .twoDimensionalMicroscopicSetup,
          .twoDimensionalMagnetizationLimit,
          .twoDimensionalAngularCalculation, .spontaneousDiscontinuityPhaseBridge] premises
          .transitionDictionary .transitionCorrespondence
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.lowTemperatureSetup, .transitionDictionary,
          .twoDimensionalCalculation, .twoDimensionalMicroscopicSetup,
          .twoDimensionalMagnetizationLimit,
          .twoDimensionalAngularCalculation, .spontaneousDiscontinuityPhaseBridge] premises
          .twoDimensionalCalculation .twoDimensionalExactCalculation
            (by simp) (by rfl)
      have microscopicFromPremises := atomOfPremise context
        [.lowTemperatureSetup, .transitionDictionary, .twoDimensionalCalculation,
          .twoDimensionalMicroscopicSetup, .twoDimensionalMagnetizationLimit,
          .twoDimensionalAngularCalculation,
          .spontaneousDiscontinuityPhaseBridge] premises
        .twoDimensionalMicroscopicSetup .twoDimensionalMicroscopicSetup (by simp) (by rfl)
      have convergenceFromPremises := atomOfPremise context
        [.lowTemperatureSetup, .transitionDictionary, .twoDimensionalCalculation,
          .twoDimensionalMicroscopicSetup, .twoDimensionalMagnetizationLimit,
          .twoDimensionalAngularCalculation, .spontaneousDiscontinuityPhaseBridge] premises
        .twoDimensionalMagnetizationLimit .twoDimensionalMagnetizationConvergence (by simp) (by rfl)
      have angularFromPremises := atomOfPremise context
        [.lowTemperatureSetup, .transitionDictionary, .twoDimensionalCalculation,
          .twoDimensionalMicroscopicSetup, .twoDimensionalMagnetizationLimit,
          .twoDimensionalAngularCalculation,
          .spontaneousDiscontinuityPhaseBridge] premises
        .twoDimensionalAngularCalculation .twoDimensionalAngularCalculation (by simp) (by rfl)
      have phaseBridgeFromPremises := atomOfPremise context
        [.lowTemperatureSetup, .transitionDictionary, .twoDimensionalCalculation,
          .twoDimensionalMicroscopicSetup, .twoDimensionalMagnetizationLimit,
          .twoDimensionalAngularCalculation,
          .spontaneousDiscontinuityPhaseBridge] premises
        .spontaneousDiscontinuityPhaseBridge .spontaneousDiscontinuityPhaseBridge (by simp) (by rfl)
      exact atomClaim context .twoDimensionalResult
        .twoDimensionalTransitionAndDensityJump (by rfl)
        (context.framework
          |>.two_dimensional_exact_results_establish_transition_and_density_jump
            belowFromPremises dictionaryFromPremises
              ⟨microscopicFromPremises, convergenceFromPremises, calculationFromPremises,
                angularFromPremises, phaseBridgeFromPremises⟩)
    · exact certifyPremiseFreeStep context .stateUnitPositive
        .unitPositive (by decide) unitClaim
    · apply certifyPremiseAwareStep context
        .deriveTwoDimensionalAccumulation
        [.twoDimensionalResult, .transitionLocalization,
          .unitPositive]
          .twoDimensionalAccumulation (by decide)
      intro premises
      have resultFromPremises := atomOfPremise context
        [.twoDimensionalResult, .transitionLocalization,
          .unitPositive] premises .twoDimensionalResult
            .twoDimensionalTransitionAndDensityJump
              (by simp) (by rfl)
      have localizationFromPremises := atomOfPremise context
        [.twoDimensionalResult, .transitionLocalization,
          .unitPositive] premises .transitionLocalization
            .transitionLocalizationCalculation (by simp) (by rfl)
      have unitFromPremises := atomOfPremise context
        [.twoDimensionalResult, .transitionLocalization,
          .unitPositive] premises .unitPositive .unitActivityPositive
            (by simp) (by rfl)
      exact atomClaim context .twoDimensionalAccumulation
        .twoDimensionalZeroAccumulation (by rfl)
        (localizationFromPremises context.framework.unitActivity
          unitFromPremises resultFromPremises.2.2.1)
  exact
    certifyRoute context .twoDimensionalModel twoDimensionalRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem scope_route_is_semantically_realized
    (context : SemanticContext T)
    (assessment : context.framework.ScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scope := by
  have assessmentClaim :=
    atomClaim context .scopeAssessment .scopeAssessment
      (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScopeAssessment, .deriveScopeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .stateScopeAssessment
        .scopeAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .deriveScopeResult
        [.scopeAssessment] .scopeResult (by decide)
      intro premises
      have assessmentFromPremises := atomOfPremise context
        [.scopeAssessment] premises .scopeAssessment .scopeAssessment
          (by simp) (by rfl)
      exact atomClaim context .scopeResult .scopeConclusion
        (by rfl)
        (context.framework
          |>.scope_keeps_continuum_limit_and_unsolved_distribution_distinct
            assessmentFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .scope scopeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (setup :
      context.framework.FiniteVolumeSetup
        context.framework.latticeGasDescription)
    (formulaData :
      context.framework.FiniteGrandPartitionFormulaData
        context.framework.latticeGasDescription)
    (limitCalculation :
      context.framework.InfiniteVolumePressureCalculation
        context.framework.latticeGasDescription)
    (zeroFree :
      context.framework.positiveRealActivity context.analyticActivity ∧
        context.framework.contains
          context.zeroFreeRegion context.analyticActivity ∧
        context.framework.ZeroFreePositiveAxisRegion
          context.framework.latticeGasDescription context.zeroFreeRegion)
    (analyticityCalculation :
      context.framework.ZeroFreeAnalyticityCalculation
        context.framework.latticeGasDescription)
    (singlePhaseBridge :
      context.framework.AnalyticSinglePhaseBridge
        context.framework.latticeGasDescription)
    (selected :
      context.framework.positiveRealActivity context.transitionActivity ∧
        context.framework.phaseTransitionAt
          context.framework.latticeGasDescription context.transitionActivity)
    (transitionLocalization :
      context.framework.TransitionRequiresZeroAccumulation
        context.framework.latticeGasDescription)
    (singularityBridge :
      context.framework.ZeroAccumulationSingularityBridgeOnPositiveAxis
        context.framework.latticeGasDescription)
    (phaseBridge :
      context.framework.SingularityPhaseBoundaryBridge
        context.framework.latticeGasDescription)
    (discontinuity :
      context.framework.TransitionDiscontinuityCalculation
        context.framework.latticeGasDescription)
    (dictionaryCalculation :
      context.framework.IsingLatticeGasEquivalenceCalculation)
    (circleCalculation : context.framework.CircleTheoremForPaperModels)
    (ferromagnetic :
      context.framework.ferromagneticPairInteraction
        context.framework.latticeGasDescription)
    (circleAccumulation :
      context.framework.CircleAccumulationCalculation
        context.framework.latticeGasDescription)
    (intersection :
      context.framework.PositiveAxisCircleIntersectionCalculation)
    (oneDimensionalFerromagnetic :
      context.framework.ferromagneticPairInteraction
        context.framework.oneDimensionalIsingDescription)
    (oneDimensionalLocalization :
      context.framework.TransitionRequiresZeroAccumulation
        context.framework.oneDimensionalIsingDescription)
    (rootGap : context.framework.OneDimensionalRootGapCalculation)
    (belowCritical :
      context.framework.belowCriticalTemperature
        context.framework.selectedTemperature)
    (twoDimensionalCalculation :
      context.framework.TwoDimensionalExactCalculation)
    (unitPositive :
      context.framework.positiveRealActivity
        context.framework.unitActivity)
    (scopeAssessment : context.framework.ScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have thermodynamicCertificate :=
    thermodynamic_limit_route_is_semantically_realized
      context setup formulaData limitCalculation
  have analyticCertificate :=
    zero_free_analyticity_route_is_semantically_realized
      context zeroFree analyticityCalculation singlePhaseBridge
  have transitionCertificate :=
    transition_zeros_route_is_semantically_realized
      context selected transitionLocalization singularityBridge
        phaseBridge discontinuity
  have dictionaryCertificate :=
    model_dictionary_route_is_semantically_realized
      context dictionaryCalculation
  have circleCertificate :=
    circle_theorem_route_is_semantically_realized
      context circleCalculation
  have circleDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds circleLocalizationRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.transitionZeros, .circleTheorem]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact transitionCertificate
    · exact circleCertificate
  have circleLocalizationCertificate :=
    circle_localization_route_is_semantically_realized
      context circleDependencies ferromagnetic circleAccumulation
        intersection
  have oneDimensionalDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds oneDimensionalRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.circleTheorem]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact circleCertificate
  have oneDimensionalCertificate :=
    one_dimensional_route_is_semantically_realized
      context oneDimensionalDependencies oneDimensionalFerromagnetic
        oneDimensionalLocalization rootGap
  have twoDimensionalDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds twoDimensionalRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.modelDictionary, .transitionZeros]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact dictionaryCertificate
    · exact transitionCertificate
  have twoDimensionalCertificate :=
    two_dimensional_route_is_semantically_realized
      context twoDimensionalDependencies belowCritical
        twoDimensionalCalculation unitPositive
  have scopeCertificate :=
    scope_route_is_semantically_realized context scopeAssessment
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.thermodynamicLimit, .zeroFreeAnalyticity, .transitionZeros,
      .modelDictionary, .circleTheorem, .circleLocalization,
      .oneDimensionalModel, .twoDimensionalModel, .scope]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact thermodynamicCertificate
  · exact analyticCertificate
  · exact transitionCertificate
  · exact dictionaryCertificate
  · exact circleCertificate
  · exact circleLocalizationCertificate
  · exact oneDimensionalCertificate
  · exact twoDimensionalCertificate
  · exact scopeCertificate

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.LeeYang1952
