import PhysicsLogic.Papers.Casimir1945
import PhysicsLogic.Papers.Casimir1945.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Casimir 1945

Every source-map atom receives proposition-valued paper-local semantics and
every declared route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Casimir1945

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : CasimirTypes) where
  analysis : MicroscopicReversibilityAnalysis T

namespace SemanticContext

variable {T : CasimirTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .fluctuationStatisticsSetup =>
      context.analysis.FluctuationStatisticsSetup
  | .fluctuationStatisticsCalculation =>
      context.analysis.FluctuationStatisticsCalculation
  | .fluctuationStatisticsResult =>
      context.analysis.FluctuationStatisticsResult
  | .selectedParityCalculation =>
      context.analysis.SelectedParityCalculation
  | .correlationReversalConditions =>
      context.analysis.CorrelationReversalConditions
  | .correlationReversalSetup =>
      context.analysis.CorrelationReversalSetup
  | .correlationParityCalculation =>
      context.analysis.CorrelationParityCalculation
  | .correlationReversalResult =>
      context.analysis.CorrelationReversalResult
  | .regressionScopeSetup =>
      context.analysis.RegressionScopeSetup
  | .regressionHypothesis =>
      context.analysis.RegressionHypothesis
  | .regressionIndependenceAssessment =>
      context.analysis.RegressionIndependenceAssessment
  | .regressionScopeResult =>
      context.analysis.RegressionScopeResult
  | .sharedZeroFieldSetup =>
      context.analysis.SharedSetupAt context.analysis.zeroField
  | .sharedMagneticFieldSetup =>
      context.analysis.SharedSetupAt context.analysis.magneticField
  | .sharedZeroCoefficientCalculation =>
      context.analysis.SharedCoefficientCalculationAt
        context.analysis.zeroField
  | .sharedMagneticCoefficientCalculation =>
      context.analysis.SharedCoefficientCalculationAt
        context.analysis.magneticField
  | .generalReciprocityResult =>
      context.analysis.GeneralReciprocityResult
  | .selectedEqualParityReciprocity =>
      context.analysis.kineticCoefficient
          context.analysis.selectedEvenVariable₁
          context.analysis.selectedEvenVariable₂
          context.analysis.magneticField =
        context.analysis.kineticCoefficient
          context.analysis.selectedEvenVariable₂
          context.analysis.selectedEvenVariable₁
          (context.analysis.reverseField context.analysis.magneticField)
  | .selectedOppositeParityAntisymmetry =>
      context.analysis.kineticCoefficient
          context.analysis.selectedEvenVariable₁
          context.analysis.selectedOddVariable
          context.analysis.magneticField =
        -context.analysis.kineticCoefficient
          context.analysis.selectedOddVariable
          context.analysis.selectedEvenVariable₁
          (context.analysis.reverseField context.analysis.magneticField)
  | .thermomolecularSetup =>
      context.analysis.ThermomolecularSetup
  | .thermomolecularCalculation =>
      context.analysis.ThermomolecularCalculation
  | .pseudoThermostaticAssessment =>
      context.analysis.PseudoThermostaticAssessment
  | .thermomolecularResult =>
      context.analysis.ThermomolecularResult
  | .heatCurrentRepresentationSetup =>
      context.analysis.HeatCurrentRepresentationSetup
  | .divergenceEquivalenceBridge =>
      context.analysis.DivergenceEquivalenceBridge
  | .heatCurrentAmbiguityCalculation =>
      context.analysis.HeatCurrentAmbiguityCalculation
  | .heatCurrentConvention =>
      context.analysis.conventionVanishesInVacuumAndIgnoresShape
        context.analysis.vacuumAndShapeConvention
  | .heatCurrentConventionCalculation =>
      context.analysis.HeatCurrentConventionCalculation
  | .heatCurrentRepresentationResult =>
      context.analysis.HeatCurrentRepresentationResult
  | .electricalFourPoleSetup =>
      context.analysis.ElectricalFourPoleSetup
  | .selectedFourPoleCalculation =>
      context.analysis.SelectedFourPoleCalculation
  | .everyFourPoleReciprocal =>
      context.analysis.everyFourPoleReciprocal
        context.analysis.electricConduction
  | .oneFourPoleInsufficient =>
      ¬context.analysis.oneFourPoleSufficesForTensorSymmetry
        context.analysis.selectedFourPole
  | .allFourPoleTensorCalculation =>
      context.analysis.AllFourPoleTensorCalculation
  | .zeroFieldReversalInvariant =>
      context.analysis.reverseField context.analysis.zeroField =
        context.analysis.zeroField
  | .magneticResistanceRelation =>
      context.analysis.FieldReversedResistanceRelationAt
        context.analysis.magneticField
  | .magneticResistanceCalculation =>
      context.analysis.MagneticResistanceCalculation
  | .electricalFourPoleResult =>
      context.analysis.ElectricalFourPoleResult

def interpretFormula
    (context : SemanticContext T) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims
    (context : SemanticContext T) : List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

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

theorem fluctuation_statistics_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.analysis.FluctuationStatisticsSetup)
    (calculation :
      context.analysis.FluctuationStatisticsCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fluctuationStatistics := by
  have setupClaim :=
    atomClaim context .statisticsSetup
      .fluctuationStatisticsSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .statisticsCalculation
      .fluctuationStatisticsCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom statisticsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateStatisticsSetup, .supplyStatisticsCalculation,
        .deriveStatisticsResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateStatisticsSetup
        .statisticsSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyStatisticsCalculation
        .statisticsCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveStatisticsResult
        [.statisticsSetup, .statisticsCalculation]
        .statisticsResult (by decide)
      intro premises
      have selectedSetup := atomOfPremise context
        [.statisticsSetup, .statisticsCalculation]
        premises .statisticsSetup .fluctuationStatisticsSetup
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.statisticsSetup, .statisticsCalculation]
        premises .statisticsCalculation .fluctuationStatisticsCalculation
          (by simp) (by rfl)
      exact atomClaim context .statisticsResult
        .fluctuationStatisticsResult (by rfl)
        (context.analysis
          |>.quadratic_entropy_gives_gaussian_conjugate_fluctuation_statistics
            selectedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds statisticsRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .fluctuationStatistics statisticsRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem correlation_parity_route_is_semantically_realized
    (context : SemanticContext T)
    (statisticsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .fluctuationStatistics)
    (parity : context.analysis.SelectedParityCalculation)
    (conditions : context.analysis.CorrelationReversalConditions)
    (calculation : context.analysis.CorrelationParityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .correlationParity := by
  have parityClaim :=
    atomClaim context .parityCalculation
      .selectedParityCalculation (by rfl) parity
  have conditionsClaim :=
    atomClaim context .correlationConditions
      .correlationReversalConditions (by rfl) conditions
  have calculationClaim :=
    atomClaim context .correlationCalculation
      .correlationParityCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom correlationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyParityCalculation, .stateCorrelationConditions,
        .stateCorrelationSetup, .supplyCorrelationCalculation,
        .deriveCorrelationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyParityCalculation
        .parityCalculation (by decide) parityClaim
    · exact certifyPremiseFreeStep context .stateCorrelationConditions
        .correlationConditions (by decide) conditionsClaim
    · apply certifyPremiseAwareStep context .stateCorrelationSetup
        [.statisticsResult, .parityCalculation, .correlationConditions]
        .correlationSetup (by decide)
      intro premises
      have selectedStatistics := atomOfPremise context
        [.statisticsResult, .parityCalculation, .correlationConditions]
        premises .statisticsResult .fluctuationStatisticsResult
          (by simp) (by rfl)
      have selectedParity := atomOfPremise context
        [.statisticsResult, .parityCalculation, .correlationConditions]
        premises .parityCalculation .selectedParityCalculation
          (by simp) (by rfl)
      have selectedConditions := atomOfPremise context
        [.statisticsResult, .parityCalculation, .correlationConditions]
        premises .correlationConditions .correlationReversalConditions
          (by simp) (by rfl)
      exact atomClaim context .correlationSetup
        .correlationReversalSetup (by rfl)
        (context.analysis
          |>.statistics_parity_and_reversal_conditions_make_correlation_setup
            selectedStatistics selectedParity selectedConditions)
    · exact certifyPremiseFreeStep context .supplyCorrelationCalculation
        .correlationCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveCorrelationResult
        [.correlationSetup, .correlationCalculation]
        .correlationResult (by decide)
      intro premises
      have selectedSetup := atomOfPremise context
        [.correlationSetup, .correlationCalculation]
        premises .correlationSetup .correlationReversalSetup
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.correlationSetup, .correlationCalculation]
        premises .correlationCalculation .correlationParityCalculation
          (by simp) (by rfl)
      exact atomClaim context .correlationResult
        .correlationReversalResult (by rfl)
        (context.analysis
          |>.microscopic_reversal_distinguishes_equal_and_opposite_parity_correlations
            selectedSetup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds correlationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.fluctuationStatistics]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact statisticsCertificate
  exact certifyRoute context .correlationParity correlationRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem regression_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.analysis.RegressionScopeSetup)
    (regression : context.analysis.RegressionHypothesis)
    (assessment : context.analysis.RegressionIndependenceAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .regressionScope := by
  have setupClaim :=
    atomClaim context .regressionSetup
      .regressionScopeSetup (by rfl) setup
  have regressionClaim :=
    atomClaim context .regressionHypothesis
      .regressionHypothesis (by rfl) regression
  have assessmentClaim :=
    atomClaim context .regressionAssessment
      .regressionIndependenceAssessment (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom regressionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateRegressionSetup, .stateRegressionHypothesis,
        .stateRegressionAssessment, .deriveRegressionResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateRegressionSetup
        .regressionSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateRegressionHypothesis
        .regressionHypothesis (by decide) regressionClaim
    · exact certifyPremiseFreeStep context .stateRegressionAssessment
        .regressionAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .deriveRegressionResult
        [.regressionSetup, .regressionHypothesis, .regressionAssessment]
        .regressionResult (by decide)
      intro premises
      have selectedSetup := atomOfPremise context
        [.regressionSetup, .regressionHypothesis, .regressionAssessment]
        premises .regressionSetup .regressionScopeSetup
          (by simp) (by rfl)
      have selectedRegression := atomOfPremise context
        [.regressionSetup, .regressionHypothesis, .regressionAssessment]
        premises .regressionHypothesis .regressionHypothesis
          (by simp) (by rfl)
      have selectedAssessment := atomOfPremise context
        [.regressionSetup, .regressionHypothesis, .regressionAssessment]
        premises .regressionAssessment .regressionIndependenceAssessment
          (by simp) (by rfl)
      exact atomClaim context .regressionResult .regressionScopeResult
        (by rfl)
        (context.analysis
          |>.fluctuation_regression_is_a_separate_intermediate_time_hypothesis
            selectedSetup selectedRegression selectedAssessment)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds regressionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .regressionScope regressionRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem reciprocal_transport_route_is_semantically_realized
    (context : SemanticContext T)
    (statisticsCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .fluctuationStatistics)
    (correlationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .correlationParity)
    (regressionCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .regressionScope)
    (zeroSetup :
      context.analysis.SharedSetupAt context.analysis.zeroField)
    (magneticSetup :
      context.analysis.SharedSetupAt context.analysis.magneticField)
    (zeroCoefficient :
      context.analysis.SharedCoefficientCalculationAt
        context.analysis.zeroField)
    (magneticCoefficient :
      context.analysis.SharedCoefficientCalculationAt
        context.analysis.magneticField) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .reciprocalTransport := by
  have zeroSetupClaim :=
    atomClaim context .zeroSetup .sharedZeroFieldSetup (by rfl) zeroSetup
  have magneticSetupClaim :=
    atomClaim context .magneticSetup .sharedMagneticFieldSetup
      (by rfl) magneticSetup
  have zeroCoefficientClaim :=
    atomClaim context .zeroCoefficient
      .sharedZeroCoefficientCalculation (by rfl) zeroCoefficient
  have magneticCoefficientClaim :=
    atomClaim context .magneticCoefficient
      .sharedMagneticCoefficientCalculation (by rfl) magneticCoefficient
  have stepsSound :
      argument.StepsSound context.interpretAtom reciprocalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateZeroSetup, .stateMagneticSetup, .supplyZeroCoefficient,
        .supplyMagneticCoefficient, .deriveGeneralReciprocity,
        .deriveEqualParityReciprocity,
        .deriveOppositeParityAntisymmetry]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateZeroSetup
        .zeroSetup (by decide) zeroSetupClaim
    · exact certifyPremiseFreeStep context .stateMagneticSetup
        .magneticSetup (by decide) magneticSetupClaim
    · exact certifyPremiseFreeStep context .supplyZeroCoefficient
        .zeroCoefficient (by decide) zeroCoefficientClaim
    · exact certifyPremiseFreeStep context .supplyMagneticCoefficient
        .magneticCoefficient (by decide) magneticCoefficientClaim
    · apply certifyPremiseAwareStep context .deriveGeneralReciprocity
        [.correlationResult, .regressionResult, .zeroSetup,
          .magneticSetup, .zeroCoefficient, .magneticCoefficient]
        .generalReciprocity (by decide)
      intro premises
      have selectedCorrelation := atomOfPremise context
        [.correlationResult, .regressionResult, .zeroSetup,
          .magneticSetup, .zeroCoefficient, .magneticCoefficient]
        premises .correlationResult .correlationReversalResult
          (by simp) (by rfl)
      have selectedRegression := atomOfPremise context
        [.correlationResult, .regressionResult, .zeroSetup,
          .magneticSetup, .zeroCoefficient, .magneticCoefficient]
        premises .regressionResult .regressionScopeResult
          (by simp) (by rfl)
      have selectedZeroSetup := atomOfPremise context
        [.correlationResult, .regressionResult, .zeroSetup,
          .magneticSetup, .zeroCoefficient, .magneticCoefficient]
        premises .zeroSetup .sharedZeroFieldSetup (by simp) (by rfl)
      have selectedMagneticSetup := atomOfPremise context
        [.correlationResult, .regressionResult, .zeroSetup,
          .magneticSetup, .zeroCoefficient, .magneticCoefficient]
        premises .magneticSetup .sharedMagneticFieldSetup
          (by simp) (by rfl)
      have selectedZeroCoefficient := atomOfPremise context
        [.correlationResult, .regressionResult, .zeroSetup,
          .magneticSetup, .zeroCoefficient, .magneticCoefficient]
        premises .zeroCoefficient .sharedZeroCoefficientCalculation
          (by simp) (by rfl)
      have selectedMagneticCoefficient := atomOfPremise context
        [.correlationResult, .regressionResult, .zeroSetup,
          .magneticSetup, .zeroCoefficient, .magneticCoefficient]
        premises .magneticCoefficient .sharedMagneticCoefficientCalculation
          (by simp) (by rfl)
      exact atomClaim context .generalReciprocity
        .generalReciprocityResult (by rfl)
        (context.analysis
          |>.casimir_general_reciprocity_from_paper_routes
            selectedCorrelation selectedRegression selectedZeroSetup
              selectedMagneticSetup selectedZeroCoefficient
                selectedMagneticCoefficient)
    · apply certifyPremiseAwareStep context .deriveEqualParityReciprocity
        [.generalReciprocity, .correlationResult]
        .equalParityReciprocity (by decide)
      intro premises
      have selectedGeneral := atomOfPremise context
        [.generalReciprocity, .correlationResult]
        premises .generalReciprocity .generalReciprocityResult
          (by simp) (by rfl)
      have selectedCorrelation := atomOfPremise context
        [.generalReciprocity, .correlationResult]
        premises .correlationResult .correlationReversalResult
          (by simp) (by rfl)
      exact atomClaim context .equalParityReciprocity
        .selectedEqualParityReciprocity (by rfl)
        (context.analysis
          |>.selected_equal_parity_pair_is_reciprocal_under_field_reversal
            selectedGeneral selectedCorrelation.1)
    · apply certifyPremiseAwareStep context
        .deriveOppositeParityAntisymmetry
        [.generalReciprocity, .correlationResult]
        .oppositeParityAntisymmetry (by decide)
      intro premises
      have selectedGeneral := atomOfPremise context
        [.generalReciprocity, .correlationResult]
        premises .generalReciprocity .generalReciprocityResult
          (by simp) (by rfl)
      have selectedCorrelation := atomOfPremise context
        [.generalReciprocity, .correlationResult]
        premises .correlationResult .correlationReversalResult
          (by simp) (by rfl)
      exact atomClaim context .oppositeParityAntisymmetry
        .selectedOppositeParityAntisymmetry (by rfl)
        (context.analysis
          |>.selected_opposite_parity_pair_is_antisymmetric_under_field_reversal
            selectedGeneral selectedCorrelation.1)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds reciprocalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.correlationParity, .regressionScope, .fluctuationStatistics]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact correlationCertificate
    · exact regressionCertificate
    · exact statisticsCertificate
  exact certifyRoute context .reciprocalTransport reciprocalRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem reciprocal_result_retains_selected_equation_eighteen_formula_package
    (context : SemanticContext T)
    (statisticsSetup :
      context.analysis.FluctuationStatisticsSetup)
    (statisticsCalculation :
      context.analysis.FluctuationStatisticsCalculation)
    (parity : context.analysis.SelectedParityCalculation)
    (correlationConditions :
      context.analysis.CorrelationReversalConditions)
    (correlationCalculation :
      context.analysis.CorrelationParityCalculation)
    (regressionSetup : context.analysis.RegressionScopeSetup)
    (regression : context.analysis.RegressionHypothesis)
    (regressionAssessment :
      context.analysis.RegressionIndependenceAssessment)
    (zeroSetup :
      context.analysis.SharedSetupAt context.analysis.zeroField)
    (magneticSetup :
      context.analysis.SharedSetupAt context.analysis.magneticField)
    (zeroCoefficient :
      context.analysis.SharedCoefficientCalculationAt
        context.analysis.zeroField)
    (magneticCoefficient :
      context.analysis.SharedCoefficientCalculationAt
        context.analysis.magneticField) :
    context.analysis.SelectedEquationEighteenFormulaPackage := by
  have statisticsResult :=
    context.analysis
      |>.quadratic_entropy_gives_gaussian_conjugate_fluctuation_statistics
        statisticsSetup statisticsCalculation
  have correlationSetup :=
    context.analysis
      |>.statistics_parity_and_reversal_conditions_make_correlation_setup
        statisticsResult parity correlationConditions
  have correlationResult :=
    context.analysis
      |>.microscopic_reversal_distinguishes_equal_and_opposite_parity_correlations
        correlationSetup correlationCalculation
  have regressionResult :=
    context.analysis
      |>.fluctuation_regression_is_a_separate_intermediate_time_hypothesis
        regressionSetup regression regressionAssessment
  exact
    context.analysis.selected_equation_eighteen_formulas_are_retained
      (context.analysis
        |>.casimir_general_reciprocity_from_paper_routes
          correlationResult regressionResult zeroSetup magneticSetup
            zeroCoefficient magneticCoefficient)

theorem thermomolecular_pressure_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.analysis.ThermomolecularSetup)
    (calculation : context.analysis.ThermomolecularCalculation)
    (assessment : context.analysis.PseudoThermostaticAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thermomolecularPressure := by
  have setupClaim :=
    atomClaim context .thermomolecularSetup
      .thermomolecularSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .thermomolecularCalculation
      .thermomolecularCalculation (by rfl) calculation
  have assessmentClaim :=
    atomClaim context .pseudoThermostaticAssessment
      .pseudoThermostaticAssessment (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom
        thermomolecularRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateThermomolecularSetup, .supplyThermomolecularCalculation,
        .statePseudoThermostaticAssessment,
        .deriveThermomolecularResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateThermomolecularSetup
        .thermomolecularSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context
        .supplyThermomolecularCalculation
        .thermomolecularCalculation (by decide) calculationClaim
    · exact certifyPremiseFreeStep context
        .statePseudoThermostaticAssessment
        .pseudoThermostaticAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .deriveThermomolecularResult
        [.thermomolecularSetup, .thermomolecularCalculation,
          .pseudoThermostaticAssessment]
        .thermomolecularResult (by decide)
      intro premises
      have selectedSetup := atomOfPremise context
        [.thermomolecularSetup, .thermomolecularCalculation,
          .pseudoThermostaticAssessment]
        premises .thermomolecularSetup .thermomolecularSetup
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.thermomolecularSetup, .thermomolecularCalculation,
          .pseudoThermostaticAssessment]
        premises .thermomolecularCalculation .thermomolecularCalculation
          (by simp) (by rfl)
      have selectedAssessment := atomOfPremise context
        [.thermomolecularSetup, .thermomolecularCalculation,
          .pseudoThermostaticAssessment]
        premises .pseudoThermostaticAssessment .pseudoThermostaticAssessment
          (by simp) (by rfl)
      exact atomClaim context .thermomolecularResult
        .thermomolecularResult (by rfl)
        (context.analysis
          |>.reciprocal_transport_explains_but_does_not_thermodynamically_justify_pseudostatic_reasoning
            selectedSetup selectedCalculation selectedAssessment)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds thermomolecularRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .thermomolecularPressure thermomolecularRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem heat_current_representation_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.analysis.HeatCurrentRepresentationSetup)
    (bridge : context.analysis.DivergenceEquivalenceBridge)
    (ambiguity : context.analysis.HeatCurrentAmbiguityCalculation)
    (convention :
      context.analysis.conventionVanishesInVacuumAndIgnoresShape
        context.analysis.vacuumAndShapeConvention)
    (selection : context.analysis.HeatCurrentConventionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .heatCurrentRepresentation := by
  have setupClaim :=
    atomClaim context .heatCurrentSetup
      .heatCurrentRepresentationSetup (by rfl) setup
  have bridgeClaim :=
    atomClaim context .divergenceBridge
      .divergenceEquivalenceBridge (by rfl) bridge
  have ambiguityClaim :=
    atomClaim context .heatAmbiguityCalculation
      .heatCurrentAmbiguityCalculation (by rfl) ambiguity
  have conventionClaim :=
    atomClaim context .heatConvention
      .heatCurrentConvention (by rfl) convention
  have selectionClaim :=
    atomClaim context .heatConventionCalculation
      .heatCurrentConventionCalculation (by rfl) selection
  have stepsSound :
      argument.StepsSound context.interpretAtom heatCurrentRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateHeatCurrentSetup, .stateDivergenceBridge,
        .supplyHeatAmbiguityCalculation, .stateHeatConvention,
        .supplyHeatConventionCalculation, .deriveHeatCurrentResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateHeatCurrentSetup
        .heatCurrentSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .stateDivergenceBridge
        .divergenceBridge (by decide) bridgeClaim
    · exact certifyPremiseFreeStep context .supplyHeatAmbiguityCalculation
        .heatAmbiguityCalculation (by decide) ambiguityClaim
    · exact certifyPremiseFreeStep context .stateHeatConvention
        .heatConvention (by decide) conventionClaim
    · exact certifyPremiseFreeStep context
        .supplyHeatConventionCalculation
        .heatConventionCalculation (by decide) selectionClaim
    · apply certifyPremiseAwareStep context .deriveHeatCurrentResult
        [.heatCurrentSetup, .divergenceBridge,
          .heatAmbiguityCalculation, .heatConvention,
          .heatConventionCalculation]
        .heatCurrentResult (by decide)
      intro premises
      have selectedSetup := atomOfPremise context
        [.heatCurrentSetup, .divergenceBridge,
          .heatAmbiguityCalculation, .heatConvention,
          .heatConventionCalculation]
        premises .heatCurrentSetup .heatCurrentRepresentationSetup
          (by simp) (by rfl)
      have selectedBridge := atomOfPremise context
        [.heatCurrentSetup, .divergenceBridge,
          .heatAmbiguityCalculation, .heatConvention,
          .heatConventionCalculation]
        premises .divergenceBridge .divergenceEquivalenceBridge
          (by simp) (by rfl)
      have selectedAmbiguity := atomOfPremise context
        [.heatCurrentSetup, .divergenceBridge,
          .heatAmbiguityCalculation, .heatConvention,
          .heatConventionCalculation]
        premises .heatAmbiguityCalculation .heatCurrentAmbiguityCalculation
          (by simp) (by rfl)
      have selectedConvention := atomOfPremise context
        [.heatCurrentSetup, .divergenceBridge,
          .heatAmbiguityCalculation, .heatConvention,
          .heatConventionCalculation]
        premises .heatConvention .heatCurrentConvention
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.heatCurrentSetup, .divergenceBridge,
          .heatAmbiguityCalculation, .heatConvention,
          .heatConventionCalculation]
        premises .heatConventionCalculation .heatCurrentConventionCalculation
          (by simp) (by rfl)
      exact atomClaim context .heatCurrentResult
        .heatCurrentRepresentationResult (by rfl)
        (context.analysis
          |>.heat_current_symmetry_requires_a_representative_convention
            selectedSetup selectedBridge selectedAmbiguity
              selectedConvention selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds heatCurrentRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .heatCurrentRepresentation heatCurrentRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem electrical_four_poles_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.analysis.ElectricalFourPoleSetup)
    (selected : context.analysis.SelectedFourPoleCalculation)
    (allFourPoles :
      context.analysis.everyFourPoleReciprocal
        context.analysis.electricConduction)
    (oneInsufficient :
      ¬context.analysis.oneFourPoleSufficesForTensorSymmetry
        context.analysis.selectedFourPole)
    (tensor : context.analysis.AllFourPoleTensorCalculation)
    (zeroInvariant :
      context.analysis.reverseField context.analysis.zeroField =
        context.analysis.zeroField)
    (magneticRelation :
      context.analysis.FieldReversedResistanceRelationAt
        context.analysis.magneticField)
    (magnetic : context.analysis.MagneticResistanceCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .electricalFourPoles := by
  have setupClaim :=
    atomClaim context .electricalSetup
      .electricalFourPoleSetup (by rfl) setup
  have selectedClaim :=
    atomClaim context .selectedFourPoleCalculation
      .selectedFourPoleCalculation (by rfl) selected
  have allClaim :=
    atomClaim context .allFourPoles
      .everyFourPoleReciprocal (by rfl) allFourPoles
  have oneClaim :=
    atomClaim context .oneFourPoleInsufficient
      .oneFourPoleInsufficient (by rfl) oneInsufficient
  have tensorClaim :=
    atomClaim context .tensorCalculation
      .allFourPoleTensorCalculation (by rfl) tensor
  have zeroClaim :=
    atomClaim context .zeroFieldInvariant
      .zeroFieldReversalInvariant (by rfl) zeroInvariant
  have relationClaim :=
    atomClaim context .magneticRelation
      .magneticResistanceRelation (by rfl) magneticRelation
  have magneticClaim :=
    atomClaim context .magneticCalculation
      .magneticResistanceCalculation (by rfl) magnetic
  have stepsSound :
      argument.StepsSound context.interpretAtom electricalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateElectricalSetup, .supplySelectedFourPoleCalculation,
        .stateAllFourPoles, .stateOneFourPoleInsufficient,
        .supplyTensorCalculation, .stateZeroFieldInvariant,
        .stateMagneticRelation, .supplyMagneticCalculation,
        .deriveElectricalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateElectricalSetup
        .electricalSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context
        .supplySelectedFourPoleCalculation
        .selectedFourPoleCalculation (by decide) selectedClaim
    · exact certifyPremiseFreeStep context .stateAllFourPoles
        .allFourPoles (by decide) allClaim
    · exact certifyPremiseFreeStep context .stateOneFourPoleInsufficient
        .oneFourPoleInsufficient (by decide) oneClaim
    · exact certifyPremiseFreeStep context .supplyTensorCalculation
        .tensorCalculation (by decide) tensorClaim
    · exact certifyPremiseFreeStep context .stateZeroFieldInvariant
        .zeroFieldInvariant (by decide) zeroClaim
    · exact certifyPremiseFreeStep context .stateMagneticRelation
        .magneticRelation (by decide) relationClaim
    · exact certifyPremiseFreeStep context .supplyMagneticCalculation
        .magneticCalculation (by decide) magneticClaim
    · apply certifyPremiseAwareStep context .deriveElectricalResult
        [.electricalSetup, .selectedFourPoleCalculation, .allFourPoles,
          .oneFourPoleInsufficient, .tensorCalculation,
          .zeroFieldInvariant, .magneticRelation, .magneticCalculation]
        .electricalResult (by decide)
      intro premises
      have selectedSetup := atomOfPremise context
        [.electricalSetup, .selectedFourPoleCalculation, .allFourPoles,
          .oneFourPoleInsufficient, .tensorCalculation,
          .zeroFieldInvariant, .magneticRelation, .magneticCalculation]
        premises .electricalSetup .electricalFourPoleSetup
          (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.electricalSetup, .selectedFourPoleCalculation, .allFourPoles,
          .oneFourPoleInsufficient, .tensorCalculation,
          .zeroFieldInvariant, .magneticRelation, .magneticCalculation]
        premises .selectedFourPoleCalculation .selectedFourPoleCalculation
          (by simp) (by rfl)
      have selectedAllFourPoles := atomOfPremise context
        [.electricalSetup, .selectedFourPoleCalculation, .allFourPoles,
          .oneFourPoleInsufficient, .tensorCalculation,
          .zeroFieldInvariant, .magneticRelation, .magneticCalculation]
        premises .allFourPoles .everyFourPoleReciprocal
          (by simp) (by rfl)
      have selectedOneInsufficient := atomOfPremise context
        [.electricalSetup, .selectedFourPoleCalculation, .allFourPoles,
          .oneFourPoleInsufficient, .tensorCalculation,
          .zeroFieldInvariant, .magneticRelation, .magneticCalculation]
        premises .oneFourPoleInsufficient .oneFourPoleInsufficient
          (by simp) (by rfl)
      have selectedTensor := atomOfPremise context
        [.electricalSetup, .selectedFourPoleCalculation, .allFourPoles,
          .oneFourPoleInsufficient, .tensorCalculation,
          .zeroFieldInvariant, .magneticRelation, .magneticCalculation]
        premises .tensorCalculation .allFourPoleTensorCalculation
          (by simp) (by rfl)
      have selectedZeroInvariant := atomOfPremise context
        [.electricalSetup, .selectedFourPoleCalculation, .allFourPoles,
          .oneFourPoleInsufficient, .tensorCalculation,
          .zeroFieldInvariant, .magneticRelation, .magneticCalculation]
        premises .zeroFieldInvariant .zeroFieldReversalInvariant
          (by simp) (by rfl)
      have selectedMagneticRelation := atomOfPremise context
        [.electricalSetup, .selectedFourPoleCalculation, .allFourPoles,
          .oneFourPoleInsufficient, .tensorCalculation,
          .zeroFieldInvariant, .magneticRelation, .magneticCalculation]
        premises .magneticRelation .magneticResistanceRelation
          (by simp) (by rfl)
      have selectedMagnetic := atomOfPremise context
        [.electricalSetup, .selectedFourPoleCalculation, .allFourPoles,
          .oneFourPoleInsufficient, .tensorCalculation,
          .zeroFieldInvariant, .magneticRelation, .magneticCalculation]
        premises .magneticCalculation .magneticResistanceCalculation
          (by simp) (by rfl)
      exact atomClaim context .electricalResult .electricalFourPoleResult
        (by rfl)
        (context.analysis
          |>.all_four_poles_and_field_reversal_give_resistance_and_hall_parities
            selectedSetup selectedCalculation selectedAllFourPoles
              selectedOneInsufficient selectedTensor selectedZeroInvariant
                selectedMagneticRelation selectedMagnetic)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds electricalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .electricalFourPoles electricalRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (statisticsSetup : context.analysis.FluctuationStatisticsSetup)
    (statisticsCalculation :
      context.analysis.FluctuationStatisticsCalculation)
    (parity : context.analysis.SelectedParityCalculation)
    (correlationConditions :
      context.analysis.CorrelationReversalConditions)
    (correlationCalculation :
      context.analysis.CorrelationParityCalculation)
    (regressionSetup : context.analysis.RegressionScopeSetup)
    (regression : context.analysis.RegressionHypothesis)
    (regressionAssessment :
      context.analysis.RegressionIndependenceAssessment)
    (zeroSetup :
      context.analysis.SharedSetupAt context.analysis.zeroField)
    (magneticSetup :
      context.analysis.SharedSetupAt context.analysis.magneticField)
    (zeroCoefficient :
      context.analysis.SharedCoefficientCalculationAt
        context.analysis.zeroField)
    (magneticCoefficient :
      context.analysis.SharedCoefficientCalculationAt
        context.analysis.magneticField)
    (thermomolecularSetup : context.analysis.ThermomolecularSetup)
    (thermomolecularCalculation :
      context.analysis.ThermomolecularCalculation)
    (pseudoThermostaticAssessment :
      context.analysis.PseudoThermostaticAssessment)
    (heatCurrentSetup :
      context.analysis.HeatCurrentRepresentationSetup)
    (divergenceBridge : context.analysis.DivergenceEquivalenceBridge)
    (heatAmbiguity :
      context.analysis.HeatCurrentAmbiguityCalculation)
    (heatConvention :
      context.analysis.conventionVanishesInVacuumAndIgnoresShape
        context.analysis.vacuumAndShapeConvention)
    (heatConventionCalculation :
      context.analysis.HeatCurrentConventionCalculation)
    (electricalSetup : context.analysis.ElectricalFourPoleSetup)
    (selectedFourPoleCalculation :
      context.analysis.SelectedFourPoleCalculation)
    (allFourPoles :
      context.analysis.everyFourPoleReciprocal
        context.analysis.electricConduction)
    (oneFourPoleInsufficient :
      ¬context.analysis.oneFourPoleSufficesForTensorSymmetry
        context.analysis.selectedFourPole)
    (tensorCalculation :
      context.analysis.AllFourPoleTensorCalculation)
    (zeroFieldInvariant :
      context.analysis.reverseField context.analysis.zeroField =
        context.analysis.zeroField)
    (magneticRelation :
      context.analysis.FieldReversedResistanceRelationAt
        context.analysis.magneticField)
    (magneticCalculation :
      context.analysis.MagneticResistanceCalculation) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have statisticsCertificate :=
    fluctuation_statistics_route_is_semantically_realized
      context statisticsSetup statisticsCalculation
  have correlationCertificate :=
    correlation_parity_route_is_semantically_realized
      context statisticsCertificate parity correlationConditions
        correlationCalculation
  have regressionCertificate :=
    regression_scope_route_is_semantically_realized
      context regressionSetup regression regressionAssessment
  have reciprocalCertificate :=
    reciprocal_transport_route_is_semantically_realized
      context statisticsCertificate correlationCertificate
        regressionCertificate zeroSetup magneticSetup zeroCoefficient
          magneticCoefficient
  have thermomolecularCertificate :=
    thermomolecular_pressure_route_is_semantically_realized
      context thermomolecularSetup thermomolecularCalculation
        pseudoThermostaticAssessment
  have heatCurrentCertificate :=
    heat_current_representation_route_is_semantically_realized
      context heatCurrentSetup divergenceBridge heatAmbiguity
        heatConvention heatConventionCalculation
  have electricalCertificate :=
    electrical_four_poles_route_is_semantically_realized
      context electricalSetup selectedFourPoleCalculation allFourPoles
        oneFourPoleInsufficient tensorCalculation zeroFieldInvariant
          magneticRelation magneticCalculation
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.fluctuationStatistics, .correlationParity, .regressionScope,
      .reciprocalTransport, .thermomolecularPressure,
      .heatCurrentRepresentation, .electricalFourPoles]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact statisticsCertificate
  · exact correlationCertificate
  · exact regressionCertificate
  · exact reciprocalCertificate
  · exact thermomolecularCertificate
  · exact heatCurrentCertificate
  · exact electricalCertificate

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (statisticsSetup : context.analysis.FluctuationStatisticsSetup)
    (statisticsCalculation :
      context.analysis.FluctuationStatisticsCalculation)
    (parity : context.analysis.SelectedParityCalculation)
    (correlationConditions :
      context.analysis.CorrelationReversalConditions)
    (correlationCalculation :
      context.analysis.CorrelationParityCalculation)
    (regressionSetup : context.analysis.RegressionScopeSetup)
    (regression : context.analysis.RegressionHypothesis)
    (regressionAssessment :
      context.analysis.RegressionIndependenceAssessment)
    (zeroSetup :
      context.analysis.SharedSetupAt context.analysis.zeroField)
    (magneticSetup :
      context.analysis.SharedSetupAt context.analysis.magneticField)
    (zeroCoefficient :
      context.analysis.SharedCoefficientCalculationAt
        context.analysis.zeroField)
    (magneticCoefficient :
      context.analysis.SharedCoefficientCalculationAt
        context.analysis.magneticField)
    (thermomolecularSetup : context.analysis.ThermomolecularSetup)
    (thermomolecularCalculation :
      context.analysis.ThermomolecularCalculation)
    (pseudoThermostaticAssessment :
      context.analysis.PseudoThermostaticAssessment)
    (heatCurrentSetup :
      context.analysis.HeatCurrentRepresentationSetup)
    (divergenceBridge : context.analysis.DivergenceEquivalenceBridge)
    (heatAmbiguity :
      context.analysis.HeatCurrentAmbiguityCalculation)
    (heatConvention :
      context.analysis.conventionVanishesInVacuumAndIgnoresShape
        context.analysis.vacuumAndShapeConvention)
    (heatConventionCalculation :
      context.analysis.HeatCurrentConventionCalculation)
    (electricalSetup : context.analysis.ElectricalFourPoleSetup)
    (selectedFourPoleCalculation :
      context.analysis.SelectedFourPoleCalculation)
    (allFourPoles :
      context.analysis.everyFourPoleReciprocal
        context.analysis.electricConduction)
    (oneFourPoleInsufficient :
      ¬context.analysis.oneFourPoleSufficesForTensorSymmetry
        context.analysis.selectedFourPole)
    (tensorCalculation :
      context.analysis.AllFourPoleTensorCalculation)
    (zeroFieldInvariant :
      context.analysis.reverseField context.analysis.zeroField =
        context.analysis.zeroField)
    (magneticRelation :
      context.analysis.FieldReversedResistanceRelationAt
        context.analysis.magneticField)
    (magneticCalculation :
      context.analysis.MagneticResistanceCalculation) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds :=
  all_routes_are_semantically_realizable context statisticsSetup
    statisticsCalculation parity correlationConditions correlationCalculation
      regressionSetup regression regressionAssessment zeroSetup magneticSetup
        zeroCoefficient magneticCoefficient thermomolecularSetup
          thermomolecularCalculation pseudoThermostaticAssessment
            heatCurrentSetup divergenceBridge heatAmbiguity heatConvention
              heatConventionCalculation electricalSetup
                selectedFourPoleCalculation allFourPoles
                  oneFourPoleInsufficient tensorCalculation
                    zeroFieldInvariant magneticRelation magneticCalculation

end SemanticContext

end PhysicsLogic.Papers.Casimir1945
