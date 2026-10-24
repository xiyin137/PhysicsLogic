import PhysicsLogic.Papers.Onsager1931
import PhysicsLogic.Papers.Onsager1931.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Onsager 1931

Every source-map atom receives proposition-valued paper-local semantics and
every declared route has a checked semantic realization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Onsager1931

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : OnsagerTypes) where
  framework : ReciprocalRelationsFramework T

namespace SemanticContext

variable {T : OnsagerTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .coupledTransportSetup =>
      context.framework.CoupledTransportSetup
  | .thermodynamicPositivityCalculation =>
      context.framework.ThermodynamicPositivityCalculation
  | .thermodynamicInsufficiencyAssessment =>
      context.framework.ThermodynamicInsufficiencyAssessment
  | .coupledTransportResult =>
      context.framework.CoupledTransportResult
  | .chemicalTriangleSetup =>
      context.framework.ChemicalTriangleSetup
  | .chemicalMicroscopicReversibility =>
      context.framework.MicroscopicReversibility
        context.framework.chemicalTriangle
  | .chemicalNearEquilibrium =>
      context.framework.nearEquilibrium context.framework.chemicalTriangle
  | .chemicalDetailedBalanceCalculation =>
      context.framework.ChemicalDetailedBalanceCalculation
  | .chemicalLinearizationCalculation =>
      context.framework.ChemicalLinearizationCalculation
  | .chemicalDetailedBalanceResult =>
      context.framework.ChemicalDetailedBalanceResult
  | .fluctuationRegressionSetup =>
      context.framework.FluctuationRegressionSetup
  | .regressionAssumption =>
      context.framework.RegressionAssumption
  | .correlationSymmetryCalculation =>
      context.framework.CorrelationSymmetryCalculation
  | .coefficientIdentification =>
      context.framework.correlationIdentifiesAntisymmetricCoefficient
        context.framework.selectedCorrelation
        context.framework.antisymmetricCoefficient
  | .heatReciprocityCalculation =>
      context.framework.HeatReciprocityCalculation
  | .heatFluctuationSourceFormula =>
      context.framework.HeatFluctuationSourceFormulaAt
  | .fluctuationReciprocityResult =>
      context.framework.FluctuationReciprocityResult
  | .crystalSpiralSetup =>
      context.framework.CrystalSpiralPredictionSetup
  | .spiralNullEvidence =>
      context.framework.SpiralNullEvidence
  | .principalAxisCalculation =>
      context.framework.PrincipalAxisConsequenceCalculation
  | .crystalSpiralResult =>
      context.framework.EstablishedCrystalSpiralAssessment
  | .regressionApproximationSetup =>
      context.framework.RegressionApproximationSetup
  | .regressionApproximationCalculation =>
      context.framework.RegressionApproximationCalculation
  | .regressionApproximationResult =>
      context.framework.RegressionApproximationResult
  | .dissipationLocalSetup =>
      context.framework.DissipationLocalSetup
  | .dissipationSetup =>
      context.framework.DissipationSetup
  | .dissipationPotentialCalculation =>
      context.framework.DissipationPotentialCalculation
  | .variationalCalculation =>
      context.framework.VariationalCalculation
  | .isolatedBoundarySetup =>
      context.framework.IsolatedBoundarySetup
  | .isolatedZeroExchange =>
      context.framework.entropyExchangeVanishesAtBoundary
        context.framework.isolatedBoundary
  | .isolatedVariationalSpecialization =>
      context.framework.IsolatedVariationalSpecialization
  | .dissipationVariationalResult =>
      context.framework.DissipationVariationalResult
  | .stationaryFlowLocalSetup =>
      context.framework.StationaryFlowLocalSetup
  | .stationaryFlowSetup =>
      context.framework.StationaryFlowSetup
  | .stationaryFlowCalculation =>
      context.framework.StationaryFlowCalculation
  | .stationaryFlowResult =>
      context.framework.StationaryFlowResult
  | .magneticSystemLocalSetup =>
      context.framework.MagneticSystemLocalSetup
  | .magneticSystemSetup =>
      context.framework.MagneticSystemSetup
  | .magneticOrdinaryFailureCalculation =>
      context.framework.MagneticOrdinaryFailureCalculation
  | .magneticModifiedReversalCalculation =>
      context.framework.MagneticModifiedReversalCalculation
  | .magneticQualificationResult =>
      context.framework.MagneticQualificationResult
  | .coriolisSystemSetup =>
      context.framework.CoriolisSystemSetup
  | .coriolisQualificationCalculation =>
      context.framework.CoriolisQualificationCalculation
  | .coriolisQualificationResult =>
      context.framework.CoriolisQualificationResult
  | .nonreversibleQualificationResult =>
      context.framework.NonreversibleQualificationResult
  | .partIScopeLocalSetup =>
      context.framework.PartIScopeLocalSetup
  | .partIScopeSetup =>
      context.framework.PartIScopeSetup
  | .partIScopeAssessment =>
      context.framework.PartIScopeAssessment
  | .qualifiedPartIConclusion =>
      context.framework.QualifiedPartIConclusion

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

private theorem certifyPremiseFreeAtomStep
    (context : SemanticContext T)
    (stepId : StepId) (claimId : ClaimId) (atom : Atom)
    (stepLookup : argument.stepRule? stepId = some ([], claimId))
    (formulaLookup : argument.claimFormula? claimId = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.StepSound context.interpretAtom stepId :=
  certifyPremiseFreeStep context stepId claimId stepLookup
    (atomClaim context claimId atom formulaLookup holds)

private theorem atomOfPremise
    (context : SemanticContext T)
    (premiseIds : List ClaimId)
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup : argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  PaperArgument.formula_eval_of_claimHolds
    argument context.interpretAtom id (.atom atom)
      formulaLookup (premises id membership)

private theorem atomOfPremiseIn
    (context : SemanticContext T)
    {premiseIds : List ClaimId}
    (premises : argument.ClaimsHold context.interpretAtom premiseIds)
    (id : ClaimId) (atom : Atom)
    (membership : id ∈ premiseIds)
    (formulaLookup : argument.claimFormula? id = some (.atom atom)) :
    context.interpretAtom atom :=
  atomOfPremise context premiseIds premises id atom membership formulaLookup

private theorem certifyPremiseAwareAtomStep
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

theorem thermodynamic_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.CoupledTransportSetup)
    (calculation :
      context.framework.ThermodynamicPositivityCalculation)
    (assessment :
      context.framework.ThermodynamicInsufficiencyAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thermodynamicScope := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        thermodynamicRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateTransportSetup, .supplyPositivityCalculation,
        .stateThermodynamicAssessment, .deriveTransportResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateTransportSetup
        .transportSetup .coupledTransportSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyPositivityCalculation .positivityCalculation
          .thermodynamicPositivityCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseFreeAtomStep context
        .stateThermodynamicAssessment .thermodynamicAssessment
          .thermodynamicInsufficiencyAssessment
          (by decide) (by rfl) assessment
    · apply certifyPremiseAwareAtomStep context .deriveTransportResult
        [.transportSetup, .positivityCalculation,
          .thermodynamicAssessment]
        .transportResult .coupledTransportResult (by decide) (by rfl)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .transportSetup
          .coupledTransportSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .positivityCalculation
          .thermodynamicPositivityCalculation (by simp) (by rfl)
      have selectedAssessment :=
        atomOfPremiseIn context premises .thermodynamicAssessment
          .thermodynamicInsufficiencyAssessment (by simp) (by rfl)
      exact context.framework
        |>.thermodynamics_constrains_but_does_not_supply_reciprocity
          selectedSetup selectedCalculation selectedAssessment
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds thermodynamicRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .thermodynamicScope thermodynamicRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem chemical_detailed_balance_analogy_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ChemicalTriangleSetup)
    (reversible :
      context.framework.MicroscopicReversibility
        context.framework.chemicalTriangle)
    (nearEquilibrium :
      context.framework.nearEquilibrium context.framework.chemicalTriangle)
    (balance :
      context.framework.ChemicalDetailedBalanceCalculation)
    (linearization :
      context.framework.ChemicalLinearizationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .chemicalDetailedBalanceAnalogy := by
  have stepsSound :
      argument.StepsSound context.interpretAtom chemicalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateChemicalSetup, .stateChemicalReversibility,
        .stateChemicalNearEquilibrium, .supplyBalanceCalculation,
        .supplyLinearizationCalculation, .deriveChemicalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateChemicalSetup
        .chemicalSetup .chemicalTriangleSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .stateChemicalReversibility .chemicalReversibility
          .chemicalMicroscopicReversibility
          (by decide) (by rfl) reversible
    · exact certifyPremiseFreeAtomStep context
        .stateChemicalNearEquilibrium .chemicalNearEquilibrium
          .chemicalNearEquilibrium
          (by decide) (by rfl) nearEquilibrium
    · exact certifyPremiseFreeAtomStep context
        .supplyBalanceCalculation .balanceCalculation
          .chemicalDetailedBalanceCalculation
          (by decide) (by rfl) balance
    · exact certifyPremiseFreeAtomStep context
        .supplyLinearizationCalculation .linearizationCalculation
          .chemicalLinearizationCalculation
          (by decide) (by rfl) linearization
    · apply certifyPremiseAwareAtomStep context .deriveChemicalResult
        [.chemicalSetup, .chemicalReversibility,
          .chemicalNearEquilibrium, .balanceCalculation,
          .linearizationCalculation]
        .chemicalResult .chemicalDetailedBalanceResult (by decide) (by rfl)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .chemicalSetup
          .chemicalTriangleSetup (by simp) (by rfl)
      have selectedReversible :=
        atomOfPremiseIn context premises .chemicalReversibility
          .chemicalMicroscopicReversibility (by simp) (by rfl)
      have selectedNear :=
        atomOfPremiseIn context premises .chemicalNearEquilibrium
          .chemicalNearEquilibrium (by simp) (by rfl)
      have selectedBalance :=
        atomOfPremiseIn context premises .balanceCalculation
          .chemicalDetailedBalanceCalculation (by simp) (by rfl)
      have selectedLinearization :=
        atomOfPremiseIn context premises .linearizationCalculation
          .chemicalLinearizationCalculation (by simp) (by rfl)
      exact context.framework
        |>.microscopic_reversibility_and_linearization_yield_chemical_reciprocity
          selectedSetup selectedReversible selectedNear selectedBalance
            selectedLinearization
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds chemicalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .chemicalDetailedBalanceAnalogy chemicalRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem fluctuation_reciprocity_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.FluctuationRegressionSetup)
    (regression : context.framework.RegressionAssumption)
    (correlation : context.framework.CorrelationSymmetryCalculation)
    (identification :
      context.framework.correlationIdentifiesAntisymmetricCoefficient
        context.framework.selectedCorrelation
        context.framework.antisymmetricCoefficient)
    (reciprocity : context.framework.HeatReciprocityCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fluctuationReciprocity := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        fluctuationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateFluctuationSetup, .stateRegressionAssumption,
        .supplyCorrelationCalculation, .stateCoefficientIdentification,
        .supplyReciprocityCalculation, .retainFluctuationSourceFormula,
        .deriveFluctuationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateFluctuationSetup
        .fluctuationSetup .fluctuationRegressionSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .stateRegressionAssumption
        .regressionAssumption .regressionAssumption
          (by decide) (by rfl) regression
    · exact certifyPremiseFreeAtomStep context
        .supplyCorrelationCalculation .correlationCalculation
          .correlationSymmetryCalculation
          (by decide) (by rfl) correlation
    · exact certifyPremiseFreeAtomStep context
        .stateCoefficientIdentification .coefficientIdentification
          .coefficientIdentification
          (by decide) (by rfl) identification
    · exact certifyPremiseFreeAtomStep context
        .supplyReciprocityCalculation .reciprocityCalculation
          .heatReciprocityCalculation
          (by decide) (by rfl) reciprocity
    · apply certifyPremiseAwareAtomStep context
        .retainFluctuationSourceFormula
        [.fluctuationSetup, .regressionAssumption,
          .correlationCalculation, .coefficientIdentification,
          .reciprocityCalculation]
        .fluctuationSourceFormula .heatFluctuationSourceFormula
          (by decide) (by rfl)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .fluctuationSetup
          .fluctuationRegressionSetup (by simp) (by rfl)
      have selectedRegression :=
        atomOfPremiseIn context premises .regressionAssumption
          .regressionAssumption (by simp) (by rfl)
      have selectedCorrelation :=
        atomOfPremiseIn context premises .correlationCalculation
          .correlationSymmetryCalculation (by simp) (by rfl)
      have selectedIdentification :=
        atomOfPremiseIn context premises .coefficientIdentification
          .coefficientIdentification (by simp) (by rfl)
      have selectedReciprocity :=
        atomOfPremiseIn context premises .reciprocityCalculation
          .heatReciprocityCalculation (by simp) (by rfl)
      exact context.framework
        |>.fluctuation_calculation_retains_equations_four_three_through_four_ten
          selectedSetup selectedRegression selectedCorrelation
            selectedIdentification selectedReciprocity
    · apply certifyPremiseAwareAtomStep context .deriveFluctuationResult
        [.fluctuationSetup, .regressionAssumption,
          .correlationCalculation, .coefficientIdentification,
          .reciprocityCalculation, .fluctuationSourceFormula]
        .fluctuationResult .fluctuationReciprocityResult
          (by decide) (by rfl)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .fluctuationSetup
          .fluctuationRegressionSetup (by simp) (by rfl)
      have selectedRegression :=
        atomOfPremiseIn context premises .regressionAssumption
          .regressionAssumption (by simp) (by rfl)
      have selectedCorrelation :=
        atomOfPremiseIn context premises .correlationCalculation
          .correlationSymmetryCalculation (by simp) (by rfl)
      have selectedIdentification :=
        atomOfPremiseIn context premises .coefficientIdentification
          .coefficientIdentification (by simp) (by rfl)
      have selectedReciprocity :=
        atomOfPremiseIn context premises .reciprocityCalculation
          .heatReciprocityCalculation (by simp) (by rfl)
      have selectedSourceFormula :=
        atomOfPremiseIn context premises .fluctuationSourceFormula
          .heatFluctuationSourceFormula (by simp) (by rfl)
      exact context.framework
        |>.fluctuation_regression_and_correlation_symmetry_yield_heat_reciprocity
          selectedSetup selectedRegression selectedCorrelation
            selectedIdentification selectedReciprocity selectedSourceFormula
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds fluctuationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .fluctuationReciprocity fluctuationRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem fluctuation_route_exposes_source_formula
    (context : SemanticContext T)
    (setup : context.framework.FluctuationRegressionSetup)
    (regression : context.framework.RegressionAssumption)
    (correlation : context.framework.CorrelationSymmetryCalculation)
    (identification :
      context.framework.correlationIdentifiesAntisymmetricCoefficient
        context.framework.selectedCorrelation
        context.framework.antisymmetricCoefficient)
    (calculation : context.framework.HeatReciprocityCalculation) :
    context.interpretAtom .heatFluctuationSourceFormula :=
  context.framework
    |>.fluctuation_calculation_retains_equations_four_three_through_four_ten
      setup regression correlation identification calculation

theorem crystal_spiral_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (fluctuationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .fluctuationReciprocity)
    (predictionSetup : context.framework.CrystalSpiralPredictionSetup)
    (nullEvidence : context.framework.SpiralNullEvidence)
    (calculation :
      context.framework.PrincipalAxisConsequenceCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .crystalSpiralAssessment := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        crystalSpiralRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateCrystalSpiralSetup, .stateSpiralNullEvidence,
        .calculatePrincipalAxisConsequence,
        .deriveCrystalSpiralResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateCrystalSpiralSetup
        .crystalSpiralSetup .crystalSpiralSetup
          (by decide) (by rfl) predictionSetup
    · exact certifyPremiseFreeAtomStep context .stateSpiralNullEvidence
        .spiralNullEvidence .spiralNullEvidence
          (by decide) (by rfl) nullEvidence
    · exact certifyPremiseFreeAtomStep context
        .calculatePrincipalAxisConsequence .principalAxisCalculation
          .principalAxisCalculation
          (by decide) (by rfl) calculation
    · apply certifyPremiseAwareAtomStep context .deriveCrystalSpiralResult
        [.fluctuationResult, .crystalSpiralSetup,
          .spiralNullEvidence, .principalAxisCalculation]
        .crystalSpiralResult .crystalSpiralResult (by decide) (by rfl)
      intro premises
      have selectedFluctuation :=
        atomOfPremiseIn context premises .fluctuationResult
          .fluctuationReciprocityResult (by simp) (by rfl)
      have selectedPrediction :=
        atomOfPremiseIn context premises .crystalSpiralSetup
          .crystalSpiralSetup (by simp) (by rfl)
      have selectedEvidence :=
        atomOfPremiseIn context premises .spiralNullEvidence
          .spiralNullEvidence (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .principalAxisCalculation
          .principalAxisCalculation (by simp) (by rfl)
      have selectedSetup :
          context.framework.CrystalSpiralAssessmentSetup :=
        ⟨selectedPrediction, selectedEvidence⟩
      exact context.framework
        |>.reciprocal_heat_coefficients_retain_principal_axes_and_limited_spiral_evidence
          selectedFluctuation selectedSetup selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds crystalSpiralRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.fluctuationReciprocity]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact fluctuationCertificate
  exact certifyRoute context .crystalSpiralAssessment
    crystalSpiralRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem regression_approximation_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.RegressionApproximationSetup)
    (calculation :
      context.framework.RegressionApproximationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .regressionApproximationScope := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        approximationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateApproximationSetup, .supplyApproximationCalculation,
        .deriveApproximationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateApproximationSetup
        .approximationSetup .regressionApproximationSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .supplyApproximationCalculation .approximationCalculation
          .regressionApproximationCalculation
          (by decide) (by rfl) calculation
    · apply certifyPremiseAwareAtomStep context .deriveApproximationResult
        [.approximationSetup, .approximationCalculation]
        .approximationResult .regressionApproximationResult
          (by decide) (by rfl)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .approximationSetup
          .regressionApproximationSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .approximationCalculation
          .regressionApproximationCalculation (by simp) (by rfl)
      exact context.framework
        |>.intermediate_time_and_large_body_conditions_control_regression
          selectedSetup selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds approximationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .regressionApproximationScope approximationRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem dissipation_variational_principle_route_is_semantically_realized
    (context : SemanticContext T)
    (fluctuationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .fluctuationReciprocity)
    (localSetup : context.framework.DissipationLocalSetup)
    (potential : context.framework.DissipationPotentialCalculation)
    (variation : context.framework.VariationalCalculation)
    (isolated : context.framework.IsolatedBoundarySetup) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dissipationVariationalPrinciple := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        dissipationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateDissipationLocalSetup, .stateDissipationSetup,
        .supplyPotentialCalculation,
        .supplyVariationalCalculation, .stateIsolatedBoundarySetup,
        .stateIsolatedZeroExchange, .supplyIsolatedSpecialization,
        .deriveDissipationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateDissipationLocalSetup .dissipationLocalSetup
          .dissipationLocalSetup
          (by decide) (by rfl) localSetup
    · apply certifyPremiseAwareAtomStep context .stateDissipationSetup
        [.fluctuationResult, .dissipationLocalSetup]
        .dissipationSetup .dissipationSetup (by decide) (by rfl)
      intro premises
      have selectedFluctuation :=
        atomOfPremiseIn context premises .fluctuationResult
          .fluctuationReciprocityResult (by simp) (by rfl)
      have selectedLocalSetup :=
        atomOfPremiseIn context premises .dissipationLocalSetup
          .dissipationLocalSetup (by simp) (by rfl)
      have selectedSetup : context.framework.DissipationSetup :=
        ⟨context.framework
            |>.fluctuation_reciprocity_result_exposes_heat_reciprocity
              selectedFluctuation,
          selectedLocalSetup⟩
      exact selectedSetup
    · exact certifyPremiseFreeAtomStep context
        .supplyPotentialCalculation .potentialCalculation
          .dissipationPotentialCalculation
          (by decide) (by rfl) potential
    · exact certifyPremiseFreeAtomStep context
        .supplyVariationalCalculation .variationalCalculation
          .variationalCalculation
          (by decide) (by rfl) variation
    · exact certifyPremiseFreeAtomStep context .stateIsolatedBoundarySetup
        .isolatedBoundarySetup .isolatedBoundarySetup
          (by decide) (by rfl) isolated
    · apply certifyPremiseAwareAtomStep context .stateIsolatedZeroExchange
        [.isolatedBoundarySetup] .isolatedZeroExchange .isolatedZeroExchange
          (by decide) (by rfl)
      intro premises
      have boundary := atomOfPremiseIn context premises .isolatedBoundarySetup
        .isolatedBoundarySetup (by simp) (by rfl)
      exact context.framework.an_isolated_boundary_has_actual_zero_entropy_exchange boundary
    · apply certifyPremiseAwareAtomStep context .supplyIsolatedSpecialization
        [.isolatedBoundarySetup] .isolatedSpecialization .isolatedVariationalSpecialization
          (by decide) (by rfl)
      intro premises
      have boundary := atomOfPremiseIn context premises .isolatedBoundarySetup
        .isolatedBoundarySetup (by simp) (by rfl)
      exact context.framework.the_isolated_boundary_setup_supplies_the_trial_flow_restriction boundary
    · apply certifyPremiseAwareAtomStep context .deriveDissipationResult
        [.dissipationSetup, .potentialCalculation,
          .variationalCalculation, .isolatedBoundarySetup,
          .isolatedZeroExchange, .isolatedSpecialization]
        .dissipationResult .dissipationVariationalResult
          (by decide) (by rfl)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .dissipationSetup
          .dissipationSetup (by simp) (by rfl)
      have selectedPotential :=
        atomOfPremiseIn context premises .potentialCalculation
          .dissipationPotentialCalculation (by simp) (by rfl)
      have selectedVariation :=
        atomOfPremiseIn context premises .variationalCalculation
          .variationalCalculation (by simp) (by rfl)
      have selectedIsolated :=
        atomOfPremiseIn context premises .isolatedBoundarySetup
          .isolatedBoundarySetup (by simp) (by rfl)
      have selectedZeroExchange :=
        atomOfPremiseIn context premises .isolatedZeroExchange
          .isolatedZeroExchange (by simp) (by rfl)
      have selectedSpecialization :=
        atomOfPremiseIn context premises .isolatedSpecialization
          .isolatedVariationalSpecialization (by simp) (by rfl)
      exact context.framework
        |>.reciprocal_resistance_yields_dissipation_variational_principles
          selectedSetup selectedPotential selectedVariation selectedIsolated
            selectedZeroExchange selectedSpecialization
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds dissipationRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.fluctuationReciprocity]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact fluctuationCertificate
  exact certifyRoute context .dissipationVariationalPrinciple
    dissipationRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem stationary_flow_route_is_semantically_realized
    (context : SemanticContext T)
    (fluctuationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .fluctuationReciprocity)
    (dissipationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dissipationVariationalPrinciple)
    (localSetup : context.framework.StationaryFlowLocalSetup)
    (calculation : context.framework.StationaryFlowCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .stationaryFlow := by
  have stepsSound :
      argument.StepsSound context.interpretAtom stationaryRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateStationaryLocalSetup, .stateStationarySetup,
        .supplyStationaryCalculation,
        .deriveStationaryResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateStationaryLocalSetup .stationaryLocalSetup
          .stationaryFlowLocalSetup
          (by decide) (by rfl) localSetup
    · apply certifyPremiseAwareAtomStep context .stateStationarySetup
        [.dissipationResult, .stationaryLocalSetup]
        .stationarySetup .stationaryFlowSetup (by decide) (by rfl)
      intro premises
      have selectedDissipation :=
        atomOfPremiseIn context premises .dissipationResult
          .dissipationVariationalResult (by simp) (by rfl)
      have selectedLocalSetup :=
        atomOfPremiseIn context premises .stationaryLocalSetup
          .stationaryFlowLocalSetup (by simp) (by rfl)
      have selectedSetup : context.framework.StationaryFlowSetup :=
        ⟨selectedDissipation, selectedLocalSetup⟩
      exact selectedSetup
    · exact certifyPremiseFreeAtomStep context
        .supplyStationaryCalculation .stationaryCalculation
          .stationaryFlowCalculation
          (by decide) (by rfl) calculation
    · apply certifyPremiseAwareAtomStep context .deriveStationaryResult
        [.stationarySetup, .stationaryCalculation]
        .stationaryResult .stationaryFlowResult (by decide) (by rfl)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .stationarySetup
          .stationaryFlowSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .stationaryCalculation
          .stationaryFlowCalculation (by simp) (by rfl)
      exact context.framework
        |>.stationary_flow_obeys_obstacle_and_prescribed_flux_principles
          selectedSetup selectedCalculation
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds stationaryRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.dissipationVariationalPrinciple, .fluctuationReciprocity]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact dissipationCertificate
    · exact fluctuationCertificate
  exact certifyRoute context .stationaryFlow stationaryRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem magnetic_and_rotating_exceptions_route_is_semantically_realized
    (context : SemanticContext T)
    (fluctuationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .fluctuationReciprocity)
    (dissipationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .dissipationVariationalPrinciple)
    (magneticLocalSetup : context.framework.MagneticSystemLocalSetup)
    (magneticFailure :
      context.framework.MagneticOrdinaryFailureCalculation)
    (magneticModified :
      context.framework.MagneticModifiedReversalCalculation)
    (coriolisSetup : context.framework.CoriolisSystemSetup)
    (coriolisCalculation :
      context.framework.CoriolisQualificationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .magneticAndRotatingExceptions := by
  have stepsSound :
      argument.StepsSound context.interpretAtom magneticRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMagneticLocalSetup, .stateMagneticSetup,
        .supplyMagneticFailureCalculation,
        .supplyMagneticModifiedCalculation, .deriveMagneticResult,
        .stateCoriolisSetup, .supplyCoriolisCalculation,
        .deriveCoriolisResult, .deriveNonreversibleResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateMagneticLocalSetup
        .magneticLocalSetup .magneticSystemLocalSetup
          (by decide) (by rfl) magneticLocalSetup
    · apply certifyPremiseAwareAtomStep context .stateMagneticSetup
        [.fluctuationResult, .dissipationResult, .magneticLocalSetup]
        .magneticSetup .magneticSystemSetup (by decide) (by rfl)
      intro premises
      have selectedFluctuation :=
        atomOfPremiseIn context premises .fluctuationResult
          .fluctuationReciprocityResult (by simp) (by rfl)
      have selectedDissipation :=
        atomOfPremiseIn context premises .dissipationResult
          .dissipationVariationalResult (by simp) (by rfl)
      have selectedLocalSetup :=
        atomOfPremiseIn context premises .magneticLocalSetup
          .magneticSystemLocalSetup (by simp) (by rfl)
      have selectedSetup : context.framework.MagneticSystemSetup :=
        ⟨selectedFluctuation, selectedDissipation, selectedLocalSetup⟩
      exact selectedSetup
    · exact certifyPremiseFreeAtomStep context
        .supplyMagneticFailureCalculation .magneticFailureCalculation
          .magneticOrdinaryFailureCalculation
          (by decide) (by rfl) magneticFailure
    · exact certifyPremiseFreeAtomStep context
        .supplyMagneticModifiedCalculation .magneticModifiedCalculation
          .magneticModifiedReversalCalculation
          (by decide) (by rfl) magneticModified
    · apply certifyPremiseAwareAtomStep context .deriveMagneticResult
        [.magneticSetup, .magneticFailureCalculation,
          .magneticModifiedCalculation]
        .magneticResult .magneticQualificationResult (by decide) (by rfl)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .magneticSetup
          .magneticSystemSetup (by simp) (by rfl)
      have selectedFailure :=
        atomOfPremiseIn context premises .magneticFailureCalculation
          .magneticOrdinaryFailureCalculation (by simp) (by rfl)
      have selectedModified :=
        atomOfPremiseIn context premises .magneticModifiedCalculation
          .magneticModifiedReversalCalculation (by simp) (by rfl)
      exact context.framework.magnetic_field_requires_modified_reversal
        selectedSetup selectedFailure selectedModified
    · exact certifyPremiseFreeAtomStep context .stateCoriolisSetup
        .coriolisSetup .coriolisSystemSetup
          (by decide) (by rfl) coriolisSetup
    · exact certifyPremiseFreeAtomStep context
        .supplyCoriolisCalculation .coriolisCalculation
          .coriolisQualificationCalculation
          (by decide) (by rfl) coriolisCalculation
    · apply certifyPremiseAwareAtomStep context .deriveCoriolisResult
        [.coriolisSetup, .coriolisCalculation]
        .coriolisResult .coriolisQualificationResult (by decide) (by rfl)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .coriolisSetup
          .coriolisSystemSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .coriolisCalculation
          .coriolisQualificationCalculation (by simp) (by rfl)
      exact context.framework
        |>.coriolis_rotation_qualifies_ordinary_reversal_and_dissipation
          selectedSetup selectedCalculation
    · apply certifyPremiseAwareAtomStep context .deriveNonreversibleResult
        [.magneticResult, .coriolisResult]
        .nonreversibleResult .nonreversibleQualificationResult
          (by decide) (by rfl)
      intro premises
      have selectedMagnetic :=
        atomOfPremiseIn context premises .magneticResult
          .magneticQualificationResult (by simp) (by rfl)
      have selectedCoriolis :=
        atomOfPremiseIn context premises .coriolisResult
          .coriolisQualificationResult (by simp) (by rfl)
      exact context.framework
        |>.magnetic_and_coriolis_results_form_nonreversible_qualification
          selectedMagnetic selectedCoriolis
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds magneticRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.fluctuationReciprocity, .dissipationVariationalPrinciple]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact fluctuationCertificate
    · exact dissipationCertificate
  exact certifyRoute context .magneticAndRotatingExceptions
    magneticRoute (by rfl) dependencies stepsSound
      (by rfl) (by rfl) (by rfl)

theorem part_i_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (fluctuationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .fluctuationReciprocity)
    (crystalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .crystalSpiralAssessment)
    (localSetup : context.framework.PartIScopeLocalSetup)
    (assessment : context.framework.PartIScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .partIScope := by
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateScopeLocalSetup, .stateScopeSetup,
        .stateScopeAssessment,
        .deriveQualifiedConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateScopeLocalSetup
        .scopeLocalSetup .partIScopeLocalSetup
          (by decide) (by rfl) localSetup
    · apply certifyPremiseAwareAtomStep context .stateScopeSetup
        [.fluctuationResult, .crystalSpiralResult, .scopeLocalSetup]
        .scopeSetup .partIScopeSetup (by decide) (by rfl)
      intro premises
      have selectedFluctuation :=
        atomOfPremiseIn context premises .fluctuationResult
          .fluctuationReciprocityResult (by simp) (by rfl)
      have selectedCrystal :=
        atomOfPremiseIn context premises .crystalSpiralResult
          .crystalSpiralResult (by simp) (by rfl)
      have selectedLocalSetup :=
        atomOfPremiseIn context premises .scopeLocalSetup
          .partIScopeLocalSetup (by simp) (by rfl)
      have selectedSetup : context.framework.PartIScopeSetup :=
        ⟨context.framework
            |>.fluctuation_reciprocity_result_exposes_heat_reciprocity
              selectedFluctuation,
          selectedCrystal, selectedLocalSetup⟩
      exact selectedSetup
    · exact certifyPremiseFreeAtomStep context .stateScopeAssessment
        .scopeAssessment .partIScopeAssessment
          (by decide) (by rfl) assessment
    · apply certifyPremiseAwareAtomStep context .deriveQualifiedConclusion
        [.scopeSetup, .scopeAssessment]
        .qualifiedConclusion .qualifiedPartIConclusion (by decide) (by rfl)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .scopeSetup
          .partIScopeSetup (by simp) (by rfl)
      have selectedAssessment :=
        atomOfPremiseIn context premises .scopeAssessment
          .partIScopeAssessment (by simp) (by rfl)
      exact context.framework
        |>.part_i_proves_heat_conduction_and_defers_general_transport
          selectedSetup selectedAssessment
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        [.fluctuationReciprocity, .crystalSpiralAssessment]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact fluctuationCertificate
    · exact crystalCertificate
  exact certifyRoute context .partIScope scopeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

/-- Raw paper-local inputs construct every Onsager Part I route in source order. -/
theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (transportSetup : context.framework.CoupledTransportSetup)
    (positivityCalculation :
      context.framework.ThermodynamicPositivityCalculation)
    (thermodynamicAssessment :
      context.framework.ThermodynamicInsufficiencyAssessment)
    (chemicalSetup : context.framework.ChemicalTriangleSetup)
    (chemicalReversible :
      context.framework.MicroscopicReversibility
        context.framework.chemicalTriangle)
    (chemicalNearEquilibrium :
      context.framework.nearEquilibrium context.framework.chemicalTriangle)
    (balanceCalculation :
      context.framework.ChemicalDetailedBalanceCalculation)
    (linearizationCalculation :
      context.framework.ChemicalLinearizationCalculation)
    (fluctuationSetup : context.framework.FluctuationRegressionSetup)
    (regressionAssumption : context.framework.RegressionAssumption)
    (correlationCalculation :
      context.framework.CorrelationSymmetryCalculation)
    (coefficientIdentification :
      context.framework.correlationIdentifiesAntisymmetricCoefficient
        context.framework.selectedCorrelation
        context.framework.antisymmetricCoefficient)
    (reciprocityCalculation : context.framework.HeatReciprocityCalculation)
    (crystalSetup : context.framework.CrystalSpiralPredictionSetup)
    (spiralNullEvidence : context.framework.SpiralNullEvidence)
    (principalAxisCalculation :
      context.framework.PrincipalAxisConsequenceCalculation)
    (approximationSetup : context.framework.RegressionApproximationSetup)
    (approximationCalculation :
      context.framework.RegressionApproximationCalculation)
    (dissipationLocalSetup : context.framework.DissipationLocalSetup)
    (potentialCalculation :
      context.framework.DissipationPotentialCalculation)
    (variationalCalculation : context.framework.VariationalCalculation)
    (isolatedBoundarySetup : context.framework.IsolatedBoundarySetup)
    (stationaryLocalSetup : context.framework.StationaryFlowLocalSetup)
    (stationaryCalculation : context.framework.StationaryFlowCalculation)
    (magneticLocalSetup : context.framework.MagneticSystemLocalSetup)
    (magneticFailureCalculation :
      context.framework.MagneticOrdinaryFailureCalculation)
    (magneticModifiedCalculation :
      context.framework.MagneticModifiedReversalCalculation)
    (coriolisSetup : context.framework.CoriolisSystemSetup)
    (coriolisCalculation :
      context.framework.CoriolisQualificationCalculation)
    (scopeLocalSetup : context.framework.PartIScopeLocalSetup)
    (scopeAssessment : context.framework.PartIScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have thermodynamic :=
    thermodynamic_scope_route_is_semantically_realized
      context transportSetup positivityCalculation thermodynamicAssessment
  have chemical :=
    chemical_detailed_balance_analogy_route_is_semantically_realized
      context chemicalSetup chemicalReversible chemicalNearEquilibrium
        balanceCalculation linearizationCalculation
  have fluctuation :=
    fluctuation_reciprocity_route_is_semantically_realized
      context fluctuationSetup regressionAssumption correlationCalculation
        coefficientIdentification reciprocityCalculation
  have crystal :=
    crystal_spiral_assessment_route_is_semantically_realized
      context fluctuation crystalSetup spiralNullEvidence
        principalAxisCalculation
  have approximation :=
    regression_approximation_scope_route_is_semantically_realized
      context approximationSetup approximationCalculation
  have dissipation :=
    dissipation_variational_principle_route_is_semantically_realized
      context fluctuation dissipationLocalSetup potentialCalculation
        variationalCalculation isolatedBoundarySetup
  have stationary :=
    stationary_flow_route_is_semantically_realized
      context fluctuation dissipation stationaryLocalSetup
        stationaryCalculation
  have magnetic :=
    magnetic_and_rotating_exceptions_route_is_semantically_realized
      context fluctuation dissipation magneticLocalSetup
        magneticFailureCalculation magneticModifiedCalculation coriolisSetup
          coriolisCalculation
  have scope :=
    part_i_scope_route_is_semantically_realized
      context fluctuation crystal scopeLocalSetup scopeAssessment
  intro routeId routeMem
  simp [RoutedArgument.routeIds, routedArgument, routes] at routeMem
  rcases routeMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact thermodynamic
  · exact chemical
  · exact fluctuation
  · exact crystal
  · exact approximation
  · exact dissipation
  · exact stationary
  · exact magnetic
  · exact scope

/-- No completed route certificate is needed to cover a route identifier. -/
theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (transportSetup : context.framework.CoupledTransportSetup)
    (positivityCalculation :
      context.framework.ThermodynamicPositivityCalculation)
    (thermodynamicAssessment :
      context.framework.ThermodynamicInsufficiencyAssessment)
    (chemicalSetup : context.framework.ChemicalTriangleSetup)
    (chemicalReversible :
      context.framework.MicroscopicReversibility
        context.framework.chemicalTriangle)
    (chemicalNearEquilibrium :
      context.framework.nearEquilibrium context.framework.chemicalTriangle)
    (balanceCalculation :
      context.framework.ChemicalDetailedBalanceCalculation)
    (linearizationCalculation :
      context.framework.ChemicalLinearizationCalculation)
    (fluctuationSetup : context.framework.FluctuationRegressionSetup)
    (regressionAssumption : context.framework.RegressionAssumption)
    (correlationCalculation :
      context.framework.CorrelationSymmetryCalculation)
    (coefficientIdentification :
      context.framework.correlationIdentifiesAntisymmetricCoefficient
        context.framework.selectedCorrelation
        context.framework.antisymmetricCoefficient)
    (reciprocityCalculation : context.framework.HeatReciprocityCalculation)
    (crystalSetup : context.framework.CrystalSpiralPredictionSetup)
    (spiralNullEvidence : context.framework.SpiralNullEvidence)
    (principalAxisCalculation :
      context.framework.PrincipalAxisConsequenceCalculation)
    (approximationSetup : context.framework.RegressionApproximationSetup)
    (approximationCalculation :
      context.framework.RegressionApproximationCalculation)
    (dissipationLocalSetup : context.framework.DissipationLocalSetup)
    (potentialCalculation :
      context.framework.DissipationPotentialCalculation)
    (variationalCalculation : context.framework.VariationalCalculation)
    (isolatedBoundarySetup : context.framework.IsolatedBoundarySetup)
    (stationaryLocalSetup : context.framework.StationaryFlowLocalSetup)
    (stationaryCalculation : context.framework.StationaryFlowCalculation)
    (magneticLocalSetup : context.framework.MagneticSystemLocalSetup)
    (magneticFailureCalculation :
      context.framework.MagneticOrdinaryFailureCalculation)
    (magneticModifiedCalculation :
      context.framework.MagneticModifiedReversalCalculation)
    (coriolisSetup : context.framework.CoriolisSystemSetup)
    (coriolisCalculation :
      context.framework.CoriolisQualificationCalculation)
    (scopeLocalSetup : context.framework.PartIScopeLocalSetup)
    (scopeAssessment : context.framework.PartIScopeAssessment) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have routesCertified :=
    all_routes_are_semantically_realizable context transportSetup
      positivityCalculation thermodynamicAssessment chemicalSetup
        chemicalReversible chemicalNearEquilibrium balanceCalculation
          linearizationCalculation fluctuationSetup regressionAssumption
            correlationCalculation coefficientIdentification
              reciprocityCalculation crystalSetup spiralNullEvidence
                principalAxisCalculation approximationSetup
                  approximationCalculation dissipationLocalSetup
                    potentialCalculation variationalCalculation
                      isolatedBoundarySetup stationaryLocalSetup
                          stationaryCalculation magneticLocalSetup
                            magneticFailureCalculation
                              magneticModifiedCalculation coriolisSetup
                                coriolisCalculation scopeLocalSetup
                                  scopeAssessment
  intro routeId
  cases routeId with
  | thermodynamicScope =>
      exact routesCertified .thermodynamicScope (by native_decide)
  | chemicalDetailedBalanceAnalogy =>
      exact routesCertified .chemicalDetailedBalanceAnalogy
        (by native_decide)
  | fluctuationReciprocity =>
      exact routesCertified .fluctuationReciprocity (by native_decide)
  | crystalSpiralAssessment =>
      exact routesCertified .crystalSpiralAssessment (by native_decide)
  | regressionApproximationScope =>
      exact routesCertified .regressionApproximationScope (by native_decide)
  | dissipationVariationalPrinciple =>
      exact routesCertified .dissipationVariationalPrinciple
        (by native_decide)
  | stationaryFlow =>
      exact routesCertified .stationaryFlow (by native_decide)
  | magneticAndRotatingExceptions =>
      exact routesCertified .magneticAndRotatingExceptions (by native_decide)
  | partIScope =>
      exact routesCertified .partIScope (by native_decide)

end SemanticContext

end PhysicsLogic.Papers.Onsager1931
