import PhysicsLogic.Papers.Kennard1927.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Kennard's 1927 Quantum-Spread Argument

Transformation-amplitude probability, doubled-variance precision, Gaussian
saturation, the independently calculated general inequality, alternative exact
observations, limited joint observation, and classical packet motion differ.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Kennard1927

open PhysicsLogic.Logic

namespace Fidelity

def dualProbabilityDependencySteps : List StepId :=
  [.deriveDualProbability, .stateTransformationSetup,
    .supplyTransformationCalculation]

def precisionSetupDependencySteps : List StepId :=
  [.assemblePrecisionSetup] ++ dualProbabilityDependencySteps ++
    [.statePrecisionLocalSetup]

def gaussianSetupDependencySteps : List StepId :=
  [.assembleGaussianSetup] ++ precisionSetupDependencySteps ++
    [.stateGaussianLocalSetup]

def gaussianEqualityDependencySteps : List StepId :=
  [.deriveGaussianResult] ++ gaussianSetupDependencySteps ++
    [.supplyGaussianCalculation]

def generalInequalityDependencySteps : List StepId :=
  [.deriveGeneralResult] ++ precisionSetupDependencySteps ++
    [.supplyPositivityCalculation]

def alternativeExactObservationSetupDependencySteps : List StepId :=
  [.assembleAlternativeSetup] ++ dualProbabilityDependencySteps ++
    [.stateAlternativeLocalSetup]

def alternativeExactObservationDependencySteps : List StepId :=
  [.deriveAlternativeResult] ++
    alternativeExactObservationSetupDependencySteps ++
    [.supplyAlternativeCalculation]

def limitedJointObservationDependencySteps : List StepId :=
  [.deriveJointResult] ++ generalInequalityDependencySteps ++
    [.stateJointSetup, .supplyJointCalculation]

def simpleMotionDependencySteps : List StepId :=
  [.deriveSimpleResult, .stateSimpleSetup, .supplySimpleCalculation]

def operatorScopeDependencySteps : List StepId :=
  [.deriveScopeResult, .supplyScopeCalculation]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .transformationSetup,
     expectedSteps := [.stateTransformationSetup] },
   { claim := .transformationCalculation,
     expectedSteps := [.supplyTransformationCalculation] },
   { claim := .dualProbability,
     expectedSteps := dualProbabilityDependencySteps },
   { claim := .precisionLocalSetup,
     expectedSteps := [.statePrecisionLocalSetup] },
   { claim := .precisionSetup, expectedSteps := precisionSetupDependencySteps },
   { claim := .gaussianLocalSetup,
     expectedSteps := [.stateGaussianLocalSetup] },
   { claim := .gaussianSetup, expectedSteps := gaussianSetupDependencySteps },
   { claim := .gaussianCalculation,
     expectedSteps := [.supplyGaussianCalculation] },
   { claim := .gaussianResult,
     expectedSteps := gaussianEqualityDependencySteps },
   { claim := .positivityCalculation,
     expectedSteps := [.supplyPositivityCalculation] },
   { claim := .generalResult,
     expectedSteps := generalInequalityDependencySteps },
   { claim := .sharedResult,
     expectedSteps := [.realizeSharedResult] ++
       generalInequalityDependencySteps },
   { claim := .alternativeLocalSetup,
     expectedSteps := [.stateAlternativeLocalSetup] },
   { claim := .alternativeSetup,
     expectedSteps := alternativeExactObservationSetupDependencySteps },
   { claim := .alternativeCalculation,
     expectedSteps := [.supplyAlternativeCalculation] },
   { claim := .alternativeResult,
     expectedSteps := alternativeExactObservationDependencySteps },
   { claim := .jointSetup, expectedSteps := [.stateJointSetup] },
   { claim := .jointCalculation,
     expectedSteps := [.supplyJointCalculation] },
   { claim := .jointResult,
     expectedSteps := limitedJointObservationDependencySteps },
   { claim := .simpleSetup, expectedSteps := [.stateSimpleSetup] },
   { claim := .simpleCalculation,
     expectedSteps := [.supplySimpleCalculation] },
   { claim := .simpleResult, expectedSteps := simpleMotionDependencySteps },
   { claim := .scopeCalculation,
     expectedSteps := [.supplyScopeCalculation] },
   { claim := .scopeResult, expectedSteps := operatorScopeDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .transformationSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .transformationCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .dualProbability,
     expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .precisionLocalSetup, expectedStatuses := [.definition] },
   { claim := .precisionSetup,
     expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple,
       .definition] },
   { claim := .gaussianLocalSetup, expectedStatuses := [.definition] },
   { claim := .gaussianSetup,
     expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple,
       .definition] },
   { claim := .gaussianCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .gaussianResult,
     expectedStatuses := [.paperDerivation, .logicalRule,
       .physicalPrinciple, .definition] },
   { claim := .positivityCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .generalResult,
     expectedStatuses := [.paperDerivation, .logicalRule,
       .physicalPrinciple, .definition] },
   { claim := .sharedResult,
     expectedStatuses := [.paperDerivation, .logicalRule,
       .physicalPrinciple, .definition] },
   { claim := .alternativeLocalSetup,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .alternativeSetup,
     expectedStatuses := [.logicalRule, .paperDerivation,
       .physicalPrinciple] },
   { claim := .alternativeCalculation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .alternativeResult,
     expectedStatuses := [.interpretiveInference, .logicalRule,
       .paperDerivation, .physicalPrinciple] },
   { claim := .jointSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .jointCalculation, expectedStatuses := [.authorExpectation] },
   { claim := .jointResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation,
       .logicalRule, .physicalPrinciple, .definition, .authorExpectation] },
   { claim := .simpleSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .simpleCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .simpleResult,
     expectedStatuses := [.interpretiveInference, .physicalPrinciple,
       .paperDerivation] },
   { claim := .scopeCalculation, expectedStatuses := [.authorExpectation] },
   { claim := .scopeResult,
     expectedStatuses := [.interpretiveInference, .authorExpectation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .transformationProbability, expectedRoutes := [] },
   { route := .precisionDefinitions,
     expectedRoutes := [.transformationProbability] },
   { route := .gaussianMinimum, expectedRoutes := [.precisionDefinitions] },
   { route := .generalInequality,
     expectedRoutes := [.precisionDefinitions] },
   { route := .alternativeExactObservations,
     expectedRoutes := [.transformationProbability] },
   { route := .jointLimitedObservation,
     expectedRoutes := [.generalInequality] },
   { route := .simpleMotionAndScope, expectedRoutes := [] }]

open KennardFramework.Countermodels

inductive BoundaryId where
  | gaussianSaturationNotGeneralAmplitudeInequality
  | dualProbabilityCurvesNotJointExactObservation
  | alternativeExactObservationsNotJointObservation
  | namedProbabilityCurveNotSquareModulusFormula
  | stateDispersionBoundNotMeasurementDisturbance
  | classicalPacketCenterNotZeroCoordinateSpread
  | classicalPacketCenterNotZeroMomentumSpread
  | gaussianSaturationNotCompletedGeneralFactorization
  | coordinateDensityNotPhaseCurrent
  | gaussianDensityNotDerivativeEnergy
  | gaussianDensityNotZeroRemainder
  | kennardPrecisionNotRms
  | unmatchedReferenceMeanNotZeroFactorCurrent
  | literalPrintedPhaseNotPrintedWidthCorrection
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .gaussianSaturationNotGeneralAmplitudeInequality =>
      PaperFidelity.Separates
        gaussianWithoutGeneralFactorization.GaussianSaturatesBound
        gaussianWithoutGeneralFactorization.GeneralInequalityEstablished
  | .dualProbabilityCurvesNotJointExactObservation =>
      PaperFidelity.Separates
        alternativeButNotJointExactObservations.HasDualProbabilityCurves
        alternativeButNotJointExactObservations.HasJointExactObservation
  | .alternativeExactObservationsNotJointObservation =>
      PaperFidelity.Separates
        alternativeButNotJointExactObservations.HasAlternativeExactObservations
        alternativeButNotJointExactObservations.HasJointExactObservation
  | .namedProbabilityCurveNotSquareModulusFormula =>
      PaperFidelity.Separates wrongSquareModulusDensity.HasGeneratedCurveData
        wrongSquareModulusDensity.RetainsSquareModulusDensity
  | .stateDispersionBoundNotMeasurementDisturbance =>
      PaperFidelity.Separates
        dispersionWithoutDisturbanceAnalysis.HasStateDispersionBound
        dispersionWithoutDisturbanceAnalysis.HasObservedDisturbance
  | .classicalPacketCenterNotZeroCoordinateSpread =>
      PaperFidelity.Separates
        classicalCenterWithQuantumSpread.CenterFollowsClassicalMotion
        (classicalCenterWithQuantumSpread.initialCoordinatePrecisionUnits = 0)
  | .classicalPacketCenterNotZeroMomentumSpread =>
      PaperFidelity.Separates
        classicalCenterWithQuantumSpread.CenterFollowsClassicalMotion
        (classicalCenterWithQuantumSpread.initialMomentumPrecisionUnits = 0)
  | .gaussianSaturationNotCompletedGeneralFactorization =>
      PaperFidelity.Separates
        gaussianWithoutGeneralFactorization.GaussianSaturatesBound
        (gaussianWithoutGeneralFactorization.generalAmplitudeCases ≤
          gaussianWithoutGeneralFactorization.factorizedAmplitudeCases)
  | .coordinateDensityNotPhaseCurrent =>
      PaperFidelity.Separates
        (NormalizedAmplitude (gaussianControlAmplitude 0 0) ∧
          NormalizedAmplitude (gaussianControlAmplitude 0 1) ∧
          ∀ q, Complex.normSq (gaussianControlAmplitude 0 0 q) =
            Complex.normSq (gaussianControlAmplitude 0 1 q))
        (gaussianControlCurrent 0 0 = gaussianControlCurrent 0 1)
  | .gaussianDensityNotDerivativeEnergy =>
      PaperFidelity.Separates
        (NormalizedAmplitude (gaussianControlAmplitude 0 0) ∧
          NormalizedAmplitude (gaussianControlAmplitude 1 0) ∧
          ∀ q, Complex.normSq (gaussianControlAmplitude 0 0 q) =
            Complex.normSq (gaussianControlAmplitude 1 0 q))
        (gaussianControlDerivativeEnergy 0 0 = gaussianControlDerivativeEnergy 1 0)
  | .gaussianDensityNotZeroRemainder =>
      PaperFidelity.Separates
        (NormalizedAmplitude (gaussianControlAmplitude 1 0))
        (gaussianControlRemainder 1 = 0)
  | .kennardPrecisionNotRms =>
      PaperFidelity.Separates
        (AmplitudeMeanFormula (gaussianControlAmplitude 0 0) 0 ∧
          AmplitudePrecisionFormula (gaussianControlAmplitude 0 0) 0 1)
        ((1 : Real) ^ 2 = ∫ q : Real,
          q ^ 2 * Complex.normSq (gaussianControlAmplitude 0 0 q))
  | .unmatchedReferenceMeanNotZeroFactorCurrent =>
      PaperFidelity.Separates
        (NormalizedAmplitude (gaussianControlAmplitude 0 1) ∧
          ∀ q, gaussianControlAmplitude 0 1 q =
            (gaussianControlAmplitude 0 1 q / gaussianControlReference q) *
              gaussianControlReference q)
        (gaussianControlFactorCurrent 0 1 = 0)
  | .literalPrintedPhaseNotPrintedWidthCorrection =>
      PaperFidelity.Separates
        (NormalizedAmplitude (gaussianControlAmplitude ((2 : Real) ^ 2) 0) ∧
          gaussianControlCurrent ((2 : Real) ^ 2) 0 = 0)
        (2 * gaussianControlDerivativeEnergy ((2 : Real) ^ 2) 0 =
          1 + 4 * (2 : Real) ^ 2)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 65000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | gaussianSaturationNotGeneralAmplitudeInequality =>
      exact gaussian_equality_does_not_establish_general_inequality
  | dualProbabilityCurvesNotJointExactObservation =>
      exact
        ⟨dual_probability_curves_do_not_make_exact_observations_joint.1,
          dual_probability_curves_do_not_make_exact_observations_joint.2.2⟩
  | alternativeExactObservationsNotJointObservation =>
      exact
        ⟨dual_probability_curves_do_not_make_exact_observations_joint.2.1,
          dual_probability_curves_do_not_make_exact_observations_joint.2.2⟩
  | namedProbabilityCurveNotSquareModulusFormula =>
      exact named_probability_curve_generation_does_not_supply_density_formula
  | stateDispersionBoundNotMeasurementDisturbance =>
      exact a_state_dispersion_formula_does_not_supply_measurement_disturbance
  | classicalPacketCenterNotZeroCoordinateSpread =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        ReducedPacketMotionReadout.CenterFollowsClassicalMotion,
        classicalCenterWithQuantumSpread]
  | classicalPacketCenterNotZeroMomentumSpread =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        ReducedPacketMotionReadout.CenterFollowsClassicalMotion,
        classicalCenterWithQuantumSpread]
  | gaussianSaturationNotCompletedGeneralFactorization =>
      norm_num [countermodelMatrix, PaperFidelity.Separates,
        ReducedKennardPrecisionReadout.GaussianSaturatesBound,
        gaussianWithoutGeneralFactorization]
  | coordinateDensityNotPhaseCurrent =>
      exact same_coordinate_density_does_not_fix_momentum_current
  | gaussianDensityNotDerivativeEnergy =>
      exact gaussian_coordinate_density_does_not_fix_derivative_energy
  | gaussianDensityNotZeroRemainder =>
      exact normalized_gaussian_density_does_not_force_zero_remainder
  | kennardPrecisionNotRms =>
      exact kennard_precision_is_not_the_variance_or_rms
  | unmatchedReferenceMeanNotZeroFactorCurrent =>
      exact gaussian_factorization_with_wrong_reference_mean_does_not_cancel_current
  | literalPrintedPhaseNotPrintedWidthCorrection =>
      exact literal_printed_phase_square_does_not_give_printed_width_correction

theorem fidelity_certificate
    {T : KennardTypes}
    (context : SemanticContext T)
    (transformationSetup : context.framework.TransformationProbabilitySetup)
    (transformationCalculation :
      context.framework.TransformationProbabilityCalculation)
    (precisionLocalSetup : context.framework.PrecisionLocalSetup)
    (gaussianLocalSetup : context.framework.GaussianMinimumLocalSetup)
    (gaussianCalculation : context.framework.GaussianMinimumCalculation)
    (positivityCalculation : context.framework.GeneralPositivityCalculation)
    (alternativeLocalSetup :
      context.framework.AlternativeExactObservationLocalSetup)
    (alternativeCalculation :
      context.framework.AlternativeExactObservationCalculation)
    (jointSetup : context.framework.JointLimitedObservationSetup)
    (jointCalculation :
      context.framework.JointObservationInterpretationCalculation)
    (simpleSetup : context.framework.SimpleMotionSetup)
    (simpleCalculation : context.framework.SimpleMotionCalculation)
    (scopeCalculation : context.framework.NoncommutativeScopeCalculation) :
    PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route routeMem
  have routeIdMem : route.id ∈ routedArgument.routeIds :=
    List.mem_map_of_mem routeMem
  exact context.route_semantic_realization_is_exhaustive transformationSetup
    transformationCalculation precisionLocalSetup gaussianLocalSetup
      gaussianCalculation positivityCalculation alternativeLocalSetup
        alternativeCalculation jointSetup jointCalculation simpleSetup
          simpleCalculation scopeCalculation route.id routeIdMem

end Fidelity

end PhysicsLogic.Papers.Kennard1927
