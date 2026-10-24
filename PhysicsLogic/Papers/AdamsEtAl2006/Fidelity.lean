import PhysicsLogic.Papers.AdamsEtAl2006.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for AdamsEtAl2006

Global crossing versus a crossing point, scalar-EFT background fluctuations, infrared regulators, contour closure, nontrivial cross sections, strict positivity, and the obstruction from massless graviton poles remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.AdamsEtAl2006

open PhysicsLogic.Logic

namespace Fidelity

open PaperFramework.Countermodels

def backgroundSetupDependencySteps : List StepId :=
  [.deriveControlledBackground, .stateScalarSetup, .stateBackgroundLocalData]

def fluctuationEquationDependencySteps : List StepId :=
  [.deriveFluctuationEquation, .deriveControlledBackground, .stateScalarSetup,
   .stateBackgroundLocalData, .assumeWrongSign, .supplySuperluminalBackgroundCalculation]

def superluminalityDependencySteps : List StepId :=
  [.deriveSuperluminality, .deriveControlledBackground, .stateScalarSetup,
   .stateBackgroundLocalData, .assumeWrongSign, .supplySuperluminalBackgroundCalculation]

def causalityFailureDependencySteps : List StepId :=
  [.diagnoseCausalityFailure, .deriveSuperluminality, .deriveControlledBackground,
   .stateScalarSetup, .stateBackgroundLocalData, .assumeWrongSign,
   .supplySuperluminalBackgroundCalculation, .supplyCausalityDiagnosis]

def localEvolutionObstructionDependencySteps : List StepId :=
  [.diagnoseLocalEvolutionObstruction, .deriveSuperluminality,
   .deriveControlledBackground, .stateScalarSetup, .stateBackgroundLocalData,
   .assumeWrongSign, .supplySuperluminalBackgroundCalculation, .supplyCausalityDiagnosis]

def infraredPathologyDependencySteps : List StepId :=
  [.assembleInfraredPathology, .deriveControlledBackground, .stateScalarSetup,
   .stateBackgroundLocalData, .assumeWrongSign, .deriveFluctuationEquation,
   .supplySuperluminalBackgroundCalculation, .deriveSuperluminality,
   .diagnoseCausalityFailure, .supplyCausalityDiagnosis,
   .diagnoseLocalEvolutionObstruction]

def positiveIntegralDependencySteps : List StepId :=
  [.derivePositiveIntegral, .stateForwardSetup, .supplyOpticalTheoremCalculation,
   .supplyPositiveIntegralCalculation]

def coefficientPositivityDependencySteps : List StepId :=
  [.deriveCoefficientPositivity, .stateForwardSetup, .performDispersionCalculation,
   .supplyOpticalTheoremCalculation, .derivePositiveIntegral,
   .supplyPositiveIntegralCalculation, .supplySumRuleSignCalculation]

def regulatedWrongSignDependencySteps : List StepId :=
  [.deriveRegulatedWrongSign, .assumeWrongSign, .supplyWrongSignRegimeTransport]

def completionObstructionDependencySteps : List StepId :=
  [.deriveCompletionObstruction, .deriveRegulatedWrongSign, .assumeWrongSign,
   .supplyWrongSignRegimeTransport, .stateCompletionPrinciple,
   .supplyCompletionDispersiveCalculation, .supplySignConflict,
   .supplyObstructionCalculation]

def infraredAlternativesDependencySteps : List StepId :=
  [.deriveInfraredAlternatives, .assembleInfraredPathology, .deriveControlledBackground,
   .stateScalarSetup, .stateBackgroundLocalData, .assumeWrongSign,
   .deriveFluctuationEquation, .supplySuperluminalBackgroundCalculation,
   .deriveSuperluminality, .diagnoseCausalityFailure, .supplyCausalityDiagnosis,
   .diagnoseLocalEvolutionObstruction, .deriveCompletionObstruction,
   .deriveRegulatedWrongSign, .supplyWrongSignRegimeTransport,
   .stateCompletionPrinciple, .supplyCompletionDispersiveCalculation,
   .supplySignConflict, .supplyObstructionCalculation,
   .supplyInfraredAlternativesCalculation]

def completeResultDependencySteps : List StepId :=
  [.assembleCompleteResult, .assembleInfraredPathology, .deriveControlledBackground,
   .stateScalarSetup, .stateBackgroundLocalData, .assumeWrongSign,
   .deriveFluctuationEquation, .supplySuperluminalBackgroundCalculation,
   .deriveSuperluminality, .diagnoseCausalityFailure, .supplyCausalityDiagnosis,
   .diagnoseLocalEvolutionObstruction, .deriveCoefficientPositivity, .stateForwardSetup,
   .performDispersionCalculation, .supplyOpticalTheoremCalculation,
   .derivePositiveIntegral, .supplyPositiveIntegralCalculation,
   .supplySumRuleSignCalculation, .deriveCompletionObstruction,
   .deriveRegulatedWrongSign, .supplyWrongSignRegimeTransport,
   .stateCompletionPrinciple, .supplyCompletionDispersiveCalculation,
   .supplySignConflict, .supplyObstructionCalculation, .deriveInfraredAlternatives,
   .supplyInfraredAlternativesCalculation, .assessApplicationsAndScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .scalarSetup, expectedSteps := [.stateScalarSetup] },
   { claim := .backgroundLocalData, expectedSteps := [.stateBackgroundLocalData] },
   { claim := .backgroundSetup, expectedSteps := backgroundSetupDependencySteps },
   { claim := .wrongSign, expectedSteps := [.assumeWrongSign] },
   { claim := .backgroundCalculation, expectedSteps := [.supplySuperluminalBackgroundCalculation] },
   { claim := .fluctuationEquation, expectedSteps := fluctuationEquationDependencySteps },
   { claim := .superluminality, expectedSteps := superluminalityDependencySteps },
   { claim := .causalityDiagnosis, expectedSteps := [.supplyCausalityDiagnosis] },
   { claim := .causalityFailure, expectedSteps := causalityFailureDependencySteps },
   { claim := .localEvolutionObstruction, expectedSteps := localEvolutionObstructionDependencySteps },
   { claim := .infraredPathology, expectedSteps := infraredPathologyDependencySteps },
   { claim := .forwardSetup, expectedSteps := [.stateForwardSetup] },
   { claim := .dispersionCalculation, expectedSteps := [.performDispersionCalculation] },
   { claim := .opticalCalculation, expectedSteps := [.supplyOpticalTheoremCalculation] },
   { claim := .positiveIntegralCalculation, expectedSteps := [.supplyPositiveIntegralCalculation] },
   { claim := .positiveIntegral, expectedSteps := positiveIntegralDependencySteps },
   { claim := .signCalculation, expectedSteps := [.supplySumRuleSignCalculation] },
   { claim := .coefficientPositivity, expectedSteps := coefficientPositivityDependencySteps },
   { claim := .completionPrinciple, expectedSteps := [.stateCompletionPrinciple] },
   { claim := .wrongSignTransport, expectedSteps := [.supplyWrongSignRegimeTransport] },
   { claim := .regulatedWrongSign, expectedSteps := regulatedWrongSignDependencySteps },
   { claim := .completionCalculation, expectedSteps := [.supplyCompletionDispersiveCalculation] },
   { claim := .signConflict, expectedSteps := [.supplySignConflict] },
   { claim := .obstructionCalculation, expectedSteps := [.supplyObstructionCalculation] },
   { claim := .completionObstruction, expectedSteps := completionObstructionDependencySteps },
   { claim := .alternativesCalculation, expectedSteps := [.supplyInfraredAlternativesCalculation] },
   { claim := .infraredAlternatives, expectedSteps := infraredAlternativesDependencySteps },
   { claim := .applicationScope, expectedSteps := [.assessApplicationsAndScope] },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .scalarSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .backgroundLocalData,
     expectedStatuses := [.controlledApproximation] },
   { claim := .backgroundSetup,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .wrongSign,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .backgroundCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .fluctuationEquation,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .physicalPrinciple] },
   { claim := .superluminality,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .physicalPrinciple] },
   { claim := .causalityDiagnosis,
     expectedStatuses := [.paperDerivation] },
   { claim := .causalityFailure,
     expectedStatuses := [.interpretiveInference, .paperDerivation, .controlledApproximation, .physicalPrinciple] },
   { claim := .localEvolutionObstruction,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .physicalPrinciple] },
   { claim := .infraredPathology,
     expectedStatuses := [.interpretiveInference, .paperDerivation, .controlledApproximation, .physicalPrinciple] },
   { claim := .forwardSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .dispersionCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .opticalCalculation,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .positiveIntegralCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .positiveIntegral,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .physicalPrinciple] },
   { claim := .signCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .coefficientPositivity,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .physicalPrinciple] },
   { claim := .completionPrinciple,
     expectedStatuses := [.physicalPrinciple] },
   { claim := .wrongSignTransport,
     expectedStatuses := [.deformationArgument] },
   { claim := .regulatedWrongSign,
     expectedStatuses := [.deformationArgument, .physicalPrinciple] },
   { claim := .completionCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .signConflict,
     expectedStatuses := [.paperDerivation] },
   { claim := .obstructionCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .completionObstruction,
     expectedStatuses := [.paperDerivation, .deformationArgument, .physicalPrinciple] },
   { claim := .alternativesCalculation,
     expectedStatuses := [.interpretiveInference] },
   { claim := .infraredAlternatives,
     expectedStatuses := [.interpretiveInference, .paperDerivation, .controlledApproximation, .physicalPrinciple, .deformationArgument] },
   { claim := .applicationScope,
     expectedStatuses := [.openObligation] },
   { claim := .completeResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation, .controlledApproximation, .physicalPrinciple, .deformationArgument, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .backgroundSuperluminality, expectedRoutes := [] },
   { route := .forwardAmplitudePositivity, expectedRoutes := [] },
   { route := .uvCompletionObstruction, expectedRoutes := [.backgroundSuperluminality] },
   { route := .applicationsAndScope, expectedRoutes := [.backgroundSuperluminality, .forwardAmplitudePositivity, .uvCompletionObstruction] }]

inductive BoundaryId where
  | crossingPointNotCrossingEvenness
  | stableVacuumNotNoSuperluminalBackground
  | wrongSignNotFluctuationCalculation
  | analyticityNotInfraredRegulator
  | analyticityNotClosedContour
  | nonnegativeCrossSectionNotStrictPositivity
  | nongravitationalResultNotMasslessGravityExtension
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .crossingPointNotCrossingEvenness =>
      PaperFidelity.Separates
        (crossingPointOnlyAmplitude 2 = crossingPointOnlyAmplitude (4 - 2))
        (∀ s : Complex, crossingPointOnlyAmplitude s = crossingPointOnlyAmplitude (4 - s))
  | .stableVacuumNotNoSuperluminalBackground =>
      PaperFidelity.Separates
        (HasStableTrivialVacuumAt stableVacuumWithSuperluminalBackground ∧ HasControlledConstantGradientBackgroundAt stableVacuumWithSuperluminalBackground ∧ HasWrongSignLeadingInteractionAt stableVacuumWithSuperluminalBackground ∧ HasGoldstoneFluctuationEquationAt stableVacuumWithSuperluminalBackground)
        (¬HasSuperluminalBackgroundConeAt stableVacuumWithSuperluminalBackground)
  | .wrongSignNotFluctuationCalculation =>
      PaperFidelity.Separates
        (HasStableTrivialVacuumAt wrongSignWithoutFluctuationEquation ∧ HasControlledConstantGradientBackgroundAt wrongSignWithoutFluctuationEquation ∧ HasWrongSignLeadingInteractionAt wrongSignWithoutFluctuationEquation)
        (HasGoldstoneFluctuationEquationAt wrongSignWithoutFluctuationEquation)
  | .analyticityNotInfraredRegulator =>
      PaperFidelity.Separates
        (HasForwardAnalyticityAt analyticForwardAmplitudeWithoutInfraredRegulator)
        (HasRegulatedForwardSetupAt analyticForwardAmplitudeWithoutInfraredRegulator)
  | .analyticityNotClosedContour =>
      PaperFidelity.Separates
        (HasForwardAnalyticityAt analyticForwardAmplitudeWithoutInfraredRegulator)
        (HasClosedFroissartContourAt analyticForwardAmplitudeWithoutInfraredRegulator)
  | .nonnegativeCrossSectionNotStrictPositivity =>
      PaperFidelity.Separates
        (HasRegulatedForwardSetupAt regulatedForwardChannelWithoutInteraction ∧ HasForwardAnalyticityAt regulatedForwardChannelWithoutInteraction ∧ HasClosedFroissartContourAt regulatedForwardChannelWithoutInteraction ∧ HasNonnegativeOpticalCrossSectionAt regulatedForwardChannelWithoutInteraction)
        (HasStrictPowerCorrectedForwardPositivityAt regulatedForwardChannelWithoutInteraction)
  | .nongravitationalResultNotMasslessGravityExtension =>
      PaperFidelity.Separates
        (HasNonGravitationalForwardResultAt nonGravitationalResultWithMasslessGravitonPole ∧ HasMasslessGravitonForwardPoleAt nonGravitationalResultWithMasslessGravitonPole)
        (HasGravitationalForwardExtensionAt nonGravitationalResultWithMasslessGravitonPole)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 1700000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | crossingPointNotCrossingEvenness =>
      exact crossing_point_agreement_does_not_supply_crossing_evenness
  | stableVacuumNotNoSuperluminalBackground =>
      exact by have w := stable_trivial_vacuum_does_not_exclude_background_superluminality; exact ⟨⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1⟩, fun excluded => excluded w.2.2.2.2⟩
  | wrongSignNotFluctuationCalculation =>
      exact by have w := a_wrong_sign_does_not_by_itself_supply_the_background_calculation; exact ⟨⟨w.1, w.2.1, w.2.2.1⟩, w.2.2.2⟩
  | analyticityNotInfraredRegulator =>
      exact by have w := forward_analyticity_without_an_ir_regulator_need_not_close_the_argument; exact ⟨w.1, w.2.1⟩
  | analyticityNotClosedContour =>
      exact by have w := forward_analyticity_without_an_ir_regulator_need_not_close_the_argument; exact ⟨w.1, w.2.2⟩
  | nonnegativeCrossSectionNotStrictPositivity =>
      exact by have w := nonnegative_cross_sections_without_interaction_do_not_give_strictness; exact ⟨⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1⟩, w.2.2.2.2⟩
  | nongravitationalResultNotMasslessGravityExtension =>
      exact by have w := the_non_gravitational_forward_argument_does_not_cover_massless_gravity; exact ⟨⟨w.1, w.2.1⟩, w.2.2⟩

theorem fidelity_certificate
    {T : AdamsTypes}
    (context : SemanticContext T)
    (backgroundSuperluminality : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .backgroundSuperluminality)
    (forwardAmplitudePositivity : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .forwardAmplitudePositivity)
    (uvCompletionObstruction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .uvCompletionObstruction)
    (applicationsAndScope : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .applicationsAndScope)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | backgroundSuperluminality => exact backgroundSuperluminality
  | forwardAmplitudePositivity => exact forwardAmplitudePositivity
  | uvCompletionObstruction => exact uvCompletionObstruction
  | applicationsAndScope => exact applicationsAndScope

end Fidelity

end PhysicsLogic.Papers.AdamsEtAl2006
