import PhysicsLogic.Papers.CallanMaldacena1996.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for CallanMaldacena1996

Extremal area and D-brane state counting, printed near-extremal formulas, independent entropy addition, Hawking temperature, radiation normalization, and information-resolution scope remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.CallanMaldacena1996

open PhysicsLogic.Logic

namespace Fidelity

open ExtremalEntropyFormulaReadout.Countermodels
open NearExtremalEntropyFormulaReadout.Countermodels
open Framework.Countermodels

def extremalGravitySourceFormulaDependencySteps : List StepId :=
  [.retainExtremalGravitySourceFormula, .stateExtremalGravity]

def extremalGravityEntropyDependencySteps : List StepId :=
  [.deriveExtremalGravity, .stateExtremalGravity, .retainExtremalGravitySourceFormula]

def extremalDbraneSourceFormulaDependencySteps : List StepId :=
  [.retainExtremalDbraneSourceFormula, .stateExtremalDbrane]

def extremalDbraneEntropyDependencySteps : List StepId :=
  [.deriveExtremalDbrane, .stateExtremalDbrane, .retainExtremalDbraneSourceFormula]

def extremalEntropyMatchDependencySteps : List StepId :=
  [.deriveExtremalMatch, .deriveExtremalGravity, .stateExtremalGravity,
   .retainExtremalGravitySourceFormula, .deriveExtremalDbrane, .stateExtremalDbrane,
   .retainExtremalDbraneSourceFormula, .stateExtremalComparison]

def nearGravitySourceFormulaDependencySteps : List StepId :=
  [.retainNearGravitySourceFormula, .stateNearGravity]

def nearGravityEntropyDependencySteps : List StepId :=
  [.deriveNearGravity, .stateNearGravity, .retainNearGravitySourceFormula]

def nearDbraneSourceFormulaDependencySteps : List StepId :=
  [.retainNearDbraneSourceFormula, .stateNearDbrane]

def nearDbraneEntropyDependencySteps : List StepId :=
  [.deriveNearDbrane, .stateNearDbrane, .retainNearDbraneSourceFormula]

def nearEntropyMatchDependencySteps : List StepId :=
  [.deriveNearMatch, .deriveNearGravity, .stateNearGravity,
   .retainNearGravitySourceFormula, .deriveNearDbrane, .stateNearDbrane,
   .retainNearDbraneSourceFormula, .stateNearComparison]

def thermalRadiationDependencySteps : List StepId :=
  [.deriveRadiation, .deriveNearDbrane, .stateNearDbrane,
   .retainNearDbraneSourceFormula, .stateRadiation]

def scopedConclusionDependencySteps : List StepId :=
  [.deriveScopedConclusion, .deriveExtremalMatch, .deriveExtremalGravity,
   .stateExtremalGravity, .retainExtremalGravitySourceFormula, .deriveExtremalDbrane,
   .stateExtremalDbrane, .retainExtremalDbraneSourceFormula, .stateExtremalComparison,
   .deriveNearMatch, .deriveNearGravity, .stateNearGravity,
   .retainNearGravitySourceFormula, .deriveNearDbrane, .stateNearDbrane,
   .retainNearDbraneSourceFormula, .stateNearComparison, .deriveRadiation,
   .stateRadiation, .stateScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .extremalGravityPremises, expectedSteps := [.stateExtremalGravity] },
   { claim := .extremalGravitySourceFormula, expectedSteps := extremalGravitySourceFormulaDependencySteps },
   { claim := .extremalGravityEntropy, expectedSteps := extremalGravityEntropyDependencySteps },
   { claim := .extremalDbranePremises, expectedSteps := [.stateExtremalDbrane] },
   { claim := .extremalDbraneSourceFormula, expectedSteps := extremalDbraneSourceFormulaDependencySteps },
   { claim := .extremalDbraneEntropy, expectedSteps := extremalDbraneEntropyDependencySteps },
   { claim := .extremalComparisonPremises, expectedSteps := [.stateExtremalComparison] },
   { claim := .extremalEntropyMatch, expectedSteps := extremalEntropyMatchDependencySteps },
   { claim := .nearGravityPremises, expectedSteps := [.stateNearGravity] },
   { claim := .nearGravitySourceFormula, expectedSteps := nearGravitySourceFormulaDependencySteps },
   { claim := .nearGravityEntropy, expectedSteps := nearGravityEntropyDependencySteps },
   { claim := .nearDbranePremises, expectedSteps := [.stateNearDbrane] },
   { claim := .nearDbraneSourceFormula, expectedSteps := nearDbraneSourceFormulaDependencySteps },
   { claim := .nearDbraneEntropy, expectedSteps := nearDbraneEntropyDependencySteps },
   { claim := .nearComparisonPremises, expectedSteps := [.stateNearComparison] },
   { claim := .nearEntropyMatch, expectedSteps := nearEntropyMatchDependencySteps },
   { claim := .radiationPremises, expectedSteps := [.stateRadiation] },
   { claim := .thermalRadiation, expectedSteps := thermalRadiationDependencySteps },
   { claim := .qualifications, expectedSteps := [.stateScope] },
   { claim := .scopedConclusion, expectedSteps := scopedConclusionDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .extremalGravityPremises, expectedStatuses := [.physicalPrinciple] },
   { claim := .extremalGravitySourceFormula, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .extremalGravityEntropy, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .extremalDbranePremises, expectedStatuses := [.physicalPrinciple] },
   { claim := .extremalDbraneSourceFormula, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .extremalDbraneEntropy, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .extremalComparisonPremises, expectedStatuses := [.physicalPrinciple] },
   { claim := .extremalEntropyMatch, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .nearGravityPremises, expectedStatuses := [.controlledApproximation] },
   { claim := .nearGravitySourceFormula, expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .nearGravityEntropy, expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .nearDbranePremises, expectedStatuses := [.authorExpectation] },
   { claim := .nearDbraneSourceFormula, expectedStatuses := [.paperDerivation, .authorExpectation] },
   { claim := .nearDbraneEntropy, expectedStatuses := [.paperDerivation, .authorExpectation] },
   { claim := .nearComparisonPremises, expectedStatuses := [.controlledApproximation] },
   { claim := .nearEntropyMatch, expectedStatuses := [.paperDerivation, .controlledApproximation, .authorExpectation] },
   { claim := .radiationPremises, expectedStatuses := [.controlledApproximation] },
   { claim := .thermalRadiation, expectedStatuses := [.paperDerivation, .authorExpectation, .controlledApproximation] },
   { claim := .qualifications, expectedStatuses := [.openObligation] },
   { claim := .scopedConclusion, expectedStatuses := [.paperDerivation, .physicalPrinciple, .controlledApproximation, .authorExpectation,
     .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .extremalGravity, expectedRoutes := [] },
   { route := .extremalDbrane, expectedRoutes := [] },
   { route := .extremalMatch, expectedRoutes := [.extremalGravity, .extremalDbrane] },
   { route := .nearGravity, expectedRoutes := [] },
   { route := .nearDbrane, expectedRoutes := [] },
   { route := .nearMatch, expectedRoutes := [.nearGravity, .nearDbrane] },
   { route := .thermalRadiation, expectedRoutes := [.nearDbrane] },
   { route := .scopedConclusion, expectedRoutes := [.extremalMatch, .nearMatch, .thermalRadiation] }]

inductive BoundaryId where
  | namedExtremalAgreementNotPrintedFormula
  | namedNearExtremalEntropyNotBalancedFormula
  | extremalAgreementNotNearExtremalControl
  | dualityMotivationNotIndependentEntropyAddition
  | temperatureMatchNotRadiationNormalization
  | horizonInterpretationNotUniversalResolution
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedExtremalAgreementNotPrintedFormula =>
      PaperFidelity.Separates
        (NamedExtremalEntropyAgreementAt wrongNamedEntropyReadout)
        (wrongNamedEntropyReadout.SourceFormulaAt)
  | .namedNearExtremalEntropyNotBalancedFormula =>
      PaperFidelity.Separates
        (NamedNearExtremalEntropyOutputAt wrongNamedNearExtremalReadout)
        (wrongNamedNearExtremalReadout.SourceFormulaAt)
  | .extremalAgreementNotNearExtremalControl =>
      PaperFidelity.Separates
        (ReducedCallanMaldacenaEntropyReadout.HasExtremalAgreementAt extremalAgreementWithoutNearExtremalControl)
        (ReducedCallanMaldacenaEntropyReadout.HasNearExtremalControlAt extremalAgreementWithoutNearExtremalControl)
  | .dualityMotivationNotIndependentEntropyAddition =>
      PaperFidelity.Separates
        (ReducedCallanMaldacenaEntropyReadout.HasTDualityMotivationAt dualityMotivationWithoutIndependentAddition)
        (ReducedCallanMaldacenaEntropyReadout.HasIndependentEntropyAdditionAt dualityMotivationWithoutIndependentAddition)
  | .temperatureMatchNotRadiationNormalization =>
      PaperFidelity.Separates
        (ReducedCallanMaldacenaEntropyReadout.HasTemperatureMatchAt temperatureMatchWithoutRadiationNormalization)
        (ReducedCallanMaldacenaEntropyReadout.HasRadiationNormalizationAt temperatureMatchWithoutRadiationNormalization)
  | .horizonInterpretationNotUniversalResolution =>
      PaperFidelity.Separates
        (ReducedCallanMaldacenaEntropyReadout.HasHorizonStateInterpretationAt completeReducedCallanMaldacenaEntropyReadout)
        (ReducedCallanMaldacenaEntropyReadout.HasUniversalInformationResolutionAt completeReducedCallanMaldacenaEntropyReadout)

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
  | namedExtremalAgreementNotPrintedFormula =>
      exact named_extremal_entropy_agreement_does_not_supply_source_formulas
  | namedNearExtremalEntropyNotBalancedFormula =>
      exact named_near_extremal_entropy_output_does_not_supply_balanced_formulas
  | extremalAgreementNotNearExtremalControl =>
      exact extremal_agreement_does_not_supply_near_extremal_control
  | dualityMotivationNotIndependentEntropyAddition =>
      exact t_duality_motivation_does_not_prove_independent_entropy_addition
  | temperatureMatchNotRadiationNormalization =>
      exact temperature_match_does_not_supply_radiation_normalization
  | horizonInterpretationNotUniversalResolution =>
      exact perturbative_horizon_state_interpretation_is_not_universal_resolution

theorem fidelity_certificate
    (context : SemanticContext)
    (extremalGravity : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .extremalGravity)
    (extremalDbrane : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .extremalDbrane)
    (extremalMatch : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .extremalMatch)
    (nearGravity : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nearGravity)
    (nearDbrane : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nearDbrane)
    (nearMatch : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nearMatch)
    (thermalRadiation : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .thermalRadiation)
    (scopedConclusion : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopedConclusion)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | extremalGravity => exact extremalGravity
  | extremalDbrane => exact extremalDbrane
  | extremalMatch => exact extremalMatch
  | nearGravity => exact nearGravity
  | nearDbrane => exact nearDbrane
  | nearMatch => exact nearMatch
  | thermalRadiation => exact thermalRadiation
  | scopedConclusion => exact scopedConclusion

end Fidelity

end PhysicsLogic.Papers.CallanMaldacena1996

