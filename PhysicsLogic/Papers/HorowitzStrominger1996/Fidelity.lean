import PhysicsLogic.Papers.HorowitzStrominger1996.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for HorowitzStrominger1996

Near-extremal D1-D5 black-string entropy, printed chiral momentum definitions, weak/strong comparison control, phase-transition qualifications, selected charge scope, perturbative unitarity, and decay-rate evidence remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.HorowitzStrominger1996

open PhysicsLogic.Logic

namespace Fidelity

open Framework.Countermodels

def macroEntropyDependencySteps : List StepId :=
  [.deriveMacro, .stateMacroSetup, .supplyMacroCalculation]

def chiralMomentumFormulaeDependencySteps : List StepId :=
  [.retainChiralMomentumFormulae, .deriveMacro, .stateMacroSetup,
   .supplyMacroCalculation]

def microEntropyDependencySteps : List StepId :=
  [.deriveMicro, .stateMicroSetup, .supplyMicroSpeciesCalculation,
   .supplyMicroEntropyCalculation]

def leadingMatchDependencySteps : List StepId :=
  [.deriveMatch, .deriveMacro, .stateMacroSetup, .supplyMacroCalculation,
   .deriveMicro, .stateMicroSetup, .supplyMicroSpeciesCalculation,
   .supplyMicroEntropyCalculation, .stateSameSector, .stateComparisonControl,
   .supplyAgreementCalculation]

def evidenceAgainstTransitionDependencySteps : List StepId :=
  [.derivePhaseTransitionEvidence, .deriveMatch, .deriveMacro, .stateMacroSetup,
   .supplyMacroCalculation, .deriveMicro, .stateMicroSetup,
   .supplyMicroSpeciesCalculation, .supplyMicroEntropyCalculation,
   .stateSameSector, .stateComparisonControl, .supplyAgreementCalculation,
   .stateTransitionObstruction, .stateTransitionExpectation,
   .supplyEvidenceCalculation]

def unitaryDescriptionDependencySteps : List StepId :=
  [.deriveUnitarity, .deriveMatch, .deriveMacro, .stateMacroSetup,
   .supplyMacroCalculation, .deriveMicro, .stateMicroSetup,
   .supplyMicroSpeciesCalculation, .supplyMicroEntropyCalculation,
   .stateSameSector, .stateComparisonControl, .supplyAgreementCalculation,
   .stateScattering, .supplyScatteringCalculation]

def scopedConclusionDependencySteps : List StepId :=
  [.deriveScopedConclusion, .deriveMatch, .deriveMacro, .stateMacroSetup,
   .supplyMacroCalculation, .deriveMicro, .stateMicroSetup,
   .supplyMicroSpeciesCalculation, .supplyMicroEntropyCalculation,
   .stateSameSector, .stateComparisonControl, .supplyAgreementCalculation,
   .derivePhaseTransitionEvidence, .stateTransitionObstruction,
   .stateTransitionExpectation, .supplyEvidenceCalculation, .deriveUnitarity,
   .stateScattering, .supplyScatteringCalculation, .stateOtherChargeScope,
   .stateBeyondLeadingScope, .stateNonperturbativeScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .macroSetup, expectedSteps := [.stateMacroSetup] },
   { claim := .macroCalculation, expectedSteps := [.supplyMacroCalculation] },
   { claim := .macroEntropy, expectedSteps := macroEntropyDependencySteps },
   { claim := .chiralMomentumFormulae, expectedSteps := chiralMomentumFormulaeDependencySteps },
   { claim := .microSetup, expectedSteps := [.stateMicroSetup] },
   { claim := .microSpeciesCalculation, expectedSteps := [.supplyMicroSpeciesCalculation] },
   { claim := .microEntropyCalculation, expectedSteps := [.supplyMicroEntropyCalculation] },
   { claim := .microEntropy, expectedSteps := microEntropyDependencySteps },
   { claim := .sameSector, expectedSteps := [.stateSameSector] },
   { claim := .comparisonControl, expectedSteps := [.stateComparisonControl] },
   { claim := .agreementCalculation, expectedSteps := [.supplyAgreementCalculation] },
   { claim := .leadingMatch, expectedSteps := leadingMatchDependencySteps },
   { claim := .degreeChangingObstruction, expectedSteps := [.stateTransitionObstruction] },
   { claim := .transitionExpectation, expectedSteps := [.stateTransitionExpectation] },
   { claim := .evidenceCalculation, expectedSteps := [.supplyEvidenceCalculation] },
   { claim := .evidenceAgainstTransition, expectedSteps := evidenceAgainstTransitionDependencySteps },
   { claim := .scatteringDescription, expectedSteps := [.stateScattering] },
   { claim := .scatteringCalculation, expectedSteps := [.supplyScatteringCalculation] },
   { claim := .unitaryDescription, expectedSteps := unitaryDescriptionDependencySteps },
   { claim := .otherChargeQualification, expectedSteps := [.stateOtherChargeScope] },
   { claim := .beyondLeadingQualification, expectedSteps := [.stateBeyondLeadingScope] },
   { claim := .nonperturbativeQualification, expectedSteps := [.stateNonperturbativeScope] },
   { claim := .scopedConclusion, expectedSteps := scopedConclusionDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .macroSetup, expectedStatuses := [.controlledApproximation] },
   { claim := .macroCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .macroEntropy, expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .chiralMomentumFormulae, expectedStatuses := [.logicalRule, .paperDerivation, .controlledApproximation] },
   { claim := .microSetup, expectedStatuses := [.controlledApproximation] },
   { claim := .microSpeciesCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .microEntropyCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .microEntropy, expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .sameSector, expectedStatuses := [.controlledApproximation] },
   { claim := .comparisonControl, expectedStatuses := [.controlledApproximation] },
   { claim := .agreementCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .leadingMatch, expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .degreeChangingObstruction, expectedStatuses := [.physicalPrinciple] },
   { claim := .transitionExpectation, expectedStatuses := [.authorExpectation] },
   { claim := .evidenceCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .evidenceAgainstTransition, expectedStatuses := [.paperDerivation, .controlledApproximation, .physicalPrinciple,
       .authorExpectation] },
   { claim := .scatteringDescription, expectedStatuses := [.physicalPrinciple] },
   { claim := .scatteringCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .unitaryDescription, expectedStatuses := [.paperDerivation, .controlledApproximation, .physicalPrinciple] },
   { claim := .otherChargeQualification, expectedStatuses := [.openObligation] },
   { claim := .beyondLeadingQualification, expectedStatuses := [.openObligation] },
   { claim := .nonperturbativeQualification, expectedStatuses := [.openObligation] },
   { claim := .scopedConclusion, expectedStatuses := [.paperDerivation, .controlledApproximation, .physicalPrinciple,
       .authorExpectation, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .macroscopicEntropy, expectedRoutes := [] },
   { route := .microscopicEntropy, expectedRoutes := [] },
   { route := .entropyMatch, expectedRoutes := [.macroscopicEntropy, .microscopicEntropy] },
   { route := .phaseTransitionAssessment, expectedRoutes := [.entropyMatch] },
   { route := .perturbativeUnitarity, expectedRoutes := [.entropyMatch] },
   { route := .scopedConclusion, expectedRoutes := [.entropyMatch, .phaseTransitionAssessment, .perturbativeUnitarity] }]

inductive BoundaryId where
  | namedChiralMomentumNotPrintedFormula
  | leadingEntropyMatchNotNoPhaseTransition
  | leadingEntropyMatchNotTransitionEvidence
  | unitFivebraneCountNotAllCharges
  | perturbativeUnitarityNotInformationResolution
  | leadingEntropyMatchNotDecayRateAgreement
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedChiralMomentumNotPrintedFormula =>
      PaperFidelity.Separates
        (HasNamedChiralMomentumDefinition wrongNamedChiralMomentumDefinition)
        (RealizesPrintedChiralMomentumDefinitionFormulae wrongNamedChiralMomentumDefinition)
  | .leadingEntropyMatchNotNoPhaseTransition =>
      PaperFidelity.Separates
        (leadingEntropyMatchWithDegreeChangingTransition.HasLeadingEntropyMatchAt)
        (leadingEntropyMatchWithDegreeChangingTransition.HasNoDegreeChangingTransitionAt)
  | .leadingEntropyMatchNotTransitionEvidence =>
      PaperFidelity.Separates
        (leadingEntropyMatchWithoutTransitionEvidence.HasLeadingEntropyMatchAt)
        (leadingEntropyMatchWithoutTransitionEvidence.HasPhaseTransitionEvidenceAt)
  | .unitFivebraneCountNotAllCharges =>
      PaperFidelity.Separates
        (completeReducedHorowitzStromingerEntropyReadout.HasFivebraneChargeOneCountAt)
        (completeReducedHorowitzStromingerEntropyReadout.HasAllFivebraneChargeCountAt)
  | .perturbativeUnitarityNotInformationResolution =>
      PaperFidelity.Separates
        (completeReducedHorowitzStromingerEntropyReadout.HasPerturbativeUnitarityAt)
        (completeReducedHorowitzStromingerEntropyReadout.HasNonperturbativeResolutionAt)
  | .leadingEntropyMatchNotDecayRateAgreement =>
      PaperFidelity.Separates
        (completeReducedHorowitzStromingerEntropyReadout.HasLeadingEntropyMatchAt)
        (completeReducedHorowitzStromingerEntropyReadout.HasDecayRateAgreementAt)

set_option maxRecDepth 3000000 in
set_option maxHeartbeats 2500000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | namedChiralMomentumNotPrintedFormula =>
      exact named_chiral_momentum_definition_does_not_supply_printed_formulae
  | leadingEntropyMatchNotNoPhaseTransition =>
      exact matching_leading_entropies_does_not_prove_a_phase_transition_absent
  | leadingEntropyMatchNotTransitionEvidence =>
      exact matching_leading_entropies_do_not_supply_phase_transition_evidence
  | unitFivebraneCountNotAllCharges =>
      exact a_count_at_fivebrane_charge_one_does_not_count_all_charges
  | perturbativeUnitarityNotInformationResolution =>
      exact perturbative_unitarity_does_not_resolve_nonperturbative_information_loss
  | leadingEntropyMatchNotDecayRateAgreement =>
      exact a_leading_match_does_not_supply_decay_rate_agreement

theorem fidelity_certificate
    (context : SemanticContext)
    (macroscopicEntropy : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .macroscopicEntropy)
    (microscopicEntropy : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .microscopicEntropy)
    (entropyMatch : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .entropyMatch)
    (phaseTransitionAssessment : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .phaseTransitionAssessment)
    (perturbativeUnitarity : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .perturbativeUnitarity)
    (scopedConclusion : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopedConclusion)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | macroscopicEntropy => exact macroscopicEntropy
  | microscopicEntropy => exact microscopicEntropy
  | entropyMatch => exact entropyMatch
  | phaseTransitionAssessment => exact phaseTransitionAssessment
  | perturbativeUnitarity => exact perturbativeUnitarity
  | scopedConclusion => exact scopedConclusion

end Fidelity

end PhysicsLogic.Papers.HorowitzStrominger1996
