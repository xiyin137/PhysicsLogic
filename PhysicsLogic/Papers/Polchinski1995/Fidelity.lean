import PhysicsLogic.Papers.Polchinski1995.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for Polchinski1995

Mixed D-brane boundaries, independent BPS and direct Ramond source routes, printed Dirac-flux, D9 tadpole, and IIA top-form formulas, NSNS/RR cancellation, charge normalization, intrinsic identity, and unresolved quantization remain distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Polchinski1995

open PhysicsLogic.Logic

namespace Fidelity

open DiracFluxFormulaReadout.Countermodels
open D9TadpoleFormulaReadout.Countermodels
open IIATopFormFormulaReadout.Countermodels
open PaperFramework.Countermodels

def constructionResultDependencySteps : List StepId :=
  [.deriveConstructionResult, .stateConstructionSetup,
   .supplyConstructionCalculation]

def dynamicalResultDependencySteps : List StepId :=
  [.deriveDynamicalResult, .deriveConstructionResult, .stateConstructionSetup,
   .supplyConstructionCalculation, .supplyDynamicalCalculation]

def boundaryResultDependencySteps : List StepId :=
  [.deriveBoundaryResult, .deriveConstructionResult, .stateConstructionSetup,
   .supplyConstructionCalculation, .stateBoundarySetup,
   .supplyBoundaryCalculation]

def annulusResultDependencySteps : List StepId :=
  [.deriveAnnulusResult, .deriveBoundaryResult, .deriveConstructionResult,
   .stateConstructionSetup, .supplyConstructionCalculation, .stateBoundarySetup,
   .supplyBoundaryCalculation, .stateAnnulusSetup, .supplyOpenAnnulusCalculation,
   .stateAnnulusFactorization, .supplyClosedAnnulusCalculation]

def diracFluxSourceFormulaDependencySteps : List StepId :=
  [.retainDiracFluxSourceFormula, .supplyPairingCalculation]

def diracResultDependencySteps : List StepId :=
  [.deriveDiracResult, .deriveAnnulusResult, .deriveBoundaryResult,
   .deriveConstructionResult, .stateConstructionSetup,
   .supplyConstructionCalculation, .stateBoundarySetup,
   .supplyBoundaryCalculation, .stateAnnulusSetup, .supplyOpenAnnulusCalculation,
   .stateAnnulusFactorization, .supplyClosedAnnulusCalculation, .stateDiracSetup,
   .supplyPairingCalculation, .supplyMinimalCalculation]

def normalizationAssessmentDependencySteps : List StepId :=
  [.assembleNormalizationAssessment, .recordNormalizationConflict,
   .recordNormalizationExpectation]

def intrinsicResultDependencySteps : List StepId :=
  [.stateQualifiedIntrinsicResult, .deriveDynamicalResult,
   .deriveConstructionResult, .stateConstructionSetup,
   .supplyConstructionCalculation, .supplyDynamicalCalculation,
   .deriveBoundaryResult, .stateBoundarySetup, .supplyBoundaryCalculation,
   .deriveDiracResult, .deriveAnnulusResult, .stateAnnulusSetup,
   .supplyOpenAnnulusCalculation, .stateAnnulusFactorization,
   .supplyClosedAnnulusCalculation, .stateDiracSetup, .supplyPairingCalculation,
   .supplyMinimalCalculation, .assembleNormalizationAssessment,
   .recordNormalizationConflict, .recordNormalizationExpectation,
   .interpretIntrinsicSource]

def spectrumResultDependencySteps : List StepId :=
  [.deriveSpectrumResult, .stateSpectrumSetup, .supplySpectrumCalculation,
   .interpretCompleteness]

def orientifoldResultDependencySteps : List StepId :=
  [.deriveOrientifoldResult, .stateOrientifoldSetup, .supplyCompactCancellation,
   .stateD9Coupling, .stateCrosscapSource, .stateTenFormEquation,
   .supplyD9Calculation]

def d9TadpoleFormulaDependencySteps : List StepId :=
  [.retainD9TadpoleSourceFormula, .deriveOrientifoldResult,
   .stateOrientifoldSetup, .supplyCompactCancellation, .stateD9Coupling,
   .stateCrosscapSource, .stateTenFormEquation, .supplyD9Calculation]

def topFormResultDependencySteps : List StepId :=
  [.deriveTopFormResult, .stateTopFormSetup, .supplyTopFormCalculation,
   .recordTopFormScope]

def iiaTopFormFormulaDependencySteps : List StepId :=
  [.retainIIATopFormSourceFormula, .deriveTopFormResult, .stateTopFormSetup,
   .supplyTopFormCalculation, .recordTopFormScope]

def completeResultDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveDynamicalResult, .deriveConstructionResult,
   .stateConstructionSetup, .supplyConstructionCalculation,
   .supplyDynamicalCalculation, .deriveBoundaryResult, .stateBoundarySetup,
   .supplyBoundaryCalculation, .deriveAnnulusResult, .stateAnnulusSetup,
   .supplyOpenAnnulusCalculation, .stateAnnulusFactorization,
   .supplyClosedAnnulusCalculation, .deriveDiracResult, .stateDiracSetup,
   .supplyPairingCalculation, .supplyMinimalCalculation,
   .stateQualifiedIntrinsicResult, .assembleNormalizationAssessment,
   .recordNormalizationConflict, .recordNormalizationExpectation,
   .interpretIntrinsicSource, .deriveSpectrumResult, .stateSpectrumSetup,
   .supplySpectrumCalculation, .interpretCompleteness, .deriveOrientifoldResult,
   .stateOrientifoldSetup, .supplyCompactCancellation, .stateD9Coupling,
   .stateCrosscapSource, .stateTenFormEquation, .supplyD9Calculation,
   .deriveTopFormResult, .stateTopFormSetup, .supplyTopFormCalculation,
   .recordTopFormScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .constructionSetup, expectedSteps := [.stateConstructionSetup] },
   { claim := .constructionCalculation, expectedSteps := [.supplyConstructionCalculation] },
   { claim := .constructionResult, expectedSteps := constructionResultDependencySteps },
   { claim := .dynamicalCalculation, expectedSteps := [.supplyDynamicalCalculation] },
   { claim := .dynamicalResult, expectedSteps := dynamicalResultDependencySteps },
   { claim := .boundarySetup, expectedSteps := [.stateBoundarySetup] },
   { claim := .boundaryCalculation, expectedSteps := [.supplyBoundaryCalculation] },
   { claim := .boundaryResult, expectedSteps := boundaryResultDependencySteps },
   { claim := .annulusSetup, expectedSteps := [.stateAnnulusSetup] },
   { claim := .openAnnulusCalculation, expectedSteps := [.supplyOpenAnnulusCalculation] },
   { claim := .closedAnnulusCalculation, expectedSteps := [.supplyClosedAnnulusCalculation] },
   { claim := .annulusFactorization, expectedSteps := [.stateAnnulusFactorization] },
   { claim := .annulusResult, expectedSteps := annulusResultDependencySteps },
   { claim := .diracSetup, expectedSteps := [.stateDiracSetup] },
   { claim := .pairingCalculation, expectedSteps := [.supplyPairingCalculation] },
   { claim := .diracFluxSourceFormula, expectedSteps := diracFluxSourceFormulaDependencySteps },
   { claim := .minimalCalculation, expectedSteps := [.supplyMinimalCalculation] },
   { claim := .diracResult, expectedSteps := diracResultDependencySteps },
   { claim := .normalizationConflict, expectedSteps := [.recordNormalizationConflict] },
   { claim := .normalizationExpectation, expectedSteps := [.recordNormalizationExpectation] },
   { claim := .normalizationAssessment, expectedSteps := normalizationAssessmentDependencySteps },
   { claim := .intrinsicInterpretation, expectedSteps := [.interpretIntrinsicSource] },
   { claim := .intrinsicResult, expectedSteps := intrinsicResultDependencySteps },
   { claim := .spectrumSetup, expectedSteps := [.stateSpectrumSetup] },
   { claim := .spectrumCalculation, expectedSteps := [.supplySpectrumCalculation] },
   { claim := .completenessInterpretation, expectedSteps := [.interpretCompleteness] },
   { claim := .spectrumResult, expectedSteps := spectrumResultDependencySteps },
   { claim := .orientifoldSetup, expectedSteps := [.stateOrientifoldSetup] },
   { claim := .compactCancellation, expectedSteps := [.supplyCompactCancellation] },
   { claim := .d9Coupling, expectedSteps := [.stateD9Coupling] },
   { claim := .crosscapSource, expectedSteps := [.stateCrosscapSource] },
   { claim := .tenFormEquation, expectedSteps := [.stateTenFormEquation] },
   { claim := .d9Calculation, expectedSteps := [.supplyD9Calculation] },
   { claim := .orientifoldResult, expectedSteps := orientifoldResultDependencySteps },
   { claim := .d9TadpoleFormula, expectedSteps := d9TadpoleFormulaDependencySteps },
   { claim := .topFormSetup, expectedSteps := [.stateTopFormSetup] },
   { claim := .topFormCalculation, expectedSteps := [.supplyTopFormCalculation] },
   { claim := .topFormScope, expectedSteps := [.recordTopFormScope] },
   { claim := .topFormResult, expectedSteps := topFormResultDependencySteps },
   { claim := .iiaTopFormFormula, expectedSteps := iiaTopFormFormulaDependencySteps },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .constructionSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .constructionCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .constructionResult, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .dynamicalCalculation, expectedStatuses := [.importedResult] },
   { claim := .dynamicalResult, expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .boundarySetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .boundaryCalculation, expectedStatuses := [.importedResult] },
   { claim := .boundaryResult, expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .annulusSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .openAnnulusCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .closedAnnulusCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .annulusFactorization, expectedStatuses := [.paperDerivation] },
   { claim := .annulusResult, expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .diracSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .pairingCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .diracFluxSourceFormula, expectedStatuses := [.paperDerivation] },
   { claim := .minimalCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .diracResult, expectedStatuses := [.paperDerivation, .physicalPrinciple, .importedResult] },
   { claim := .normalizationConflict, expectedStatuses := [.openObligation] },
   { claim := .normalizationExpectation, expectedStatuses := [.authorExpectation] },
   { claim := .normalizationAssessment, expectedStatuses := [.logicalRule, .openObligation, .authorExpectation] },
   { claim := .intrinsicInterpretation, expectedStatuses := [.interpretiveInference] },
   { claim := .intrinsicResult, expectedStatuses := [.conjecture, .paperDerivation, .physicalPrinciple, .importedResult,
       .logicalRule, .openObligation, .authorExpectation, .interpretiveInference] },
   { claim := .spectrumSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .spectrumCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .completenessInterpretation, expectedStatuses := [.interpretiveInference] },
   { claim := .spectrumResult, expectedStatuses := [.paperDerivation, .physicalPrinciple, .interpretiveInference] },
   { claim := .orientifoldSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .compactCancellation, expectedStatuses := [.paperDerivation] },
   { claim := .d9Coupling, expectedStatuses := [.physicalPrinciple] },
   { claim := .crosscapSource, expectedStatuses := [.physicalPrinciple] },
   { claim := .tenFormEquation, expectedStatuses := [.physicalPrinciple] },
   { claim := .d9Calculation, expectedStatuses := [.paperDerivation] },
   { claim := .orientifoldResult, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .d9TadpoleFormula, expectedStatuses := [.paperDerivation, .physicalPrinciple] },
   { claim := .topFormSetup, expectedStatuses := [.physicalPrinciple] },
   { claim := .topFormCalculation, expectedStatuses := [.paperDerivation] },
   { claim := .topFormScope, expectedStatuses := [.openObligation] },
   { claim := .topFormResult, expectedStatuses := [.paperDerivation, .physicalPrinciple, .openObligation] },
   { claim := .iiaTopFormFormula, expectedStatuses := [.paperDerivation, .physicalPrinciple, .openObligation] },
   { claim := .completeResult, expectedStatuses := [.logicalRule, .paperDerivation, .physicalPrinciple, .importedResult,
       .conjecture, .openObligation, .authorExpectation, .interpretiveInference] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .dbraneConstruction, expectedRoutes := [] },
   { route := .dynamicalBPSConstruction, expectedRoutes := [.dbraneConstruction] },
   { route := .boundaryRRSource, expectedRoutes := [.dbraneConstruction] },
   { route := .annulusNormalization, expectedRoutes := [.boundaryRRSource] },
   { route := .minimalDiracPairing, expectedRoutes := [.annulusNormalization] },
   { route := .qualifiedIntrinsicIdentification, expectedRoutes := [.dynamicalBPSConstruction, .boundaryRRSource, .minimalDiracPairing] },
   { route := .completeRRSpectrum, expectedRoutes := [] },
   { route := .orientifoldConsistency, expectedRoutes := [] },
   { route := .topFormCosmology, expectedRoutes := [] },
   { route := .completeScopedResult, expectedRoutes := [.dynamicalBPSConstruction, .boundaryRRSource, .annulusNormalization,
       .minimalDiracPairing, .qualifiedIntrinsicIdentification, .completeRRSpectrum,
       .orientifoldConsistency, .topFormCosmology] }]

inductive BoundaryId where
  | namedDiracPairingNotPrintedFlux
  | namedD9TadpoleNotPrintedEquations
  | namedTopFormNotSquaredFieldFormula
  | bpsEvidenceNotDirectRRSource
  | directRRSourceNotBPSEvidence
  | zeroNetForceNotZeroIndividualExchanges
  | openCancellationNotClosedFactorization
  | openCancellationNotRRNormalization
  | diracPairingNotIndividualChargeEquality
  | functionalAssignmentNotIntrinsicIdentity
  | expectedNormalizationNotEstablishedNormalization
  | constantTopFormNotFluxQuantization
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .namedDiracPairingNotPrintedFlux =>
      PaperFidelity.Separates
        (NamedDiracPairingCalculationAt wrongNamedDiracPairingCalculation)
        (wrongNamedDiracPairingCalculation.SourceFormulaAt)
  | .namedD9TadpoleNotPrintedEquations =>
      PaperFidelity.Separates
        (NamedD9TadpoleCalculationAt wrongNamedD9TadpoleCalculation ∧ wrongNamedD9TadpoleCalculation.FormulaDomainAt)
        (wrongNamedD9TadpoleCalculation.SourceFormulaAt)
  | .namedTopFormNotSquaredFieldFormula =>
      PaperFidelity.Separates
        (NamedIIATopFormCalculationAt wrongNamedIIATopFormCalculation ∧ wrongNamedIIATopFormCalculation.FormulaDomainAt)
        (wrongNamedIIATopFormCalculation.SourceFormulaAt)
  | .bpsEvidenceNotDirectRRSource =>
      PaperFidelity.Separates
        (HasBPSEvidenceAt bpsWithoutBoundarySource)
        (HasDirectBoundarySourceAt bpsWithoutBoundarySource)
  | .directRRSourceNotBPSEvidence =>
      PaperFidelity.Separates
        (HasDirectBoundarySourceAt directBoundaryWithoutBPS)
        (HasBPSEvidenceAt directBoundaryWithoutBPS)
  | .zeroNetForceNotZeroIndividualExchanges =>
      PaperFidelity.Separates
        (HasClosedChannelFactorizationAt completeReducedDbraneChargeReadout)
        (completeReducedDbraneChargeReadout.nsnsExchange = 0 ∨ completeReducedDbraneChargeReadout.rrExchange = 0)
  | .openCancellationNotClosedFactorization =>
      PaperFidelity.Separates
        (HasOpenChannelCancellationAt openCancellationWithoutClosedFactorization)
        (HasClosedChannelFactorizationAt openCancellationWithoutClosedFactorization)
  | .openCancellationNotRRNormalization =>
      PaperFidelity.Separates
        (HasOpenChannelCancellationAt openCancellationWithoutClosedFactorization)
        (HasRRNormalizationAt openCancellationWithoutClosedFactorization)
  | .diracPairingNotIndividualChargeEquality =>
      PaperFidelity.Separates
        (HasMinimalDiracPairingAt completeReducedDbraneChargeReadout ∧ HasMinimalDiracPairingAt distinctIndividualChargeReadout)
        (completeReducedDbraneChargeReadout.annulusSourceStrength = distinctIndividualChargeReadout.annulusSourceStrength)
  | .functionalAssignmentNotIntrinsicIdentity =>
      PaperFidelity.Separates
        (HasFunctionalChargeAssignmentAt completeReducedDbraneChargeReadout ∧ completeReducedDbraneChargeReadout.intrinsicConjectureCount = 1)
        (HasEstablishedIntrinsicSourceAt completeReducedDbraneChargeReadout)
  | .expectedNormalizationNotEstablishedNormalization =>
      PaperFidelity.Separates
        (HasExpectedIndividualNormalizationAt completeReducedDbraneChargeReadout)
        (HasEstablishedIndividualNormalizationAt completeReducedDbraneChargeReadout)
  | .constantTopFormNotFluxQuantization =>
      PaperFidelity.Separates
        (HasConstantPositiveTopFormAt completeReducedDbraneChargeReadout)
        (HasEstablishedFluxQuantizationAt completeReducedDbraneChargeReadout)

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
  | namedDiracPairingNotPrintedFlux =>
      exact named_dirac_pairing_calculation_does_not_supply_flux_source_formula
  | namedD9TadpoleNotPrintedEquations =>
      exact by have w := named_d9_tadpole_calculation_does_not_supply_equations_nineteen_and_twenty; exact ⟨⟨w.1, w.2.1⟩, w.2.2⟩
  | namedTopFormNotSquaredFieldFormula =>
      exact by have w := named_iia_top_form_calculation_does_not_supply_squared_field_formula; exact ⟨⟨w.1, w.2.1⟩, w.2.2⟩
  | bpsEvidenceNotDirectRRSource =>
      exact bps_scaling_evidence_does_not_by_itself_establish_rr_source
  | directRRSourceNotBPSEvidence =>
      exact direct_boundary_source_does_not_require_bps_evidence
  | zeroNetForceNotZeroIndividualExchanges =>
      exact by have w := vanishing_net_force_does_not_make_each_exchange_zero; exact ⟨w.1, by intro h; cases h with | inl h => exact w.2.1 h | inr h => exact w.2.2 h⟩
  | openCancellationNotClosedFactorization =>
      exact by have w := open_channel_vanishing_does_not_supply_closed_channel_factorization; exact ⟨w.1, w.2.1⟩
  | openCancellationNotRRNormalization =>
      exact by have w := open_channel_vanishing_does_not_supply_closed_channel_factorization; exact ⟨w.1, w.2.2⟩
  | diracPairingNotIndividualChargeEquality =>
      exact by have w := fixed_charge_product_does_not_determine_individual_charges; exact ⟨⟨w.1, w.2.1⟩, w.2.2.2⟩
  | functionalAssignmentNotIntrinsicIdentity =>
      exact by have w := functional_charge_assignment_does_not_establish_intrinsic_identity; exact ⟨⟨w.1, w.2.1⟩, w.2.2⟩
  | expectedNormalizationNotEstablishedNormalization =>
      exact expected_individual_normalization_is_not_established_normalization
  | constantTopFormNotFluxQuantization =>
      exact constant_top_form_does_not_establish_flux_quantization

theorem fidelity_certificate
    (context : SemanticContext)
    (dbraneConstruction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dbraneConstruction)
    (dynamicalBPSConstruction : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .dynamicalBPSConstruction)
    (boundaryRRSource : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .boundaryRRSource)
    (annulusNormalization : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .annulusNormalization)
    (minimalDiracPairing : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .minimalDiracPairing)
    (qualifiedIntrinsicIdentification : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedIntrinsicIdentification)
    (completeRRSpectrum : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeRRSpectrum)
    (orientifoldConsistency : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .orientifoldConsistency)
    (topFormCosmology : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .topFormCosmology)
    (completeScopedResult : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | dbraneConstruction => exact dbraneConstruction
  | dynamicalBPSConstruction => exact dynamicalBPSConstruction
  | boundaryRRSource => exact boundaryRRSource
  | annulusNormalization => exact annulusNormalization
  | minimalDiracPairing => exact minimalDiracPairing
  | qualifiedIntrinsicIdentification => exact qualifiedIntrinsicIdentification
  | completeRRSpectrum => exact completeRRSpectrum
  | orientifoldConsistency => exact orientifoldConsistency
  | topFormCosmology => exact topFormCosmology
  | completeScopedResult => exact completeScopedResult

end Fidelity

end PhysicsLogic.Papers.Polchinski1995
