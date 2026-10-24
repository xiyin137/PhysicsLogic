import PhysicsLogic.Papers.FuKane2009.Coverage
import PhysicsLogic.Logic.Fidelity

/-!
# Independent Fidelity Certificate for FuKane2009

All original source claims preserve printed magnetic/superconducting combined gap, imported SSH zero mode, BdG self-conjugacy, protected parity crossing, four-pi branch current despite two-pi Hamiltonian, thermal switching, and proposed but unobserved noise.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.FuKane2009

open PhysicsLogic.Logic

namespace Fidelity

open QSHIJunctionFramework.Countermodels
open SourceFormulaCountermodels

def majoranaBulkFormulaDependencySteps : List StepId :=
  [.retainMajoranaBulkSourceFormula, .stateMajoranaInterfaceSetup,
   .calculateMajoranaBulkPhases]

def majoranaResultDependencySteps : List StepId :=
  [.deriveMajoranaInterface, .stateMajoranaInterfaceSetup, .calculateMajoranaBulkPhases,
   .retainMajoranaBulkSourceFormula, .importSSHZeroMode, .identifyMajoranaSelfConjugacy]

def spectrumResultDependencySteps : List StepId :=
  [.deriveJunctionSpectrum, .stateJunctionSetup, .calculateAndreevSpectrum]

def parityResultDependencySteps : List StepId :=
  [.deriveParityAnomaly, .deriveJunctionSpectrum, .stateJunctionSetup,
   .calculateAndreevSpectrum, .calculateParityAnomaly]

def fractionalSetupDependencySteps : List StepId :=
  [.selectFractionalResponseRegime, .deriveParityAnomaly, .deriveJunctionSpectrum,
   .stateJunctionSetup, .calculateAndreevSpectrum, .calculateParityAnomaly]

def fractionalResultDependencySteps : List StepId :=
  [.deriveFractionalResponse, .selectFractionalResponseRegime, .deriveParityAnomaly,
   .deriveJunctionSpectrum, .stateJunctionSetup, .calculateAndreevSpectrum,
   .calculateParityAnomaly, .calculateJosephsonCurrent]

def switchingSetupDependencySteps : List StepId :=
  [.stateSwitchingNoiseSetup, .deriveFractionalResponse, .selectFractionalResponseRegime,
   .deriveParityAnomaly, .deriveJunctionSpectrum, .stateJunctionSetup,
   .calculateAndreevSpectrum, .calculateParityAnomaly, .calculateJosephsonCurrent]

def switchingResultDependencySteps : List StepId :=
  [.deriveSwitchingNoise, .stateSwitchingNoiseSetup, .deriveFractionalResponse,
   .selectFractionalResponseRegime, .deriveParityAnomaly, .deriveJunctionSpectrum,
   .stateJunctionSetup, .calculateAndreevSpectrum, .calculateParityAnomaly,
   .calculateJosephsonCurrent, .calculateSwitchingRate, .calculateTelegraphNoise,
   .retainExperimentalScope]

def completeResultDependencySteps : List StepId :=
  [.assembleCompleteResult, .deriveMajoranaInterface, .stateMajoranaInterfaceSetup,
   .calculateMajoranaBulkPhases, .retainMajoranaBulkSourceFormula, .importSSHZeroMode,
   .identifyMajoranaSelfConjugacy, .deriveJunctionSpectrum, .stateJunctionSetup,
   .calculateAndreevSpectrum, .deriveParityAnomaly, .calculateParityAnomaly,
   .deriveFractionalResponse, .selectFractionalResponseRegime, .calculateJosephsonCurrent,
   .deriveSwitchingNoise, .stateSwitchingNoiseSetup, .calculateSwitchingRate,
   .calculateTelegraphNoise, .retainExperimentalScope]

def claimDependencyLedger :
    List (PaperFidelity.ClaimDependencyExpectation ClaimId StepId) :=
  [{ claim := .majoranaSetup, expectedSteps := [.stateMajoranaInterfaceSetup] },
   { claim := .majoranaBulkCalculation, expectedSteps := [.calculateMajoranaBulkPhases] },
   { claim := .majoranaBulkFormula, expectedSteps := majoranaBulkFormulaDependencySteps },
   { claim := .majoranaZeroModeCalculation, expectedSteps := [.importSSHZeroMode] },
   { claim := .majoranaSelfConjugacyIdentification, expectedSteps := [.identifyMajoranaSelfConjugacy] },
   { claim := .majoranaResult, expectedSteps := majoranaResultDependencySteps },
   { claim := .junctionSetup, expectedSteps := [.stateJunctionSetup] },
   { claim := .spectrumCalculation, expectedSteps := [.calculateAndreevSpectrum] },
   { claim := .spectrumResult, expectedSteps := spectrumResultDependencySteps },
   { claim := .parityCalculation, expectedSteps := [.calculateParityAnomaly] },
   { claim := .parityResult, expectedSteps := parityResultDependencySteps },
   { claim := .fractionalSetup, expectedSteps := fractionalSetupDependencySteps },
   { claim := .currentCalculation, expectedSteps := [.calculateJosephsonCurrent] },
   { claim := .fractionalResult, expectedSteps := fractionalResultDependencySteps },
   { claim := .switchingSetup, expectedSteps := switchingSetupDependencySteps },
   { claim := .rateCalculation, expectedSteps := [.calculateSwitchingRate] },
   { claim := .noiseCalculation, expectedSteps := [.calculateTelegraphNoise] },
   { claim := .experimentalScope, expectedSteps := [.retainExperimentalScope] },
   { claim := .switchingResult, expectedSteps := switchingResultDependencySteps },
   { claim := .completeResult, expectedSteps := completeResultDependencySteps }]

def claimEpistemicLedger :
    List (PaperFidelity.ClaimEpistemicExpectation ClaimId) :=
  [{ claim := .majoranaSetup,
     expectedStatuses := [.paperDerivation] },
   { claim := .majoranaBulkCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .majoranaBulkFormula,
     expectedStatuses := [.paperDerivation] },
   { claim := .majoranaZeroModeCalculation,
     expectedStatuses := [.importedResult] },
   { claim := .majoranaSelfConjugacyIdentification,
     expectedStatuses := [.paperDerivation] },
   { claim := .majoranaResult,
     expectedStatuses := [.paperDerivation, .importedResult] },
   { claim := .junctionSetup,
     expectedStatuses := [.controlledApproximation] },
   { claim := .spectrumCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .spectrumResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation] },
   { claim := .parityCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .parityResult,
     expectedStatuses := [.interpretiveInference, .paperDerivation, .controlledApproximation] },
   { claim := .fractionalSetup,
     expectedStatuses := [.controlledApproximation, .interpretiveInference, .paperDerivation] },
   { claim := .currentCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .fractionalResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .interpretiveInference] },
   { claim := .switchingSetup,
     expectedStatuses := [.controlledApproximation, .paperDerivation, .interpretiveInference] },
   { claim := .rateCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .noiseCalculation,
     expectedStatuses := [.paperDerivation] },
   { claim := .experimentalScope,
     expectedStatuses := [.openObligation] },
   { claim := .switchingResult,
     expectedStatuses := [.paperDerivation, .controlledApproximation, .interpretiveInference, .openObligation] },
   { claim := .completeResult,
     expectedStatuses := [.paperDerivation, .importedResult, .controlledApproximation, .interpretiveInference, .openObligation] }]

def routeDependencyLedger :
    List (PaperFidelity.RouteDependencyExpectation RouteId) :=
  [{ route := .boundaryMajorana, expectedRoutes := [] },
   { route := .junctionSpectrum, expectedRoutes := [] },
   { route := .parityAnomaly, expectedRoutes := [.junctionSpectrum] },
   { route := .fractionalJosephsonResponse, expectedRoutes := [.parityAnomaly] },
   { route := .paritySwitchingNoise, expectedRoutes := [.fractionalJosephsonResponse] },
   { route := .completeScopedResult, expectedRoutes := [.boundaryMajorana, .junctionSpectrum, .parityAnomaly, .fractionalJosephsonResponse, .paritySwitchingNoise] }]

open PhysicsLogic.Framework
open FermionicModeAlgebra

inductive BoundaryId where
  | zeroEigenoperatorNotSelectedSelfConjugacy
  | sourceHalfMajoranaNotUnitSquare
  | namedCombinedGapNotPrintedSourceFormula
  | fullPhaseSpectrumNotHalfPhaseSource
  | correctSpectrumNotCorrectCurrentNormalization
  | correctAndreevEnergyNotShiftedOccupationHamiltonian
  | avoidedCrossingNotProtectedAndreevSpectrum
  | nonzeroMagneticBarrierNotPerfectTransmission
  | positiveBathNotPositiveTemperature
  | unequalBathWeightsNotSymmetricSwitching
  | fixedParityBranchNotThermalEquilibrium
  | zeroFrequencyAgreementNotLorentzianNoise
  | lorentzianSpectrumNotCorrectZeroFrequencyReadout
  | positiveBathNotThermallyActivated
  | twoParityStatesNotParityConservation
  | twoParityStatesNotProtectedCrossing
  | twoPiHamiltonianNotTwoPiBranchCurrent
  | noiseProposalNotExperimentalObservation
  | localizedZeroModeNotSelfConjugateMajorana
  | retainedParitySectorsNotBranchEvolution
  | branchExchangeNotFourPiCurrentResponse
deriving DecidableEq, Repr

def countermodelMatrix : PaperFidelity.CountermodelMatrix BoundaryId
  | .zeroEigenoperatorNotSelectedSelfConjugacy =>
      PaperFidelity.Separates
        (CanonicalFermionAt FermionicModeAlgebra.Countermodels.oneOrbital ∧
          EigenoperatorAt 0 FermionicModeAlgebra.Countermodels.oneOrbital 0)
        (SelfConjugateAt FermionicModeAlgebra.Countermodels.oneOrbital)
  | .sourceHalfMajoranaNotUnitSquare =>
      PaperFidelity.Separates
        (CanonicalFermionAt FermionicModeAlgebra.Countermodels.oneOrbital)
        (QSHIJunctionFramework.firstSourceMajorana FermionicModeAlgebra.Countermodels.oneOrbital *
          QSHIJunctionFramework.firstSourceMajorana FermionicModeAlgebra.Countermodels.oneOrbital =
          (1 : Operator (Fin 2)))
  | .namedCombinedGapNotPrintedSourceFormula =>
      PaperFidelity.Separates
        (MajoranaInterfaceGapFormulaReadout.Countermodels.NamedCombinedGapCalculationAt MajoranaInterfaceGapFormulaReadout.Countermodels.wrongNamedGapReadout)
        (MajoranaInterfaceGapFormulaReadout.Countermodels.wrongNamedGapReadout.SourceFormulaAt)
  | .fullPhaseSpectrumNotHalfPhaseSource =>
      PaperFidelity.Separates
        (wrongFullPhaseAndreevSpectrum.andreevEnergyValueAt 0 = 2)
        (wrongFullPhaseAndreevSpectrum.SpectrumSourceAt)
  | .correctSpectrumNotCorrectCurrentNormalization =>
      PaperFidelity.Separates
        (wrongMissingHalfCurrentFactor.SpectrumSourceAt)
        (wrongMissingHalfCurrentFactor.SourceFormulaAt)
  | .correctAndreevEnergyNotShiftedOccupationHamiltonian =>
      PaperFidelity.Separates
        (wrongUnshiftedOccupationHamiltonian.EquationFourAndreevEnergyAt)
        (wrongUnshiftedOccupationHamiltonian.SpectrumSourceAt)
  | .avoidedCrossingNotProtectedAndreevSpectrum =>
      PaperFidelity.Separates
        (avoidedCrossingHalfPhaseReadout.andreevEnergyValueAt Real.pi = 1)
        (avoidedCrossingHalfPhaseReadout.EquationFourAndreevEnergyAt)
  | .nonzeroMagneticBarrierNotPerfectTransmission =>
      PaperFidelity.Separates
        (wrongBarrierTransparencyReadout.BarrierDecayEquationAt)
        (wrongBarrierTransparencyReadout.TransmissionSourceAt)
  | .positiveBathNotPositiveTemperature =>
      PaperFidelity.Separates
        (0 < zeroTemperatureNoiseReadout.symmetricBathWeightValue)
        (zeroTemperatureNoiseReadout.SourceFormulaAt)
  | .unequalBathWeightsNotSymmetricSwitching =>
      PaperFidelity.Separates
        (unsymmetricBathMistakenForSymmetricNoise.firstBathWeightValue ≠
          unsymmetricBathMistakenForSymmetricNoise.secondBathWeightValue)
        (unsymmetricBathMistakenForSymmetricNoise.SourceFormulaAt)
  | .fixedParityBranchNotThermalEquilibrium =>
      PaperFidelity.Separates
        (fixedBranchMistakenForThermalEquilibrium.equilibriumCurrentValueAt
          Real.pi = 1)
        (fixedBranchMistakenForThermalEquilibrium.SourceFormulaAt)
  | .zeroFrequencyAgreementNotLorentzianNoise =>
      PaperFidelity.Separates
        (flatSpectrumMistakenForLorentzianNoise.ZeroFrequencyReadoutAt)
        (flatSpectrumMistakenForLorentzianNoise.SourceFormulaAt)
  | .lorentzianSpectrumNotCorrectZeroFrequencyReadout =>
      PaperFidelity.Separates
        (wrongZeroFrequencyNoiseReadout.EquationTwelveNoiseSpectrumAt)
        (wrongZeroFrequencyNoiseReadout.SourceFormulaAt)
  | .positiveBathNotThermallyActivated =>
      PaperFidelity.Separates
        (unsuppressedQuasiparticleBathReadout.FormulaDomainAt)
        (unsuppressedQuasiparticleBathReadout.SourceFormulaAt)
  | .twoParityStatesNotParityConservation =>
      PaperFidelity.Separates
        (twoParityStatesAvailable twoParityStatesWithoutConservation)
        (localParityConserved twoParityStatesWithoutConservation)
  | .twoParityStatesNotProtectedCrossing =>
      PaperFidelity.Separates
        (twoParityStatesAvailable twoParityStatesWithoutConservation)
        (crossingProtected twoParityStatesWithoutConservation)
  | .twoPiHamiltonianNotTwoPiBranchCurrent =>
      PaperFidelity.Separates
        (localHamiltonianIsTwoPiPeriodic localReturnWithFractionalBranch)
        (currentIsTwoPiPeriodic localReturnWithFractionalBranch)
  | .noiseProposalNotExperimentalObservation =>
      PaperFidelity.Separates
        (noisePredictionProposed noisePredictionWithoutObservation)
        (observationEstablished noisePredictionWithoutObservation)
  | .localizedZeroModeNotSelfConjugateMajorana =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.BoundaryMajoranaModeContext.Countermodels.localizedZeroModeWithoutSelfConjugacy.modeLocalizedAt .candidate .boundary .selected)
        (PhysicsLogic.Framework.BoundaryMajoranaModeContext.Countermodels.localizedZeroModeWithoutSelfConjugacy.modeSelfConjugate .candidate)
  | .retainedParitySectorsNotBranchEvolution =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.ParityResolvedFractionalJosephsonContext.Countermodels.setupWithoutBranchEvolution.SelectedJunctionSetupAt PhysicsLogic.Framework.ParityResolvedFractionalJosephsonContext.Countermodels.setupWithoutBranchEvolutionModel)
        (PhysicsLogic.Framework.ParityResolvedFractionalJosephsonContext.Countermodels.setupWithoutBranchEvolutionModel.phaseAdvanceExchangesSectorsAt .selected .twoPi .even .odd .selected)
  | .branchExchangeNotFourPiCurrentResponse =>
      PaperFidelity.Separates
        (PhysicsLogic.Framework.ParityResolvedFractionalJosephsonContext.Countermodels.branchEvolutionWithoutCurrent.BranchEvolutionCalculationAt PhysicsLogic.Framework.ParityResolvedFractionalJosephsonContext.Countermodels.branchEvolutionWithoutCurrentModel)
        (PhysicsLogic.Framework.ParityResolvedFractionalJosephsonContext.Countermodels.branchEvolutionWithoutCurrentModel.fixedSectorCurrentHasPeriodAt .selected .fourPi .selected)

set_option maxRecDepth 1400000 in
set_option maxHeartbeats 1100000000 in
theorem static_fidelity_checks_pass :
    PaperFidelity.staticChecks routedArgument claimDependencyLedger
      claimEpistemicLedger routeDependencyLedger = true := by
  decide +kernel

theorem countermodel_matrix_is_realized :
    PaperFidelity.CountermodelMatrixRealized countermodelMatrix := by
  intro boundary
  cases boundary with
  | zeroEigenoperatorNotSelectedSelfConjugacy =>
      have witness := FermionicModeAlgebra.Countermodels.an_actual_zero_energy_fermion_need_not_be_self_conjugate
      exact ⟨⟨witness.1, witness.2.1⟩, witness.2.2⟩
  | sourceHalfMajoranaNotUnitSquare =>
      exact ⟨source_half_majorana_normalization_is_not_kitaev_unit_normalization.1,
        source_half_majorana_normalization_is_not_kitaev_unit_normalization.2.2⟩
  | namedCombinedGapNotPrintedSourceFormula =>
      exact MajoranaInterfaceGapFormulaReadout.Countermodels.named_combined_gap_calculation_does_not_supply_source_formula
  | fullPhaseSpectrumNotHalfPhaseSource =>
      exact full_phase_spectrum_matches_zero_phase_but_not_original_equation_four
  | correctSpectrumNotCorrectCurrentNormalization =>
      exact correct_spectrum_does_not_allow_missing_half_josephson_current_factor
  | correctAndreevEnergyNotShiftedOccupationHamiltonian =>
      exact correct_andreev_energy_does_not_allow_unshifted_occupation_hamiltonian
  | avoidedCrossingNotProtectedAndreevSpectrum =>
      exact avoided_crossing_is_not_the_protected_original_andreev_spectrum
  | nonzeroMagneticBarrierNotPerfectTransmission =>
      exact nonzero_magnetic_barrier_does_not_admit_perfect_transmission
  | positiveBathNotPositiveTemperature =>
      exact positive_bath_weight_does_not_make_zero_temperature_switching_valid
  | unequalBathWeightsNotSymmetricSwitching =>
      exact unequal_bath_weights_do_not_supply_the_symmetric_source_formula
  | fixedParityBranchNotThermalEquilibrium =>
      exact protected_branch_current_is_not_the_thermal_equilibrium_current
  | zeroFrequencyAgreementNotLorentzianNoise =>
      exact correct_zero_frequency_readout_does_not_allow_flat_noise_spectrum
  | lorentzianSpectrumNotCorrectZeroFrequencyReadout =>
      exact lorentzian_spectrum_does_not_allow_wrong_zero_frequency_readout
  | positiveBathNotThermallyActivated =>
      exact unsuppressed_bath_does_not_satisfy_quasiparticle_activation
  | twoParityStatesNotParityConservation =>
      have witness := two_parity_states_without_conservation_do_not_protect_the_crossing
      exact ⟨witness.1, witness.2.1⟩
  | twoParityStatesNotProtectedCrossing =>
      have witness := two_parity_states_without_conservation_do_not_protect_the_crossing
      exact ⟨witness.1, witness.2.2⟩
  | twoPiHamiltonianNotTwoPiBranchCurrent =>
      exact a_two_pi_periodic_local_hamiltonian_does_not_make_the_branch_current_two_pi_periodic
  | noiseProposalNotExperimentalObservation =>
      exact a_noise_prediction_does_not_establish_experimental_observation
  | localizedZeroModeNotSelfConjugateMajorana =>
      have witness := PhysicsLogic.Framework.BoundaryMajoranaModeContext.Countermodels.a_localized_zero_mode_need_not_be_a_majorana_mode
      exact ⟨witness.1, witness.2.2⟩
  | retainedParitySectorsNotBranchEvolution =>
      exact PhysicsLogic.Framework.ParityResolvedFractionalJosephsonContext.Countermodels.two_parity_sectors_and_retention_do_not_supply_branch_evolution
  | branchExchangeNotFourPiCurrentResponse =>
      exact PhysicsLogic.Framework.ParityResolvedFractionalJosephsonContext.Countermodels.branch_exchange_without_current_calculation_does_not_establish_response

theorem fidelity_certificate
    {T : FuKaneTypes}
    (context : SemanticContext T)
    (boundaryMajorana : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .boundaryMajorana)
    (junctionSpectrum : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .junctionSpectrum)
    (parityAnomaly : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .parityAnomaly)
    (fractionalJosephsonResponse : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fractionalJosephsonResponse)
    (paritySwitchingNoise : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .paritySwitchingNoise)
    (completeScopedResult : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult)
    : PaperFidelity.Certificate routedArgument context.interpretAtom
      claimDependencyLedger claimEpistemicLedger routeDependencyLedger
      countermodelMatrix := by
  refine ⟨static_fidelity_checks_pass, ?_, countermodel_matrix_is_realized⟩
  intro route _routeMem
  cases route.id with
  | boundaryMajorana => exact boundaryMajorana
  | junctionSpectrum => exact junctionSpectrum
  | parityAnomaly => exact parityAnomaly
  | fractionalJosephsonResponse => exact fractionalJosephsonResponse
  | paritySwitchingNoise => exact paritySwitchingNoise
  | completeScopedResult => exact completeScopedResult

end Fidelity

end PhysicsLogic.Papers.FuKane2009
