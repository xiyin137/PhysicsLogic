import PhysicsLogic.Papers.FuKane2009
import PhysicsLogic.Papers.FuKane2009.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Fu-Kane 2009

Every source-map atom is interpreted through paper-local boundary-Majorana,
QSHI junction, parity-anomaly, fractional-Josephson, switching-noise, and
experimental-scope semantics. Every nonempty result step reconstructs its
physical inputs from ClaimsHold; route certificates certify dependency
availability but never provide semantic outputs by themselves.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.FuKane2009

open PhysicsLogic.Logic

structure SemanticContext (T : FuKaneTypes) where
  framework : QSHIJunctionFramework T

namespace SemanticContext

variable {T : FuKaneTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .majoranaInterfaceSetup =>
      context.framework.MajoranaInterfaceSetup
  | .majoranaBulkPhaseCalculation =>
      context.framework.MajoranaBulkPhaseCalculation
  | .majoranaBulkGapSourceFormula =>
      context.framework.SelectedMajoranaInterfaceGapSourceFormulaAt
  | .importedSSHZeroModeCalculation =>
      context.framework.ImportedSSHZeroModeCalculation
  | .bdgZeroModeSelfConjugacyIdentification =>
      context.framework.BdGZeroModeSelfConjugacyIdentification
  | .establishedMajoranaInterface =>
      context.framework.EstablishedMajoranaInterface
  | .junctionSetup => context.framework.JunctionSetup
  | .andreevSpectrumCalculation =>
      context.framework.AndreevSpectrumCalculation
  | .establishedJunctionSpectrum =>
      context.framework.EstablishedJunctionSpectrum
  | .parityAnomalyCalculation =>
      context.framework.ParityAnomalyCalculation
  | .establishedParityAnomaly =>
      context.framework.EstablishedParityAnomaly
  | .fractionalResponseSetup =>
      context.framework.FractionalResponseSetup
  | .josephsonCurrentCalculation =>
      context.framework.JosephsonCurrentCalculation
  | .establishedFractionalResponse =>
      context.framework.EstablishedFractionalJosephsonResponse
  | .switchingNoiseSetup =>
      context.framework.SwitchingNoiseSetup
  | .switchingRateCalculation =>
      context.framework.SwitchingRateCalculation
  | .telegraphNoiseCalculation =>
      context.framework.TelegraphNoiseCalculation
  | .experimentalScope => context.framework.ExperimentalScope
  | .establishedSwitchingNoise =>
      context.framework.EstablishedParitySwitchingNoise
  | .completeScopedResult => context.framework.CompleteScopedResult

theorem junction_spectrum_atom_retains_original_andreev_equations
    (context : SemanticContext T)
    (result : context.interpretAtom .establishedJunctionSpectrum) :
    context.framework.SelectedShortJunctionSpectrumSourceFormulaAt /\
      context.framework.andreevEnergyValueAt
        context.framework.andreevSpectrum Real.pi = 0 :=
  ⟨context.framework
      |>.established_junction_spectrum_retains_printed_andreev_formulas result,
    context.framework
      |>.established_junction_spectrum_derives_actual_zero_energy_crossing result⟩

theorem fractional_response_atom_retains_original_current_and_period
    (context : SemanticContext T)
    (result : context.interpretAtom .establishedFractionalResponse) :
    context.framework.SelectedJosephsonCurrentSourceFormulaAt /\
      (∀ phase,
        context.framework.branchCurrentValueAt context.framework.positiveBranchCurrent
            (phase + 4 * Real.pi) =
          context.framework.branchCurrentValueAt
            context.framework.positiveBranchCurrent phase) /\
        context.framework.branchCurrentValueAt context.framework.positiveBranchCurrent
            (Real.pi + 2 * Real.pi) ≠
          context.framework.branchCurrentValueAt
            context.framework.positiveBranchCurrent Real.pi :=
  ⟨context.framework
      |>.established_fractional_response_retains_printed_josephson_current result,
    context.framework
      |>.established_fractional_response_derives_actual_four_pi_current result⟩

theorem switching_noise_atom_retains_original_rate_and_noise_equations
    (context : SemanticContext T)
    (result : context.interpretAtom .establishedSwitchingNoise) :
    context.framework.SelectedThermalSwitchingRateSourceFormulaAt /\
      context.framework.SelectedThermalSwitchingNoiseSourceFormulaAt :=
  context.framework
    |>.established_switching_noise_retains_printed_rate_and_noise_formulas result

theorem complete_result_atom_retains_original_spectrum_current_and_noise
    (context : SemanticContext T)
    (result : context.interpretAtom .completeScopedResult) :
    context.framework.SelectedShortJunctionSpectrumSourceFormulaAt /\
      context.framework.SelectedJosephsonCurrentSourceFormulaAt /\
        context.framework.SelectedThermalSwitchingRateSourceFormulaAt /\
          context.framework.SelectedThermalSwitchingNoiseSourceFormulaAt :=
  context.framework
    |>.complete_result_retains_original_spectrum_current_and_noise_formulas result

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

private theorem certifyPremiseFreeAtomStep
    (context : SemanticContext T)
    (stepId : StepId) (claimId : ClaimId) (atom : Atom)
    (stepLookup :
      argument.stepRule? stepId = some ([], claimId))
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

private theorem certifyIndependentRoute
    (context : SemanticContext T)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (noDependencies : route.dependsOn = [])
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
    routedArgument.RouteSemanticallyCertified context.interpretAtom id := by
  apply
    RoutedArgument.routeSemanticallyCertified_of_sound_nonreductio_steps
      routedArgument context.interpretAtom id route lookup
  · rw [
      routedArgument.routeDependencyClaims_eq_nil_of_dependsOn_eq_nil
        route noDependencies]
    intro claim claimMem
    simp at claimMem
  · exact stepsSound
  · exact derivable
  · exact noReductio
  · exact outputs

private theorem certifyDependentRoute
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

theorem boundary_majorana_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.MajoranaInterfaceSetup)
    (bulk : context.framework.MajoranaBulkPhaseCalculation)
    (zeroMode : context.framework.ImportedSSHZeroModeCalculation)
    (selfConjugacy :
      context.framework.BdGZeroModeSelfConjugacyIdentification) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .boundaryMajorana := by
  apply certifyIndependentRoute context .boundaryMajorana
    boundaryMajoranaRoute (by rfl) (by rfl)
  · intro stepId stepMem
    simp [boundaryMajoranaRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateMajoranaInterfaceSetup .majoranaSetup
        .majoranaInterfaceSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .calculateMajoranaBulkPhases .majoranaBulkCalculation
        .majoranaBulkPhaseCalculation (by decide) (by rfl) bulk
    · apply certifyPremiseAwareStep context
        .retainMajoranaBulkSourceFormula
        [.majoranaSetup, .majoranaBulkCalculation]
        .majoranaBulkFormula (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context
          [.majoranaSetup, .majoranaBulkCalculation]
          premises .majoranaSetup .majoranaInterfaceSetup
          (by simp) (by rfl)
      have selectedBulk :=
        atomOfPremise context
          [.majoranaSetup, .majoranaBulkCalculation]
          premises .majoranaBulkCalculation .majoranaBulkPhaseCalculation
          (by simp) (by rfl)
      have sourceFormula :=
        context.framework
          |>.majorana_bulk_phase_calculation_retains_source_formula
            selectedSetup selectedBulk
      exact atomClaim context .majoranaBulkFormula
        .majoranaBulkGapSourceFormula (by rfl) sourceFormula
    · exact certifyPremiseFreeAtomStep context .importSSHZeroMode
        .majoranaZeroModeCalculation .importedSSHZeroModeCalculation
          (by decide) (by rfl) zeroMode
    · exact certifyPremiseFreeAtomStep context
        .identifyMajoranaSelfConjugacy
        .majoranaSelfConjugacyIdentification
        .bdgZeroModeSelfConjugacyIdentification
          (by decide) (by rfl) selfConjugacy
    · apply certifyPremiseAwareStep context .deriveMajoranaInterface
        [.majoranaSetup, .majoranaBulkCalculation,
          .majoranaBulkFormula, .majoranaZeroModeCalculation,
          .majoranaSelfConjugacyIdentification]
        .majoranaResult (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context
          [.majoranaSetup, .majoranaBulkCalculation,
            .majoranaBulkFormula, .majoranaZeroModeCalculation,
            .majoranaSelfConjugacyIdentification]
          premises .majoranaSetup .majoranaInterfaceSetup
          (by simp) (by rfl)
      have selectedBulk :=
        atomOfPremise context
          [.majoranaSetup, .majoranaBulkCalculation,
            .majoranaBulkFormula, .majoranaZeroModeCalculation,
            .majoranaSelfConjugacyIdentification]
          premises .majoranaBulkCalculation .majoranaBulkPhaseCalculation
          (by simp) (by rfl)
      have selectedFormula :=
        atomOfPremise context
          [.majoranaSetup, .majoranaBulkCalculation,
            .majoranaBulkFormula, .majoranaZeroModeCalculation,
            .majoranaSelfConjugacyIdentification]
          premises .majoranaBulkFormula .majoranaBulkGapSourceFormula
          (by simp) (by rfl)
      have selectedZeroMode :=
        atomOfPremise context
          [.majoranaSetup, .majoranaBulkCalculation,
            .majoranaBulkFormula, .majoranaZeroModeCalculation,
            .majoranaSelfConjugacyIdentification]
          premises .majoranaZeroModeCalculation
          .importedSSHZeroModeCalculation (by simp) (by rfl)
      have selectedSelfConjugacy :=
        atomOfPremise context
          [.majoranaSetup, .majoranaBulkCalculation,
            .majoranaBulkFormula, .majoranaZeroModeCalculation,
            .majoranaSelfConjugacyIdentification]
          premises .majoranaSelfConjugacyIdentification
          .bdgZeroModeSelfConjugacyIdentification (by simp) (by rfl)
      have result :=
        context.framework
          |>.superconducting_magnetic_interface_has_majorana_zero_mode
            selectedSetup selectedBulk selectedFormula selectedZeroMode
              selectedSelfConjugacy
      exact atomClaim context .majoranaResult
        .establishedMajoranaInterface (by rfl) result
  · rfl
  · rfl
  · rfl

theorem junction_spectrum_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.JunctionSetup)
    (calculation : context.framework.AndreevSpectrumCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .junctionSpectrum := by
  apply certifyIndependentRoute context .junctionSpectrum
    junctionSpectrumRoute (by rfl) (by rfl)
  · intro stepId stepMem
    simp [junctionSpectrumRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateJunctionSetup
        .junctionSetup .junctionSetup (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .calculateAndreevSpectrum
        .spectrumCalculation .andreevSpectrumCalculation
          (by decide) (by rfl) calculation
    · apply certifyPremiseAwareStep context .deriveJunctionSpectrum
        [.junctionSetup, .spectrumCalculation] .spectrumResult
        (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremise context [.junctionSetup, .spectrumCalculation]
          premises .junctionSetup .junctionSetup (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context [.junctionSetup, .spectrumCalculation]
          premises .spectrumCalculation .andreevSpectrumCalculation
          (by simp) (by rfl)
      have result :=
        context.framework
          |>.qshi_edge_and_proximity_define_the_parity_resolved_junction_spectrum
            selectedSetup selectedCalculation
      exact atomClaim context .spectrumResult
        .establishedJunctionSpectrum (by rfl) result
  · rfl
  · rfl
  · rfl

theorem parity_anomaly_route_is_semantically_realized
    (context : SemanticContext T)
    (spectrumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .junctionSpectrum)
    (calculation : context.framework.ParityAnomalyCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .parityAnomaly := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds parityAnomalyRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.junctionSpectrum]
    intro routeId routeMem
    simp at routeMem
    exact routeMem ▸ spectrumCertificate
  apply certifyDependentRoute context .parityAnomaly
    parityAnomalyRoute (by rfl) dependencies
  · intro stepId stepMem
    simp [parityAnomalyRoute] at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context .calculateParityAnomaly
        .parityCalculation .parityAnomalyCalculation
          (by decide) (by rfl) calculation
    · apply certifyPremiseAwareStep context .deriveParityAnomaly
        [.spectrumResult, .parityCalculation] .parityResult
        (by decide)
      intro premises
      have spectrum :=
        atomOfPremise context [.spectrumResult, .parityCalculation]
          premises .spectrumResult .establishedJunctionSpectrum
          (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context [.spectrumResult, .parityCalculation]
          premises .parityCalculation .parityAnomalyCalculation
          (by simp) (by rfl)
      have result :=
        context.framework
          |>.local_parity_and_bulk_transfer_establish_the_parity_anomaly
            spectrum selectedCalculation
      exact atomClaim context .parityResult .establishedParityAnomaly
        (by rfl) result
  · rfl
  · rfl
  · rfl

theorem fractional_josephson_response_route_is_semantically_realized
    (context : SemanticContext T)
    (spectrumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .junctionSpectrum)
    (parityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .parityAnomaly)
    (nearDegeneracy :
      context.framework.nearDegeneracyAt
        context.framework.selectedJunction
          context.framework.shortLowTemperatureRegime)
    (lowTemperature :
      context.framework.temperatureBelowInducedGapAt
        context.framework.selectedJunction
          context.framework.shortLowTemperatureRegime)
    (singleLevel :
      context.framework.shortJunctionSingleLevelRegimeAt
        context.framework.selectedJunction
          context.framework.shortLowTemperatureRegime)
    (calculation : context.framework.JosephsonCurrentCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fractionalJosephsonResponse := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds fractionalResponseRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.parityAnomaly, .junctionSpectrum]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact parityCertificate
    · exact spectrumCertificate
  apply certifyDependentRoute context .fractionalJosephsonResponse
    fractionalResponseRoute (by rfl) dependencies
  · intro stepId stepMem
    simp [fractionalResponseRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply certifyPremiseAwareStep context
        .selectFractionalResponseRegime [.parityResult]
        .fractionalSetup (by decide)
      intro premises
      have parity :=
        atomOfPremise context [.parityResult] premises
          .parityResult .establishedParityAnomaly (by simp) (by rfl)
      have setup : context.framework.FractionalResponseSetup :=
        ⟨parity, nearDegeneracy, lowTemperature, singleLevel⟩
      exact atomClaim context .fractionalSetup
        .fractionalResponseSetup (by rfl) setup
    · exact certifyPremiseFreeAtomStep context
        .calculateJosephsonCurrent .currentCalculation
        .josephsonCurrentCalculation (by decide) (by rfl) calculation
    · apply certifyPremiseAwareStep context .deriveFractionalResponse
        [.fractionalSetup, .currentCalculation] .fractionalResult
        (by decide)
      intro premises
      have setup :=
        atomOfPremise context [.fractionalSetup, .currentCalculation]
          premises .fractionalSetup .fractionalResponseSetup
          (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremise context [.fractionalSetup, .currentCalculation]
          premises .currentCalculation .josephsonCurrentCalculation
          (by simp) (by rfl)
      have result :=
        context.framework
          |>.retained_parity_branch_gives_fractional_josephson_response
            setup selectedCalculation
      exact atomClaim context .fractionalResult
        .establishedFractionalResponse (by rfl) result
  · rfl
  · rfl
  · rfl

theorem parity_switching_noise_route_is_semantically_realized
    (context : SemanticContext T)
    (spectrumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .junctionSpectrum)
    (parityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .parityAnomaly)
    (fractionalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .fractionalJosephsonResponse)
    (inelasticParityViolation :
      context.framework.finiteTemperatureInelasticParityViolationAt
        context.framework.selectedJunction
          context.framework.finiteTemperatureRegime)
    (availableFermion :
      context.framework.availableFermionRequiredForSwitchAt
        context.framework.selectedJunction
          context.framework.finiteTemperatureRegime)
    (rate : context.framework.SwitchingRateCalculation)
    (noise : context.framework.TelegraphNoiseCalculation)
    (candidate :
      context.framework.candidateMaterialAt
        context.framework.hgCdTeCandidate
          context.framework.finiteTemperatureRegime)
    (observationOpen :
      ¬context.framework.experimentalObservationEstablishedAt
        context.framework.hgCdTeCandidate
          context.framework.selectedJunction) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .paritySwitchingNoise := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds switchingNoiseRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.fractionalJosephsonResponse, .parityAnomaly,
          .junctionSpectrum]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact fractionalCertificate
    · exact parityCertificate
    · exact spectrumCertificate
  apply certifyDependentRoute context .paritySwitchingNoise
    switchingNoiseRoute (by rfl) dependencies
  · intro stepId stepMem
    simp [switchingNoiseRoute] at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .stateSwitchingNoiseSetup
        [.fractionalResult] .switchingSetup (by decide)
      intro premises
      have fractional :=
        atomOfPremise context [.fractionalResult] premises
          .fractionalResult .establishedFractionalResponse
          (by simp) (by rfl)
      have setup : context.framework.SwitchingNoiseSetup :=
        ⟨fractional, inelasticParityViolation, availableFermion⟩
      exact atomClaim context .switchingSetup .switchingNoiseSetup
        (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .calculateSwitchingRate
        .rateCalculation .switchingRateCalculation
          (by decide) (by rfl) rate
    · exact certifyPremiseFreeAtomStep context .calculateTelegraphNoise
        .noiseCalculation .telegraphNoiseCalculation
          (by decide) (by rfl) noise
    · have scope :=
        context.framework
          |>.proposed_material_and_probe_retain_open_experimental_status
            candidate observationOpen
      exact certifyPremiseFreeAtomStep context .retainExperimentalScope
        .experimentalScope .experimentalScope (by decide) (by rfl) scope
    · apply certifyPremiseAwareStep context .deriveSwitchingNoise
        [.switchingSetup, .rateCalculation, .noiseCalculation,
          .experimentalScope]
        .switchingResult (by decide)
      intro premises
      have setup :=
        atomOfPremise context
          [.switchingSetup, .rateCalculation, .noiseCalculation,
            .experimentalScope]
          premises .switchingSetup .switchingNoiseSetup
          (by simp) (by rfl)
      have selectedRate :=
        atomOfPremise context
          [.switchingSetup, .rateCalculation, .noiseCalculation,
            .experimentalScope]
          premises .rateCalculation .switchingRateCalculation
          (by simp) (by rfl)
      have selectedNoise :=
        atomOfPremise context
          [.switchingSetup, .rateCalculation, .noiseCalculation,
            .experimentalScope]
          premises .noiseCalculation .telegraphNoiseCalculation
          (by simp) (by rfl)
      have scope :=
        atomOfPremise context
          [.switchingSetup, .rateCalculation, .noiseCalculation,
            .experimentalScope]
          premises .experimentalScope .experimentalScope
          (by simp) (by rfl)
      have result :=
        context.framework
          |>.parity_violating_processes_give_suppressed_switching_and_telegraph_noise
            setup selectedRate selectedNoise scope.1 scope.2
      exact atomClaim context .switchingResult
        .establishedSwitchingNoise (by rfl) result
  · rfl
  · rfl
  · rfl

theorem complete_scoped_result_route_is_semantically_realized
    (context : SemanticContext T)
    (majoranaCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .boundaryMajorana)
    (spectrumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .junctionSpectrum)
    (parityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .parityAnomaly)
    (fractionalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .fractionalJosephsonResponse)
    (switchingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .paritySwitchingNoise) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult := by
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.boundaryMajorana, .junctionSpectrum, .parityAnomaly,
          .fractionalJosephsonResponse, .paritySwitchingNoise]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact majoranaCertificate
    · exact spectrumCertificate
    · exact parityCertificate
    · exact fractionalCertificate
    · exact switchingCertificate
  apply certifyDependentRoute context .completeScopedResult
    completeRoute (by rfl) dependencies
  · intro stepId stepMem
    simp [completeRoute] at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .assembleCompleteResult
      [.majoranaResult, .spectrumResult, .parityResult,
        .fractionalResult, .switchingResult]
      .completeResult (by decide)
    intro premises
    have majorana :=
      atomOfPremise context
        [.majoranaResult, .spectrumResult, .parityResult,
          .fractionalResult, .switchingResult]
        premises .majoranaResult .establishedMajoranaInterface
        (by simp) (by rfl)
    have spectrum :=
      atomOfPremise context
        [.majoranaResult, .spectrumResult, .parityResult,
          .fractionalResult, .switchingResult]
        premises .spectrumResult .establishedJunctionSpectrum
        (by simp) (by rfl)
    have parity :=
      atomOfPremise context
        [.majoranaResult, .spectrumResult, .parityResult,
          .fractionalResult, .switchingResult]
        premises .parityResult .establishedParityAnomaly
        (by simp) (by rfl)
    have fractional :=
      atomOfPremise context
        [.majoranaResult, .spectrumResult, .parityResult,
          .fractionalResult, .switchingResult]
        premises .fractionalResult .establishedFractionalResponse
        (by simp) (by rfl)
    have switching :=
      atomOfPremise context
        [.majoranaResult, .spectrumResult, .parityResult,
          .fractionalResult, .switchingResult]
        premises .switchingResult .establishedSwitchingNoise
        (by simp) (by rfl)
    have result : context.framework.CompleteScopedResult :=
      ⟨majorana, spectrum, parity, fractional, switching⟩
    exact atomClaim context .completeResult .completeScopedResult
      (by rfl) result
  · rfl
  · rfl
  · rfl

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (majoranaCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .boundaryMajorana)
    (spectrumCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .junctionSpectrum)
    (parityCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .parityAnomaly)
    (fractionalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .fractionalJosephsonResponse)
    (switchingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .paritySwitchingNoise)
    (completeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .completeScopedResult) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  intro routeId
  cases routeId with
  | boundaryMajorana => exact majoranaCertificate
  | junctionSpectrum => exact spectrumCertificate
  | parityAnomaly => exact parityCertificate
  | fractionalJosephsonResponse => exact fractionalCertificate
  | paritySwitchingNoise => exact switchingCertificate
  | completeScopedResult => exact completeCertificate

end SemanticContext

end PhysicsLogic.Papers.FuKane2009
