import PhysicsLogic.Papers.Haldane1988
import PhysicsLogic.Papers.Haldane1988.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Haldane 1988

Every source-map atom is interpreted through the paper-local honeycomb,
mass-sign, weak-field spectral-flow, Streda, parity-anomaly, and physical
scope semantics. Source contracts are premise-free only when the paper
supplies them; every output step reconstructs its exact declared premises.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Haldane1988

open PhysicsLogic.Logic

structure SemanticContext (T : HaldaneTypes) where
  framework : PaperFramework T

namespace SemanticContext

variable {T : HaldaneTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .honeycombModelSetup => context.framework.HoneycombModelSetup
  | .zeroNetFluxChirality => context.framework.ZeroNetFluxChiralitySetup
  | .fluxBlochCalculation =>
      context.framework.FluxAndBlochHamiltonianCalculation
  | .blochHamiltonianOutput => context.framework.BlochHamiltonianOutput
  | .bandMassCalculation => context.framework.BandAndMassCalculation
  | .bandMassOutput => context.framework.BandAndMassOutput
  | .establishedHoneycombModel =>
      context.framework.EstablishedHoneycombBandModel
  | .timeReversalReference => context.framework.TrivialReferenceSetup
  | .sameSignRegionSelection => context.framework.SameSignRegionSelection
  | .sameSignMasses =>
      context.framework.cornerMassesHaveSameSignAt
        context.framework.positiveCornerMass
          context.framework.negativeCornerMass context.framework.bandRegime
  | .sameSignDeformationCalculation =>
      context.framework.SameSignDeformationCalculation
  | .gappedDeformation =>
      context.framework.continuousDeformationAt
          context.framework.selectedSameSignDeformation
            context.framework.timeReversalReferenceDescription
              context.framework.trivialDescription context.framework.bandRegime ∧
        context.framework.gapPreservedAlongDeformationAt
          context.framework.selectedSameSignDeformation
            context.framework.blochHamiltonian
              context.framework.occupiedValenceBand
                context.framework.bandRegime
  | .referenceIndexCalculation =>
      context.framework.TrivialReferenceIndexCalculation
  | .referenceZeroIndex => context.framework.TrivialReferenceIndexOutput
  | .trivialIndexTransportCalculation =>
      context.framework.TrivialIndexTransportCalculation
  | .trivialIndexTransport => context.framework.TrivialIndexTransportOutput
  | .trivialZeroHallPhase =>
      context.framework.EstablishedSameSignTrivialPhase
  | .anomalousResponseSetup => context.framework.AnomalousResponseSetup
  | .oppositeMassSelection =>
      context.framework.OppositeMassWeakFieldSelection
  | .oppositeMassProbe => context.framework.OppositeMassProbeOutput
  | .oppositeMassWeakFieldSetup =>
      context.framework.OppositeMassWeakFieldSetup
  | .diracLandauCalculation =>
      context.framework.DiracLandauLevelCalculation
  | .diracLandauLevels => context.framework.DiracLandauLevelOutput
  | .zeroModeSpectralFlow =>
      context.framework.zeroModeFlowDependsOnMassSignAt
        context.framework.weakFieldSpectralData
          context.framework.positiveCornerMass
            context.framework.negativeCornerMass
              context.framework.weakFieldRegime
  | .spectralFlowCountingCalculation =>
      context.framework.SpectralFlowCountingCalculation
  | .oneLevelDensityShift => context.framework.SpectralFlowCountingOutput
  | .stredaRelation =>
      context.framework.stredaRelationConnectsDensityToHallConductanceAt
        context.framework.weakFieldSpectralData
          context.framework.hallConductance context.framework.weakFieldRegime
  | .stredaHallCalculation => context.framework.StredaHallCalculation
  | .stredaHallOutput => context.framework.StredaHallOutput
  | .printedOppositeMassStredaFormula =>
      context.framework.PrintedOppositeMassStredaFormulaAt
  | .anomalousUnitHallPhase =>
      context.framework.EstablishedAnomalousHallPhase
  | .phaseDiagramCalculation => context.framework.PhaseDiagramCalculation
  | .phaseDiagram =>
      context.framework.phaseBoundaryConditionCalculatedAt
        context.framework.positiveCornerMass
          context.framework.negativeCornerMass context.framework.bandRegime
  | .criticalFermionCalculation =>
      context.framework.CriticalFermionCalculation
  | .criticalUndoubledFermion =>
      context.framework.CriticalFermionInterpretation
  | .continuumAmbiguityCalculation =>
      context.framework.ContinuumHallAmbiguityCalculation
  | .continuumHalfIntegerAmbiguity =>
      context.framework.ContinuumHallAmbiguityInterpretation
  | .latticeRestorationCalculation =>
      context.framework.LatticeIntegerRestorationCalculation
  | .latticeIntegerRestoration =>
      context.framework.LatticeIntegerRestorationInterpretation
  | .parityAnomalyInterpretation =>
      context.framework.ParityAnomalyInterpretation
  | .spinAndRealizabilityScope =>
      context.framework.SpinAndRealizabilityScope
  | .completeScopedResult => context.framework.CompleteScopedResult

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

/-- The equation-(1) source atom retains all four physical Bloch coefficients. -/
theorem bloch_output_source_atom_retains_printed_pauli_coefficients
    (context : SemanticContext T)
    (output : context.interpretAtom .blochHamiltonianOutput) :
    context.framework.PrintedBlochHamiltonianFormulaAt :=
  output.2.2.2

/-- The weak-field source atom retains the valley ladder and unpaired zero mode. -/
theorem landau_output_source_atom_retains_printed_valley_spectrum
    (context : SemanticContext T)
    (output : context.interpretAtom .diracLandauLevels) :
    context.framework.PrintedDiracLandauSpectrumFormulaAt :=
  output.2.2.2.2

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
    (stepId : StepId) (claimId : ClaimId)
    (stepLookup : argument.stepRule? stepId = some ([], claimId))
    (holds : argument.ClaimHolds context.interpretAtom claimId) :
    argument.StepSound context.interpretAtom stepId :=
  PaperArgument.stepSound_of_conclusion_lookup
    argument context.interpretAtom stepId claimId
      (by decide) stepLookup holds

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
    (stepId : StepId) (premiseIds : List ClaimId)
    (claimId : ClaimId) (atom : Atom)
    (stepLookup :
      argument.stepRule? stepId = some (premiseIds, claimId))
    (formulaLookup : argument.claimFormula? claimId = some (.atom atom))
    (derive :
      argument.ClaimsHold context.interpretAtom premiseIds ->
        context.interpretAtom atom) :
    argument.StepSound context.interpretAtom stepId :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom stepId premiseIds claimId
      (by decide) stepLookup (fun premises =>
        atomClaim context claimId atom formulaLookup (derive premises))

private theorem certifyRoute
    (context : SemanticContext T)
    (id : RouteId)
    (route : ArgumentRoute RouteId RouteKind StepId ClaimId)
    (lookup : routedArgument.route? id = some route)
    (dependencies : routedArgument.RoutesSemanticallyCertified
      context.interpretAtom (routedArgument.routeDependencyIds route))
    (stepsSound : argument.StepsSound context.interpretAtom route.steps)
    (derivable : RoutedArgument.stepsDerivableFrom argument
      (routedArgument.routeDependencyClaims route) route.steps = true)
    (noReductio : RoutedArgument.stepsContainNoReductio argument
      route.steps = true)
    (outputs : route.outputs.all
      (RoutedArgument.claimsAfterSteps argument
        (routedArgument.routeDependencyClaims route) route.steps).contains =
          true) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom id :=
  RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom id route lookup (by decide)
      dependencies stepsSound derivable noReductio outputs

theorem honeycomb_band_model_route_is_semantically_realized
    (context : SemanticContext T)
    (model : context.framework.HoneycombModelSetup)
    (flux : context.framework.ZeroNetFluxChiralitySetup)
    (bloch : context.framework.FluxAndBlochHamiltonianCalculation)
    (band : context.framework.BandAndMassCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .honeycombBandModel := by
  have stepsSound :
      argument.StepsSound context.interpretAtom modelRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateHoneycombModel, .stateZeroNetFluxChirality,
        .supplyBlochCalculation, .deriveBlochHamiltonian,
        .supplyBandMassCalculation, .deriveBandMasses,
        .assembleModelResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateHoneycombModel
        .modelSetup .honeycombModelSetup (by decide) (by rfl) model
    · exact certifyPremiseFreeAtomStep context .stateZeroNetFluxChirality
        .zeroFluxChirality .zeroNetFluxChirality (by decide) (by rfl) flux
    · exact certifyPremiseFreeAtomStep context .supplyBlochCalculation
        .blochCalculation .fluxBlochCalculation (by decide) (by rfl) bloch
    · apply certifyPremiseAwareAtomStep context .deriveBlochHamiltonian
        [.modelSetup, .zeroFluxChirality, .blochCalculation]
          .blochOutput .blochHamiltonianOutput (by decide) (by rfl)
      intro premises
      have selectedModel := atomOfPremiseIn context premises
        .modelSetup .honeycombModelSetup (by simp) (by rfl)
      have selectedFlux := atomOfPremiseIn context premises
        .zeroFluxChirality .zeroNetFluxChirality (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .blochCalculation .fluxBlochCalculation (by simp) (by rfl)
      exact context.framework
        |>.flux_and_bloch_calculation_applies_to_selected_model
          selectedModel selectedFlux selectedCalculation
    · exact certifyPremiseFreeAtomStep context .supplyBandMassCalculation
        .massCalculation .bandMassCalculation (by decide) (by rfl) band
    · apply certifyPremiseAwareAtomStep context .deriveBandMasses
        [.blochOutput, .massCalculation] .massOutput .bandMassOutput
          (by decide) (by rfl)
      intro premises
      have selectedBloch := atomOfPremiseIn context premises
        .blochOutput .blochHamiltonianOutput (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .massCalculation .bandMassCalculation (by simp) (by rfl)
      exact context.framework
        |>.band_and_mass_calculation_applies_to_bloch_output
          selectedBloch selectedCalculation
    · apply certifyPremiseAwareAtomStep context .assembleModelResult
        [.modelSetup, .zeroFluxChirality, .blochOutput, .massOutput]
          .modelResult .establishedHoneycombModel (by decide) (by rfl)
      intro premises
      have selectedModel := atomOfPremiseIn context premises
        .modelSetup .honeycombModelSetup (by simp) (by rfl)
      have selectedFlux := atomOfPremiseIn context premises
        .zeroFluxChirality .zeroNetFluxChirality (by simp) (by rfl)
      have selectedBloch := atomOfPremiseIn context premises
        .blochOutput .blochHamiltonianOutput (by simp) (by rfl)
      have selectedBand := atomOfPremiseIn context premises
        .massOutput .bandMassOutput (by simp) (by rfl)
      exact context.framework
        |>.selected_model_outputs_establish_the_gapped_band_model
          selectedModel selectedFlux selectedBloch selectedBand
  have dependencies : routedArgument.RoutesSemanticallyCertified
      context.interpretAtom (routedArgument.routeDependencyIds modelRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .honeycombBandModel modelRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem same_sign_trivial_phase_route_is_semantically_realized
    (context : SemanticContext T)
    (modelCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .honeycombBandModel)
    (reference : context.framework.TrivialReferenceSetup)
    (selection : context.framework.SameSignRegionSelection)
    (deformation : context.framework.SameSignDeformationCalculation)
    (referenceIndex : context.framework.TrivialReferenceIndexCalculation)
    (transport : context.framework.TrivialIndexTransportCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .sameSignTrivialPhase := by
  have stepsSound :
      argument.StepsSound context.interpretAtom trivialRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateTimeReversalReference, .supplySameSignSelection,
        .deriveSameSignMasses, .supplySameSignDeformationCalculation,
        .deriveGappedDeformation, .supplyReferenceIndexCalculation,
        .deriveReferenceZeroIndex, .supplyTrivialIndexTransportCalculation,
        .deriveTrivialIndexTransport, .deriveTrivialPhase]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateTimeReversalReference
        .referencePhase .timeReversalReference (by decide) (by rfl)
          reference
    · exact certifyPremiseFreeAtomStep context .supplySameSignSelection
        .sameSignSelection .sameSignRegionSelection (by decide) (by rfl)
          selection
    · apply certifyPremiseAwareAtomStep context .deriveSameSignMasses
        [.massOutput, .sameSignSelection] .sameSign .sameSignMasses
          (by decide) (by rfl)
      intro premises
      have selectedMasses := atomOfPremiseIn context premises
        .massOutput .bandMassOutput (by simp) (by rfl)
      have selectedSelection := atomOfPremiseIn context premises
        .sameSignSelection .sameSignRegionSelection (by simp) (by rfl)
      exact context.framework
        |>.same_sign_selection_applies_to_mass_output
          selectedMasses selectedSelection
    · exact certifyPremiseFreeAtomStep context
        .supplySameSignDeformationCalculation .deformationCalculation
          .sameSignDeformationCalculation (by decide) (by rfl)
            deformation
    · apply certifyPremiseAwareAtomStep context .deriveGappedDeformation
        [.sameSign, .deformationCalculation] .deformation
          .gappedDeformation (by decide) (by rfl)
      intro premises
      have selectedSign := atomOfPremiseIn context premises
        .sameSign .sameSignMasses (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .deformationCalculation .sameSignDeformationCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.same_sign_deformation_calculation_applies
          selectedSign selectedCalculation
    · exact certifyPremiseFreeAtomStep context
        .supplyReferenceIndexCalculation .referenceIndexCalculation
          .referenceIndexCalculation (by decide) (by rfl) referenceIndex
    · apply certifyPremiseAwareAtomStep context .deriveReferenceZeroIndex
        [.referencePhase, .referenceIndexCalculation]
          .referenceZeroIndex .referenceZeroIndex (by decide) (by rfl)
      intro premises
      have selectedReference := atomOfPremiseIn context premises
        .referencePhase .timeReversalReference (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .referenceIndexCalculation .referenceIndexCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.trivial_reference_index_calculation_applies
          selectedReference selectedCalculation
    · exact certifyPremiseFreeAtomStep context
        .supplyTrivialIndexTransportCalculation .transportCalculation
          .trivialIndexTransportCalculation (by decide) (by rfl) transport
    · apply certifyPremiseAwareAtomStep context
        .deriveTrivialIndexTransport
        [.sameSign, .deformation, .referenceZeroIndex,
          .transportCalculation]
          .transportOutput .trivialIndexTransport (by decide) (by rfl)
      intro premises
      have selectedSign := atomOfPremiseIn context premises
        .sameSign .sameSignMasses (by simp) (by rfl)
      have selectedDeformation := atomOfPremiseIn context premises
        .deformation .gappedDeformation (by simp) (by rfl)
      have selectedZero := atomOfPremiseIn context premises
        .referenceZeroIndex .referenceZeroIndex (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .transportCalculation .trivialIndexTransportCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.trivial_index_transport_calculation_applies
          selectedSign selectedDeformation selectedZero selectedCalculation
    · apply certifyPremiseAwareAtomStep context .deriveTrivialPhase
        [.referencePhase, .sameSign, .deformation, .referenceZeroIndex,
          .transportOutput]
          .trivialPhase .trivialZeroHallPhase (by decide) (by rfl)
      intro premises
      have selectedReference := atomOfPremiseIn context premises
        .referencePhase .timeReversalReference (by simp) (by rfl)
      have selectedSign := atomOfPremiseIn context premises
        .sameSign .sameSignMasses (by simp) (by rfl)
      have selectedDeformation := atomOfPremiseIn context premises
        .deformation .gappedDeformation (by simp) (by rfl)
      have selectedZero := atomOfPremiseIn context premises
        .referenceZeroIndex .referenceZeroIndex (by simp) (by rfl)
      have selectedTransport := atomOfPremiseIn context premises
        .transportOutput .trivialIndexTransport (by simp) (by rfl)
      exact context.framework
        |>.same_sign_outputs_establish_the_zero_hall_reference_phase
          selectedReference selectedSign selectedDeformation selectedZero
            selectedTransport
  have dependencies : routedArgument.RoutesSemanticallyCertified
      context.interpretAtom (routedArgument.routeDependencyIds trivialRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.honeycombBandModel]
    intro routeId routeMem
    simp at routeMem
    exact routeMem ▸ modelCertificate
  exact certifyRoute context .sameSignTrivialPhase trivialRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem opposite_sign_anomalous_phase_route_is_semantically_realized
    (context : SemanticContext T)
    (modelCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .honeycombBandModel)
    (response : context.framework.AnomalousResponseSetup)
    (selection : context.framework.OppositeMassWeakFieldSelection)
    (landau : context.framework.DiracLandauLevelCalculation)
    (counting : context.framework.SpectralFlowCountingCalculation)
    (streda :
      context.framework.stredaRelationConnectsDensityToHallConductanceAt
        context.framework.weakFieldSpectralData
          context.framework.hallConductance context.framework.weakFieldRegime)
    (hall : context.framework.StredaHallCalculation)
    (phaseDiagram : context.framework.PhaseDiagramCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oppositeSignAnomalousPhase := by
  have stepsSound :
      argument.StepsSound context.interpretAtom anomalousRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateAnomalousResponseSetup, .supplyOppositeMassSelection,
        .deriveOppositeMassProbe, .assembleOppositeMassWeakFieldSetup,
        .supplyDiracLandauCalculation, .deriveDiracLandauLevels,
        .extractZeroModeSpectralFlow,
        .supplySpectralFlowCountingCalculation, .deriveOneLevelDensityShift,
        .stateStredaRelation, .supplyStredaHallCalculation,
        .deriveStredaHallOutput, .retainPrintedOppositeMassStredaFormula,
        .deriveAnomalousPhase,
        .supplyPhaseDiagramCalculation, .derivePhaseDiagram]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateAnomalousResponseSetup
        .responseSetup .anomalousResponseSetup (by decide) (by rfl)
          response
    · exact certifyPremiseFreeAtomStep context .supplyOppositeMassSelection
        .oppositeMassSelection .oppositeMassSelection (by decide) (by rfl)
          selection
    · apply certifyPremiseAwareAtomStep context .deriveOppositeMassProbe
        [.massOutput, .oppositeMassSelection] .oppositeMassProbe
          .oppositeMassProbe (by decide) (by rfl)
      intro premises
      have selectedMasses := atomOfPremiseIn context premises
        .massOutput .bandMassOutput (by simp) (by rfl)
      have selectedSelection := atomOfPremiseIn context premises
        .oppositeMassSelection .oppositeMassSelection (by simp) (by rfl)
      exact context.framework
        |>.opposite_mass_selection_applies_to_mass_output
          selectedMasses selectedSelection
    · apply certifyPremiseAwareAtomStep context
        .assembleOppositeMassWeakFieldSetup
        [.modelResult, .responseSetup, .oppositeMassProbe]
          .oppositeMassSetup .oppositeMassWeakFieldSetup
            (by decide) (by rfl)
      intro premises
      have selectedModel := atomOfPremiseIn context premises
        .modelResult .establishedHoneycombModel (by simp) (by rfl)
      have selectedResponse := atomOfPremiseIn context premises
        .responseSetup .anomalousResponseSetup (by simp) (by rfl)
      have selectedProbe := atomOfPremiseIn context premises
        .oppositeMassProbe .oppositeMassProbe (by simp) (by rfl)
      exact context.framework
        |>.model_response_and_probe_establish_opposite_mass_weak_field_setup
          selectedModel selectedResponse selectedProbe
    · exact certifyPremiseFreeAtomStep context .supplyDiracLandauCalculation
        .landauCalculation .diracLandauCalculation (by decide) (by rfl)
          landau
    · apply certifyPremiseAwareAtomStep context .deriveDiracLandauLevels
        [.oppositeMassSetup, .landauCalculation]
          .landauOutput .diracLandauLevels (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .oppositeMassSetup .oppositeMassWeakFieldSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .landauCalculation .diracLandauCalculation (by simp) (by rfl)
      exact context.framework
        |>.dirac_landau_level_calculation_applies
          selectedSetup selectedCalculation
    · apply certifyPremiseAwareAtomStep context
        .extractZeroModeSpectralFlow [.landauOutput]
          .spectralFlow .zeroModeSpectralFlow (by decide) (by rfl)
      intro premises
      have selectedLandau := atomOfPremiseIn context premises
        .landauOutput .diracLandauLevels (by simp) (by rfl)
      exact selectedLandau.2.2.2.1
    · exact certifyPremiseFreeAtomStep context
        .supplySpectralFlowCountingCalculation .countingCalculation
          .spectralFlowCountingCalculation (by decide) (by rfl) counting
    · apply certifyPremiseAwareAtomStep context
        .deriveOneLevelDensityShift
        [.oppositeMassSetup, .spectralFlow, .countingCalculation]
          .densityShift .oneLevelDensityShift (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .oppositeMassSetup .oppositeMassWeakFieldSetup (by simp) (by rfl)
      have selectedFlow := atomOfPremiseIn context premises
        .spectralFlow .zeroModeSpectralFlow (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .countingCalculation .spectralFlowCountingCalculation
          (by simp) (by rfl)
      exact selectedCalculation selectedSetup.2.1 selectedFlow
    · exact certifyPremiseFreeAtomStep context .stateStredaRelation
        .stredaRelation .stredaRelation (by decide) (by rfl) streda
    · exact certifyPremiseFreeAtomStep context .supplyStredaHallCalculation
        .stredaCalculation .stredaHallCalculation (by decide) (by rfl)
          hall
    · apply certifyPremiseAwareAtomStep context .deriveStredaHallOutput
        [.densityShift, .stredaRelation, .stredaCalculation]
          .stredaOutput .stredaHallOutput (by decide) (by rfl)
      intro premises
      have selectedDensity := atomOfPremiseIn context premises
        .densityShift .oneLevelDensityShift (by simp) (by rfl)
      have selectedRelation := atomOfPremiseIn context premises
        .stredaRelation .stredaRelation (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .stredaCalculation .stredaHallCalculation (by simp) (by rfl)
      exact context.framework
        |>.streda_hall_calculation_applies
          selectedDensity.2 selectedRelation selectedCalculation
    · apply certifyPremiseAwareAtomStep context
        .retainPrintedOppositeMassStredaFormula
        [.densityShift, .stredaRelation, .stredaCalculation]
          .stredaFormula .printedOppositeMassStredaFormula
            (by decide) (by rfl)
      intro premises
      have selectedDensity := atomOfPremiseIn context premises
        .densityShift .oneLevelDensityShift (by simp) (by rfl)
      have selectedRelation := atomOfPremiseIn context premises
        .stredaRelation .stredaRelation (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .stredaCalculation .stredaHallCalculation (by simp) (by rfl)
      exact context.framework
        |>.streda_hall_calculation_retains_printed_mass_and_response_formula
          selectedDensity.2 selectedRelation selectedCalculation
    · apply certifyPremiseAwareAtomStep context .deriveAnomalousPhase
        [.oppositeMassSetup, .landauOutput, .densityShift,
          .stredaRelation, .stredaOutput]
          .anomalousPhase .anomalousUnitHallPhase (by decide) (by rfl)
      intro premises
      have selectedSetup := atomOfPremiseIn context premises
        .oppositeMassSetup .oppositeMassWeakFieldSetup (by simp) (by rfl)
      have selectedLandau := atomOfPremiseIn context premises
        .landauOutput .diracLandauLevels (by simp) (by rfl)
      have selectedDensity := atomOfPremiseIn context premises
        .densityShift .oneLevelDensityShift (by simp) (by rfl)
      have selectedRelation := atomOfPremiseIn context premises
        .stredaRelation .stredaRelation (by simp) (by rfl)
      have selectedStreda := atomOfPremiseIn context premises
        .stredaOutput .stredaHallOutput (by simp) (by rfl)
      exact context.framework
        |>.opposite_mass_outputs_establish_unit_integer_hall_response
          selectedSetup selectedLandau selectedDensity selectedRelation
            selectedStreda
    · exact certifyPremiseFreeAtomStep context .supplyPhaseDiagramCalculation
        .phaseDiagramCalculation .phaseDiagramCalculation (by decide)
          (by rfl) phaseDiagram
    · apply certifyPremiseAwareAtomStep context .derivePhaseDiagram
        [.massOutput, .phaseDiagramCalculation]
          .phaseDiagram .phaseDiagram (by decide) (by rfl)
      intro premises
      have selectedMasses := atomOfPremiseIn context premises
        .massOutput .bandMassOutput (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .phaseDiagramCalculation .phaseDiagramCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.phase_diagram_calculation_applies_to_mass_output
          selectedMasses selectedCalculation
  have dependencies : routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        (routedArgument.routeDependencyIds anomalousRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.honeycombBandModel]
    intro routeId routeMem
    simp at routeMem
    exact routeMem ▸ modelCertificate
  exact certifyRoute context .oppositeSignAnomalousPhase anomalousRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem parity_anomaly_interpretation_route_is_semantically_realized
    (context : SemanticContext T)
    (modelCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .honeycombBandModel)
    (anomalousCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oppositeSignAnomalousPhase)
    (critical : context.framework.CriticalFermionCalculation)
    (continuum : context.framework.ContinuumHallAmbiguityCalculation)
    (lattice : context.framework.LatticeIntegerRestorationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .parityAnomalyInterpretation := by
  have stepsSound :
      argument.StepsSound context.interpretAtom parityRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyCriticalFermionCalculation,
        .deriveCriticalUndoubledFermion,
        .supplyContinuumAmbiguityCalculation, .deriveContinuumAmbiguity,
        .supplyLatticeRestorationCalculation, .deriveLatticeRestoration,
        .assembleParityInterpretation]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .supplyCriticalFermionCalculation .criticalCalculation
          .criticalFermionCalculation (by decide) (by rfl) critical
    · apply certifyPremiseAwareAtomStep context
        .deriveCriticalUndoubledFermion
        [.phaseDiagram, .criticalCalculation]
          .criticalFermion .criticalUndoubledFermion (by decide) (by rfl)
      intro premises
      have selectedDiagram := atomOfPremiseIn context premises
        .phaseDiagram .phaseDiagram (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .criticalCalculation .criticalFermionCalculation (by simp) (by rfl)
      exact context.framework
        |>.critical_fermion_calculation_applies
          selectedDiagram selectedCalculation
    · exact certifyPremiseFreeAtomStep context
        .supplyContinuumAmbiguityCalculation .continuumCalculation
          .continuumAmbiguityCalculation (by decide) (by rfl) continuum
    · apply certifyPremiseAwareAtomStep context .deriveContinuumAmbiguity
        [.criticalFermion, .continuumCalculation]
          .continuumAmbiguity .continuumHalfIntegerAmbiguity
            (by decide) (by rfl)
      intro premises
      have selectedCritical := atomOfPremiseIn context premises
        .criticalFermion .criticalUndoubledFermion (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .continuumCalculation .continuumAmbiguityCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.continuum_hall_ambiguity_calculation_applies
          selectedCritical selectedCalculation
    · exact certifyPremiseFreeAtomStep context
        .supplyLatticeRestorationCalculation .latticeCalculation
          .latticeRestorationCalculation (by decide) (by rfl) lattice
    · apply certifyPremiseAwareAtomStep context .deriveLatticeRestoration
        [.continuumAmbiguity, .anomalousPhase, .latticeCalculation]
          .latticeRestoration .latticeIntegerRestoration
            (by decide) (by rfl)
      intro premises
      have selectedContinuum := atomOfPremiseIn context premises
        .continuumAmbiguity .continuumHalfIntegerAmbiguity
          (by simp) (by rfl)
      have selectedAnomalous := atomOfPremiseIn context premises
        .anomalousPhase .anomalousUnitHallPhase (by simp) (by rfl)
      have selectedCalculation := atomOfPremiseIn context premises
        .latticeCalculation .latticeRestorationCalculation
          (by simp) (by rfl)
      exact context.framework
        |>.lattice_integer_restoration_calculation_applies
          selectedContinuum selectedAnomalous selectedCalculation
    · apply certifyPremiseAwareAtomStep context .assembleParityInterpretation
        [.criticalFermion, .continuumAmbiguity, .latticeRestoration]
          .parityInterpretation .parityAnomalyInterpretation
            (by decide) (by rfl)
      intro premises
      have selectedCritical := atomOfPremiseIn context premises
        .criticalFermion .criticalUndoubledFermion (by simp) (by rfl)
      have selectedContinuum := atomOfPremiseIn context premises
        .continuumAmbiguity .continuumHalfIntegerAmbiguity
          (by simp) (by rfl)
      have selectedLattice := atomOfPremiseIn context premises
        .latticeRestoration .latticeIntegerRestoration (by simp) (by rfl)
      exact context.framework
        |>.critical_mode_continuum_ambiguity_and_lattice_completion_establish_parity_interpretation
          selectedCritical selectedContinuum selectedLattice
  have dependencies : routedArgument.RoutesSemanticallyCertified
      context.interpretAtom (routedArgument.routeDependencyIds parityRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.oppositeSignAnomalousPhase, .honeycombBandModel]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact anomalousCertificate
    · exact modelCertificate
  exact certifyRoute context .parityAnomalyInterpretation parityRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem scope_and_conclusion_route_is_semantically_realized
    (context : SemanticContext T)
    (modelCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .honeycombBandModel)
    (trivialCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .sameSignTrivialPhase)
    (anomalousCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .oppositeSignAnomalousPhase)
    (parityCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .parityAnomalyInterpretation)
    (scope : context.framework.SpinAndRealizabilityScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .scopeAndConclusion := by
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSpinAndRealizabilityScope, .assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateSpinAndRealizabilityScope .physicalScope
          .spinAndRealizabilityScope (by decide) (by rfl) scope
    · apply certifyPremiseAwareAtomStep context .assembleCompleteResult
        [.modelResult, .trivialPhase, .anomalousPhase, .phaseDiagram,
          .parityInterpretation, .physicalScope]
          .completeResult .completeScopedResult (by decide) (by rfl)
      intro premises
      have selectedModel := atomOfPremiseIn context premises
        .modelResult .establishedHoneycombModel (by simp) (by rfl)
      have selectedTrivial := atomOfPremiseIn context premises
        .trivialPhase .trivialZeroHallPhase (by simp) (by rfl)
      have selectedAnomalous := atomOfPremiseIn context premises
        .anomalousPhase .anomalousUnitHallPhase (by simp) (by rfl)
      have selectedDiagram := atomOfPremiseIn context premises
        .phaseDiagram .phaseDiagram (by simp) (by rfl)
      have selectedParity := atomOfPremiseIn context premises
        .parityInterpretation .parityAnomalyInterpretation
          (by simp) (by rfl)
      have selectedScope := atomOfPremiseIn context premises
        .physicalScope .spinAndRealizabilityScope (by simp) (by rfl)
      exact context.framework
        |>.model_phase_outputs_and_scope_establish_complete_result
          selectedModel selectedTrivial selectedAnomalous selectedDiagram
            selectedParity selectedScope
  have dependencies : routedArgument.RoutesSemanticallyCertified
      context.interpretAtom (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.honeycombBandModel, .sameSignTrivialPhase,
          .oppositeSignAnomalousPhase, .parityAnomalyInterpretation]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact modelCertificate
    · exact trivialCertificate
    · exact anomalousCertificate
    · exact parityCertificate
  exact certifyRoute context .scopeAndConclusion scopeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

/-- Raw paper-local inputs construct every Haldane 1988 route in order. -/
theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (model : context.framework.HoneycombModelSetup)
    (flux : context.framework.ZeroNetFluxChiralitySetup)
    (bloch : context.framework.FluxAndBlochHamiltonianCalculation)
    (band : context.framework.BandAndMassCalculation)
    (reference : context.framework.TrivialReferenceSetup)
    (sameSignSelection : context.framework.SameSignRegionSelection)
    (deformation : context.framework.SameSignDeformationCalculation)
    (referenceIndex : context.framework.TrivialReferenceIndexCalculation)
    (transport : context.framework.TrivialIndexTransportCalculation)
    (response : context.framework.AnomalousResponseSetup)
    (oppositeSelection : context.framework.OppositeMassWeakFieldSelection)
    (landau : context.framework.DiracLandauLevelCalculation)
    (counting : context.framework.SpectralFlowCountingCalculation)
    (streda :
      context.framework.stredaRelationConnectsDensityToHallConductanceAt
        context.framework.weakFieldSpectralData
          context.framework.hallConductance context.framework.weakFieldRegime)
    (hall : context.framework.StredaHallCalculation)
    (phaseDiagram : context.framework.PhaseDiagramCalculation)
    (critical : context.framework.CriticalFermionCalculation)
    (continuum : context.framework.ContinuumHallAmbiguityCalculation)
    (lattice : context.framework.LatticeIntegerRestorationCalculation)
    (scope : context.framework.SpinAndRealizabilityScope) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have modelCertificate :=
    honeycomb_band_model_route_is_semantically_realized context
      model flux bloch band
  have trivialCertificate :=
    same_sign_trivial_phase_route_is_semantically_realized context
      modelCertificate reference sameSignSelection deformation
        referenceIndex transport
  have anomalousCertificate :=
    opposite_sign_anomalous_phase_route_is_semantically_realized context
      modelCertificate response oppositeSelection landau counting streda hall
        phaseDiagram
  have parityCertificate :=
    parity_anomaly_interpretation_route_is_semantically_realized context
      modelCertificate anomalousCertificate critical continuum lattice
  have scopeCertificate :=
    scope_and_conclusion_route_is_semantically_realized context
      modelCertificate trivialCertificate anomalousCertificate
        parityCertificate scope
  intro routeId _
  cases routeId <;> assumption

/-- No completed route certificate is needed to cover a route identifier. -/
theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (model : context.framework.HoneycombModelSetup)
    (flux : context.framework.ZeroNetFluxChiralitySetup)
    (bloch : context.framework.FluxAndBlochHamiltonianCalculation)
    (band : context.framework.BandAndMassCalculation)
    (reference : context.framework.TrivialReferenceSetup)
    (sameSignSelection : context.framework.SameSignRegionSelection)
    (deformation : context.framework.SameSignDeformationCalculation)
    (referenceIndex : context.framework.TrivialReferenceIndexCalculation)
    (transport : context.framework.TrivialIndexTransportCalculation)
    (response : context.framework.AnomalousResponseSetup)
    (oppositeSelection : context.framework.OppositeMassWeakFieldSelection)
    (landau : context.framework.DiracLandauLevelCalculation)
    (counting : context.framework.SpectralFlowCountingCalculation)
    (streda :
      context.framework.stredaRelationConnectsDensityToHallConductanceAt
        context.framework.weakFieldSpectralData
          context.framework.hallConductance context.framework.weakFieldRegime)
    (hall : context.framework.StredaHallCalculation)
    (phaseDiagram : context.framework.PhaseDiagramCalculation)
    (critical : context.framework.CriticalFermionCalculation)
    (continuum : context.framework.ContinuumHallAmbiguityCalculation)
    (lattice : context.framework.LatticeIntegerRestorationCalculation)
    (scope : context.framework.SpinAndRealizabilityScope) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have routesCertified :=
    all_routes_are_semantically_realizable context model flux bloch band
      reference sameSignSelection deformation referenceIndex transport
        response oppositeSelection landau counting streda hall phaseDiagram
          critical continuum lattice scope
  intro routeId
  exact routesCertified routeId (by cases routeId <;> native_decide)

end SemanticContext

end PhysicsLogic.Papers.Haldane1988
