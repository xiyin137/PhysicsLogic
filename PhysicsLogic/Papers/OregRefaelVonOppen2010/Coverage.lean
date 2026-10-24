import PhysicsLogic.Papers.OregRefaelVonOppen2010
import PhysicsLogic.Papers.OregRefaelVonOppen2010.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Oreg-Refael-von Oppen 2010

Every source-map atom is interpreted by paper-local quantum-wire semantics.
Route certificates establish dependency availability only; every dependent
setup, result, and synthesis step reconstructs its semantics from the exact
declared premise map.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.OregRefaelVonOppen2010

open PhysicsLogic.Logic

universe u

structure SemanticContext (T : OregTypes) where
  framework : HelicalWireFramework T

namespace SemanticContext

variable {T : OregTypes}

open HelicalWireFramework

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .uniformWireSetup => context.framework.UniformWireSetup
  | .uniformSpectrumCalculation =>
      context.framework.UniformSpectrumCalculation
  | .twoGappedPhases =>
      context.framework.UniformPhaseResult ∧
        context.framework.OriginalUniformSpectrumFormulaPackageAt
  | .helicalLiquidLocalSetup =>
      context.framework.HelicalLiquidLocalSetup
  | .helicalLiquidSetup => context.framework.HelicalLiquidSetup
  | .helicalTransportCalculation =>
      context.framework.HelicalLiquidCalculation
  | .qualifiedHelicalLiquid => context.framework.HelicalLiquidResult
  | .zeemanInterfaceLocalSetup =>
      context.framework.InterfaceLocalSetup
        .zeemanField context.framework.zeemanProfile
          context.framework.zeemanInterface
  | .zeemanInterfaceSetup =>
      context.framework.InterfaceSetup
        .zeemanField context.framework.zeemanProfile
          context.framework.zeemanInterface
  | .zeemanInterfaceCalculation =>
      context.framework.ExactInterfaceCalculation
        .zeemanField context.framework.zeemanProfile
          context.framework.zeemanInterface
            context.framework.zeemanInterfaceHamiltonian
              context.framework.zeemanMode
  | .zeemanMajoranaMode =>
      context.framework.ExactInterfaceResult
        .zeemanField context.framework.zeemanProfile
          context.framework.zeemanInterface
            context.framework.zeemanInterfaceHamiltonian
              context.framework.zeemanMode
  | .pairingInterfaceLocalSetup =>
      context.framework.InterfaceLocalSetup
        .pairingGap context.framework.pairingProfile
          context.framework.pairingInterface
  | .pairingInterfaceSetup =>
      context.framework.InterfaceSetup
        .pairingGap context.framework.pairingProfile
          context.framework.pairingInterface
  | .pairingInterfaceCalculation =>
      context.framework.ExactInterfaceCalculation
        .pairingGap context.framework.pairingProfile
          context.framework.pairingInterface
            context.framework.pairingInterfaceHamiltonian
              context.framework.pairingMode
  | .pairingMajoranaMode =>
      context.framework.ExactInterfaceResult
        .pairingGap context.framework.pairingProfile
          context.framework.pairingInterface
            context.framework.pairingInterfaceHamiltonian
              context.framework.pairingMode
  | .chemicalInterfaceLocalSetup =>
      context.framework.InterfaceLocalSetup
        .chemicalPotential context.framework.chemicalPotentialProfile
          context.framework.chemicalPotentialInterface
  | .chemicalInterfaceSetup =>
      context.framework.InterfaceSetup
        .chemicalPotential context.framework.chemicalPotentialProfile
          context.framework.chemicalPotentialInterface
  | .chemicalInterfaceCalculation =>
      context.framework.ChemicalPotentialInterfaceCalculation
  | .chemicalMajoranaMode =>
      context.framework.ChemicalPotentialInterfaceResult
  | .pairingSignLocalSetup => context.framework.PairingSignLocalSetup
  | .pairingSignSetup => context.framework.PairingSignSetup
  | .pairingSignCalculation => context.framework.PairingSignCalculation
  | .twoPairingSignModes => context.framework.PairingSignResult
  | .experimentalLocalSetup => context.framework.ExperimentalLocalSetup
  | .experimentalSetup => context.framework.ExperimentalSetup
  | .experimentalResponseCalculation =>
      context.framework.ExperimentalResponseCalculation
  | .vortexExpectation =>
      context.framework.ExperimentalVortexExpectation
  | .deferredExperimentalScope =>
      context.framework.DeferredExperimentalScope
  | .qualifiedExperimentalAssessment =>
      context.framework.QualifiedExperimentalResult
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

theorem uniform_phase_atom_retains_four_term_bdg_hamiltonian
    (context : SemanticContext T)
    (result : context.interpretAtom .twoGappedPhases) :
    context.framework.SelectedBdGHamiltonianFormulaAt :=
  context.framework.uniform_phase_result_retains_four_term_bdg_hamiltonian
    result.1

theorem helical_atom_retains_original_conductance_plateaus
    (context : SemanticContext T)
    (result : context.interpretAtom .qualifiedHelicalLiquid) :
    context.framework.SelectedCleanConductanceFormulaAt :=
  context.framework.helical_liquid_result_retains_printed_conductance_plateaus
    result

theorem zeeman_atom_retains_original_oscillator_and_operator
    (context : SemanticContext T)
    (result : context.interpretAtom .zeemanMajoranaMode) :
    context.framework.SelectedLinearInterfaceFormulaAt
      .zeemanField context.framework.zeemanInterfaceHamiltonian
        context.framework.zeemanInterface context.framework.zeemanMode :=
  context.framework.exact_interface_result_retains_original_oscillator_and_operator
    .zeemanField context.framework.zeemanProfile
      context.framework.zeemanInterface
        context.framework.zeemanInterfaceHamiltonian
          context.framework.zeemanMode result

theorem pairing_atom_retains_original_oscillator_and_operator
    (context : SemanticContext T)
    (result : context.interpretAtom .pairingMajoranaMode) :
    context.framework.SelectedLinearInterfaceFormulaAt
      .pairingGap context.framework.pairingInterfaceHamiltonian
        context.framework.pairingInterface context.framework.pairingMode :=
  context.framework.exact_interface_result_retains_original_oscillator_and_operator
    .pairingGap context.framework.pairingProfile
      context.framework.pairingInterface
        context.framework.pairingInterfaceHamiltonian
          context.framework.pairingMode result

theorem chemical_atom_retains_printed_matching_formula
    (context : SemanticContext T)
    (result : context.interpretAtom .chemicalMajoranaMode) :
    context.framework.SelectedChemicalInterfaceMatchingFormulaAt :=
  context.framework.chemical_interface_result_retains_printed_decay_and_matching_formulas
    result

theorem pairing_sign_atom_retains_doublet_and_weak_splitting
    (context : SemanticContext T)
    (result : context.interpretAtom .twoPairingSignModes) :
    context.framework.SelectedPairingSignDoubletFormulaAt :=
  context.framework.pairing_sign_result_retains_two_modes_and_their_weak_splitting
    result

theorem experimental_atom_retains_fractional_josephson_formula
    (context : SemanticContext T)
    (result : context.interpretAtom .qualifiedExperimentalAssessment) :
    context.framework.SelectedFractionalJosephsonFormulaAt :=
  context.framework.experimental_result_retains_doubled_josephson_flux_period
    result

theorem complete_atom_retains_all_original_source_formula_families
    (context : SemanticContext T)
    (result : context.interpretAtom .completeScopedResult) :
    context.framework.SelectedBdGHamiltonianFormulaAt ∧
      context.framework.SelectedCleanConductanceFormulaAt ∧
        context.framework.SelectedLinearInterfaceFormulaAt
            .zeemanField context.framework.zeemanInterfaceHamiltonian
              context.framework.zeemanInterface context.framework.zeemanMode ∧
          context.framework.SelectedLinearInterfaceFormulaAt
              .pairingGap context.framework.pairingInterfaceHamiltonian
                context.framework.pairingInterface context.framework.pairingMode ∧
            context.framework.SelectedChemicalInterfaceMatchingFormulaAt ∧
              context.framework.SelectedPairingSignDoubletFormulaAt ∧
                context.framework.SelectedFractionalJosephsonFormulaAt :=
  context.framework.complete_scoped_result_retains_all_original_source_formula_families
    result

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
    (id : StepId) (conclusion : ClaimId) (atom : Atom)
    (stepLookup : argument.stepRule? id = some ([], conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (holds : context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  certifyPremiseFreeStep context id conclusion stepLookup
    (atomClaim context conclusion atom formulaLookup holds)

private theorem atomOfPremise
    (context : SemanticContext T)
    {premiseIds : List ClaimId}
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
    (id : StepId) (premiseIds : List ClaimId)
    (conclusion : ClaimId) (atom : Atom)
    (stepLookup :
      argument.stepRule? id = some (premiseIds, conclusion))
    (formulaLookup :
      argument.claimFormula? conclusion = some (.atom atom))
    (derive :
      argument.ClaimsHold context.interpretAtom premiseIds →
        context.interpretAtom atom) :
    argument.StepSound context.interpretAtom id :=
  PaperArgument.stepSound_of_rule_lookup
    argument context.interpretAtom id premiseIds conclusion
      (by decide) stepLookup (fun premises =>
        atomClaim context conclusion atom formulaLookup (derive premises))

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

theorem uniform_phase_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.UniformWireSetup)
    (calculation : context.framework.UniformSpectrumCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .uniformPhase := by
  have stepsSound :
      argument.StepsSound context.interpretAtom uniformPhaseRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateUniformSetup, .supplyUniformCalculation,
        .deriveUniformResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateUniformSetup
        .uniformSetup .uniformWireSetup
          (by decide) (by rfl) setup
    · exact certifyPremiseFreeAtomStep context .supplyUniformCalculation
        .uniformCalculation .uniformSpectrumCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveUniformResult
        [.uniformSetup, .uniformCalculation]
          .uniformResult .twoGappedPhases
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.uniform_spectrum_calculation_establishes_result_and_retains_original_formula_package
                  (atomOfPremise context premises .uniformSetup
                    .uniformWireSetup (by simp) (by rfl))
                  (atomOfPremise context premises .uniformCalculation
                    .uniformSpectrumCalculation (by simp) (by rfl))
  exact
    certifyIndependentRoute context .uniformPhase uniformPhaseRoute
      (by rfl) (by rfl) stepsSound (by rfl) (by rfl) (by rfl)

theorem helical_liquid_route_is_semantically_realized
    (context : SemanticContext T)
    (uniformCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .uniformPhase)
    (localSetup : context.framework.HelicalLiquidLocalSetup)
    (calculation : context.framework.HelicalLiquidCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .helicalLiquid := by
  have stepsSound :
      argument.StepsSound context.interpretAtom helicalLiquidRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateHelicalLocalSetup, .deriveHelicalSetup,
        .supplyHelicalCalculation, .deriveHelicalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateHelicalLocalSetup
        .helicalLocalSetup .helicalLiquidLocalSetup
          (by decide) (by rfl) localSetup
    · exact certifyPremiseAwareStep context .deriveHelicalSetup
        [.uniformResult, .helicalLocalSetup]
          .helicalSetup .helicalLiquidSetup
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.uniform_result_and_helical_local_setup_yield_helical_setup
                  (atomOfPremise context premises .uniformResult
                    .twoGappedPhases (by simp) (by rfl)).1
                  (atomOfPremise context premises .helicalLocalSetup
                    .helicalLiquidLocalSetup (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .supplyHelicalCalculation
        .helicalCalculation .helicalTransportCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveHelicalResult
        [.helicalSetup, .helicalCalculation]
          .helicalResult .qualifiedHelicalLiquid
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.zeeman_gap_with_selected_chemical_potential_yields_effective_helical_liquid
                  (atomOfPremise context premises .helicalSetup
                    .helicalLiquidSetup (by simp) (by rfl))
                  (atomOfPremise context premises .helicalCalculation
                    .helicalTransportCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds helicalLiquidRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.uniformPhase]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact uniformCertificate
  exact
    certifyRoute context .helicalLiquid helicalLiquidRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem zeeman_interface_route_is_semantically_realized
    (context : SemanticContext T)
    (uniformCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .uniformPhase)
    (localSetup :
      context.framework.InterfaceLocalSetup
        .zeemanField context.framework.zeemanProfile
          context.framework.zeemanInterface)
    (calculation :
      context.framework.ExactInterfaceCalculation
        .zeemanField context.framework.zeemanProfile
          context.framework.zeemanInterface
            context.framework.zeemanInterfaceHamiltonian
              context.framework.zeemanMode) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .zeemanInterface := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        zeemanInterfaceRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateZeemanLocalSetup, .deriveZeemanSetup,
        .supplyZeemanCalculation, .deriveZeemanResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateZeemanLocalSetup
        .zeemanLocalSetup .zeemanInterfaceLocalSetup
          (by decide) (by rfl) localSetup
    · exact certifyPremiseAwareStep context .deriveZeemanSetup
        [.uniformResult, .zeemanLocalSetup]
          .zeemanSetup .zeemanInterfaceSetup
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.uniform_result_and_interface_local_setup_yield_interface_setup
                  .zeemanField context.framework.zeemanProfile
                    context.framework.zeemanInterface
                  (atomOfPremise context premises .uniformResult
                    .twoGappedPhases (by simp) (by rfl)).1
                  (atomOfPremise context premises .zeemanLocalSetup
                    .zeemanInterfaceLocalSetup (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .supplyZeemanCalculation
        .zeemanCalculation .zeemanInterfaceCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveZeemanResult
        [.zeemanSetup, .zeemanCalculation]
          .zeemanResult .zeemanMajoranaMode
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.spatially_varying_zeeman_field_yields_exact_majorana_mode
                  (atomOfPremise context premises .zeemanSetup
                    .zeemanInterfaceSetup (by simp) (by rfl))
                  (atomOfPremise context premises .zeemanCalculation
                    .zeemanInterfaceCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds zeemanInterfaceRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.uniformPhase]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact uniformCertificate
  exact
    certifyRoute context .zeemanInterface zeemanInterfaceRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem pairing_interface_route_is_semantically_realized
    (context : SemanticContext T)
    (uniformCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .uniformPhase)
    (localSetup :
      context.framework.InterfaceLocalSetup
        .pairingGap context.framework.pairingProfile
          context.framework.pairingInterface)
    (calculation :
      context.framework.ExactInterfaceCalculation
        .pairingGap context.framework.pairingProfile
          context.framework.pairingInterface
            context.framework.pairingInterfaceHamiltonian
              context.framework.pairingMode) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .pairingInterface := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        pairingInterfaceRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.statePairingLocalSetup, .derivePairingSetup,
        .supplyPairingCalculation, .derivePairingResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .statePairingLocalSetup
        .pairingLocalSetup .pairingInterfaceLocalSetup
          (by decide) (by rfl) localSetup
    · exact certifyPremiseAwareStep context .derivePairingSetup
        [.uniformResult, .pairingLocalSetup]
          .pairingSetup .pairingInterfaceSetup
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.uniform_result_and_interface_local_setup_yield_interface_setup
                  .pairingGap context.framework.pairingProfile
                    context.framework.pairingInterface
                  (atomOfPremise context premises .uniformResult
                    .twoGappedPhases (by simp) (by rfl)).1
                  (atomOfPremise context premises .pairingLocalSetup
                    .pairingInterfaceLocalSetup (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .supplyPairingCalculation
        .pairingCalculation .pairingInterfaceCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .derivePairingResult
        [.pairingSetup, .pairingCalculation]
          .pairingResult .pairingMajoranaMode
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.spatially_varying_pairing_gap_yields_exact_majorana_mode
                  (atomOfPremise context premises .pairingSetup
                    .pairingInterfaceSetup (by simp) (by rfl))
                  (atomOfPremise context premises .pairingCalculation
                    .pairingInterfaceCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds pairingInterfaceRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.uniformPhase]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact uniformCertificate
  exact
    certifyRoute context .pairingInterface pairingInterfaceRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem chemical_interface_route_is_semantically_realized
    (context : SemanticContext T)
    (uniformCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .uniformPhase)
    (localSetup :
      context.framework.InterfaceLocalSetup
        .chemicalPotential context.framework.chemicalPotentialProfile
          context.framework.chemicalPotentialInterface)
    (calculation :
      context.framework.ChemicalPotentialInterfaceCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .chemicalInterface := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        chemicalInterfaceRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateChemicalLocalSetup, .deriveChemicalSetup,
        .supplyChemicalCalculation, .deriveChemicalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateChemicalLocalSetup
        .chemicalLocalSetup .chemicalInterfaceLocalSetup
          (by decide) (by rfl) localSetup
    · exact certifyPremiseAwareStep context .deriveChemicalSetup
        [.uniformResult, .chemicalLocalSetup]
          .chemicalSetup .chemicalInterfaceSetup
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.uniform_result_and_interface_local_setup_yield_interface_setup
                  .chemicalPotential context.framework.chemicalPotentialProfile
                    context.framework.chemicalPotentialInterface
                  (atomOfPremise context premises .uniformResult
                    .twoGappedPhases (by simp) (by rfl)).1
                  (atomOfPremise context premises .chemicalLocalSetup
                    .chemicalInterfaceLocalSetup (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .supplyChemicalCalculation
        .chemicalCalculation .chemicalInterfaceCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveChemicalResult
        [.chemicalSetup, .chemicalCalculation]
          .chemicalResult .chemicalMajoranaMode
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.chemical_potential_interface_matching_yields_majorana_bound_state
                  (atomOfPremise context premises .chemicalSetup
                    .chemicalInterfaceSetup (by simp) (by rfl))
                  (atomOfPremise context premises .chemicalCalculation
                    .chemicalInterfaceCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds chemicalInterfaceRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.uniformPhase]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact uniformCertificate
  exact
    certifyRoute context .chemicalInterface chemicalInterfaceRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem pairing_sign_route_is_semantically_realized
    (context : SemanticContext T)
    (uniformCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .uniformPhase)
    (localSetup : context.framework.PairingSignLocalSetup)
    (calculation : context.framework.PairingSignCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .pairingSign := by
  have stepsSound :
      argument.StepsSound context.interpretAtom pairingSignRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSignLocalSetup, .deriveSignSetup,
        .supplySignCalculation, .deriveSignResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateSignLocalSetup
        .signLocalSetup .pairingSignLocalSetup
          (by decide) (by rfl) localSetup
    · exact certifyPremiseAwareStep context .deriveSignSetup
        [.uniformResult, .signLocalSetup]
          .signSetup .pairingSignSetup
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.uniform_result_and_pairing_sign_local_setup_yield_pairing_sign_setup
                  (atomOfPremise context premises .uniformResult
                    .twoGappedPhases (by simp) (by rfl)).1
                  (atomOfPremise context premises .signLocalSetup
                    .pairingSignLocalSetup (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context .supplySignCalculation
        .signCalculation .pairingSignCalculation
          (by decide) (by rfl) calculation
    · exact certifyPremiseAwareStep context .deriveSignResult
        [.signSetup, .signCalculation]
          .signResult .twoPairingSignModes
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.pairing_sign_change_yields_two_split_majorana_modes
                  (atomOfPremise context premises .signSetup
                    .pairingSignSetup (by simp) (by rfl))
                  (atomOfPremise context premises .signCalculation
                    .pairingSignCalculation (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds pairingSignRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.uniformPhase]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact uniformCertificate
  exact
    certifyRoute context .pairingSign pairingSignRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem experimental_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (uniformCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .uniformPhase)
    (chemicalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .chemicalInterface)
    (signCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .pairingSign)
    (localSetup : context.framework.ExperimentalLocalSetup)
    (calculation : context.framework.ExperimentalResponseCalculation)
    (vortexExpectation : context.framework.ExperimentalVortexExpectation)
    (openScope : context.framework.DeferredExperimentalScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .experimentalAssessment := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        experimentalAssessmentRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateExperimentalLocalSetup, .deriveExperimentalSetup,
        .supplyExperimentalCalculation, .stateVortexExpectation,
        .retainExperimentalOpenScope, .deriveExperimentalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .stateExperimentalLocalSetup .experimentalLocalSetup
          .experimentalLocalSetup
            (by decide) (by rfl) localSetup
    · exact certifyPremiseAwareStep context .deriveExperimentalSetup
        [.chemicalResult, .signResult, .experimentalLocalSetup]
          .experimentalSetup .experimentalSetup
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.chemical_sign_results_and_experimental_local_setup_yield_experimental_setup
                  (atomOfPremise context premises .chemicalResult
                    .chemicalMajoranaMode (by simp) (by rfl))
                  (atomOfPremise context premises .signResult
                    .twoPairingSignModes (by simp) (by rfl))
                  (atomOfPremise context premises .experimentalLocalSetup
                    .experimentalLocalSetup (by simp) (by rfl))
    · exact certifyPremiseFreeAtomStep context
        .supplyExperimentalCalculation .experimentalCalculation
          .experimentalResponseCalculation
            (by decide) (by rfl) calculation
    · exact certifyPremiseFreeAtomStep context .stateVortexExpectation
        .vortexExpectation .vortexExpectation
          (by decide) (by rfl) vortexExpectation
    · exact certifyPremiseFreeAtomStep context
        .retainExperimentalOpenScope .experimentalOpenScope
          .deferredExperimentalScope
            (by decide) (by rfl) openScope
    · exact certifyPremiseAwareStep context .deriveExperimentalResult
        [.experimentalSetup, .experimentalCalculation,
          .vortexExpectation, .experimentalOpenScope]
          .experimentalResult .qualifiedExperimentalAssessment
            (by decide) (by rfl) fun premises =>
              context.framework
                |>.experimental_inputs_yield_qualified_assessment
                  (atomOfPremise context premises .experimentalSetup
                    .experimentalSetup (by simp) (by rfl))
                  (atomOfPremise context premises .experimentalCalculation
                    .experimentalResponseCalculation (by simp) (by rfl))
                  (atomOfPremise context premises .vortexExpectation
                    .vortexExpectation (by simp) (by rfl))
                  (atomOfPremise context premises .experimentalOpenScope
                    .deferredExperimentalScope (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          experimentalAssessmentRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.chemicalInterface, .pairingSign, .uniformPhase]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact chemicalCertificate
    · exact signCertificate
    · exact uniformCertificate
  exact
    certifyRoute context .experimentalAssessment
      experimentalAssessmentRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem complete_scoped_result_route_is_semantically_realized
    (context : SemanticContext T)
    (uniformCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .uniformPhase)
    (helicalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .helicalLiquid)
    (zeemanCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .zeemanInterface)
    (pairingCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .pairingInterface)
    (chemicalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .chemicalInterface)
    (signCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .pairingSign)
    (experimentalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .experimentalAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    exact certifyPremiseAwareStep context .assembleCompleteResult
      [.uniformResult, .helicalResult, .zeemanResult, .pairingResult,
        .chemicalResult, .signResult, .experimentalResult]
      .completeResult .completeScopedResult
        (by decide) (by rfl) fun premises =>
          context.framework
            |>.checked_route_outputs_establish_complete_scoped_result
              (atomOfPremise context premises .uniformResult
                .twoGappedPhases (by simp) (by rfl)).1
              (atomOfPremise context premises .helicalResult
                .qualifiedHelicalLiquid (by simp) (by rfl))
              (atomOfPremise context premises .zeemanResult
                .zeemanMajoranaMode (by simp) (by rfl))
              (atomOfPremise context premises .pairingResult
                .pairingMajoranaMode (by simp) (by rfl))
              (atomOfPremise context premises .chemicalResult
                .chemicalMajoranaMode (by simp) (by rfl))
              (atomOfPremise context premises .signResult
                .twoPairingSignModes (by simp) (by rfl))
              (atomOfPremise context premises .experimentalResult
                .qualifiedExperimentalAssessment (by simp) (by rfl))
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.uniformPhase, .helicalLiquid, .zeemanInterface,
          .pairingInterface, .chemicalInterface, .pairingSign,
          .experimentalAssessment]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact uniformCertificate
    · exact helicalCertificate
    · exact zeemanCertificate
    · exact pairingCertificate
    · exact chemicalCertificate
    · exact signCertificate
    · exact experimentalCertificate
  exact
    certifyRoute context .completeScopedResult completeRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (uniformSetup : context.framework.UniformWireSetup)
    (uniformCalculation : context.framework.UniformSpectrumCalculation)
    (helicalLocalSetup : context.framework.HelicalLiquidLocalSetup)
    (helicalCalculation : context.framework.HelicalLiquidCalculation)
    (zeemanLocalSetup :
      context.framework.InterfaceLocalSetup
        .zeemanField context.framework.zeemanProfile
          context.framework.zeemanInterface)
    (zeemanCalculation :
      context.framework.ExactInterfaceCalculation
        .zeemanField context.framework.zeemanProfile
          context.framework.zeemanInterface
            context.framework.zeemanInterfaceHamiltonian
              context.framework.zeemanMode)
    (pairingLocalSetup :
      context.framework.InterfaceLocalSetup
        .pairingGap context.framework.pairingProfile
          context.framework.pairingInterface)
    (pairingCalculation :
      context.framework.ExactInterfaceCalculation
        .pairingGap context.framework.pairingProfile
          context.framework.pairingInterface
            context.framework.pairingInterfaceHamiltonian
              context.framework.pairingMode)
    (chemicalLocalSetup :
      context.framework.InterfaceLocalSetup
        .chemicalPotential context.framework.chemicalPotentialProfile
          context.framework.chemicalPotentialInterface)
    (chemicalCalculation :
      context.framework.ChemicalPotentialInterfaceCalculation)
    (signLocalSetup : context.framework.PairingSignLocalSetup)
    (signCalculation : context.framework.PairingSignCalculation)
    (experimentalLocalSetup : context.framework.ExperimentalLocalSetup)
    (experimentalCalculation :
      context.framework.ExperimentalResponseCalculation)
    (vortexExpectation : context.framework.ExperimentalVortexExpectation)
    (openScope : context.framework.DeferredExperimentalScope) :
    ∀ routeId,
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom routeId := by
  have uniformCertificate :=
    uniform_phase_route_is_semantically_realized
      context uniformSetup uniformCalculation
  have helicalCertificate :=
    helical_liquid_route_is_semantically_realized
      context uniformCertificate helicalLocalSetup helicalCalculation
  have zeemanCertificate :=
    zeeman_interface_route_is_semantically_realized
      context uniformCertificate zeemanLocalSetup zeemanCalculation
  have pairingCertificate :=
    pairing_interface_route_is_semantically_realized
      context uniformCertificate pairingLocalSetup pairingCalculation
  have chemicalCertificate :=
    chemical_interface_route_is_semantically_realized
      context uniformCertificate chemicalLocalSetup chemicalCalculation
  have signCertificate :=
    pairing_sign_route_is_semantically_realized
      context uniformCertificate signLocalSetup signCalculation
  have experimentalCertificate :=
    experimental_assessment_route_is_semantically_realized
      context uniformCertificate chemicalCertificate signCertificate
        experimentalLocalSetup experimentalCalculation vortexExpectation
          openScope
  intro routeId
  cases routeId with
  | uniformPhase => exact uniformCertificate
  | helicalLiquid => exact helicalCertificate
  | zeemanInterface => exact zeemanCertificate
  | pairingInterface => exact pairingCertificate
  | chemicalInterface => exact chemicalCertificate
  | pairingSign => exact signCertificate
  | experimentalAssessment => exact experimentalCertificate
  | completeScopedResult =>
      exact complete_scoped_result_route_is_semantically_realized
        context uniformCertificate helicalCertificate zeemanCertificate
          pairingCertificate chemicalCertificate signCertificate
            experimentalCertificate

end SemanticContext

end PhysicsLogic.Papers.OregRefaelVonOppen2010
