import PhysicsLogic.Papers.BondColeEfstathiouKaiser1991
import PhysicsLogic.Papers.BondColeEfstathiouKaiser1991.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Bond, Cole, Efstathiou, and Kaiser 1991

Every source-map atom is interpreted by the paper-local excursion-set
semantics. Local filter, catalog, barrier, calculation, and scope contracts
are explicit hypotheses; premise-bearing steps reconstruct their conclusions
from checked premise maps.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.BondColeEfstathiouKaiser1991

open PhysicsLogic.Logic

structure SemanticContext (T : ExcursionSetTypes) where
  framework : ExcursionSetFramework T

namespace SemanticContext

variable {T : ExcursionSetTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .gaussianHierarchySetup =>
      context.framework.GaussianHierarchySetup
  | .thresholdMassInterpretationSetup =>
      context.framework.ThresholdMassInterpretationSetup
  | .establishedExcursionSetSetup =>
      context.framework.EstablishedExcursionSetSetup
  | .sharpKFirstCrossingLocalSetup =>
      context.framework.SharpKFirstCrossingLocalSetup
  | .sharpKFirstCrossingSetup =>
      context.framework.SharpKFirstCrossingSetup
  | .sharpKFirstCrossingCalculation =>
      context.framework.SharpKFirstCrossingCalculation
  | .sharpKMassSpectrum =>
      context.framework.SharpKMassSpectrumResult
  | .sharedThresholdedAbundance =>
      context.framework.toSharedThresholdedAbundanceContext
        |>.EstablishedThresholdedCollapseAbundanceAt
          context.framework.sharedThresholdedAbundanceModel
  | .generalFilterLocalSetup =>
      context.framework.GeneralFilterLocalSetup
  | .generalFilterSetup =>
      context.framework.GeneralFilterSetup
  | .generalFilterCalculation =>
      context.framework.GeneralFilterCalculation
  | .generalFilterAssessment =>
      context.framework.EstablishedGeneralFilterAssessment
  | .nBodyComparisonLocalSetup =>
      context.framework.NBodyComparisonLocalSetup
  | .nBodyComparisonSetup =>
      context.framework.NBodyComparisonSetup
  | .nBodyComparisonCalculation =>
      context.framework.NBodyComparisonCalculation
  | .qualifiedNBodyAssessment =>
      context.framework.QualifiedNBodyAssessment
  | .twoBarrierLocalSetup =>
      context.framework.TwoBarrierLocalSetup
  | .twoBarrierSetup =>
      context.framework.TwoBarrierSetup
  | .twoBarrierCalculation =>
      context.framework.TwoBarrierCalculation
  | .mergerAndBiasResult =>
      context.framework.EstablishedMergerAndBiasResult
  | .qualifiedScopeLocal =>
      context.framework.QualifiedScopeLocal
  | .qualifiedScope =>
      context.framework.EstablishedQualifiedScope
  | .completePaperResult =>
      context.framework.CompletePaperResult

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

/--
The sharp-k spectrum atom retains positive abundance and the separate
literal equation-(3.9) expressions beside the established first-crossing result.
-/
theorem sharp_k_mass_spectrum_atom_retains_equation_three_nine
    (context : SemanticContext T)
    (result : context.interpretAtom .sharpKMassSpectrum) :
    context.framework.EquationThreeNineMassSpectrumFormulaAt := by
  change context.framework.SharpKMassSpectrumResult at result
  exact
    context.framework
      |>.sharp_k_mass_spectrum_result_retains_equation_three_nine result

/-- Actual density and calibration realization rules out identifying the printed boundary term with positive abundance. -/
theorem a_realized_sharp_k_atom_separates_signed_cumulative_mass_and_positive_abundance
    (context : SemanticContext T)
    (result : context.interpretAtom .sharpKMassSpectrum)
    (realizes : SharpKMassSpectrum.RealizesMassSpectrumDensityAt
      context.framework.equationThreeNineMassSpectrumReadout) :
    let readout := context.framework.equationThreeNineMassSpectrumReadout
    readout.literallyPrintedBoundaryMassDerivativeValueAt readout.selectedMassValue ≠
      readout.differentialMassDensityPerLogMassValueAt readout.selectedMassValue / readout.totalMassDensityValue := by
  exact SharpKMassSpectrum.every_realized_hierarchical_mass_readout_separates_cumulative_sign_and_abundance
    context.framework.equationThreeNineMassSpectrumReadout
      (context.sharp_k_mass_spectrum_atom_retains_equation_three_nine result).2 realizes

/-- The sharp-k atom retains source formula readouts; actual-law realization is a separate obligation. -/
theorem sharp_k_mass_spectrum_atom_retains_reflection_diffusion_and_langevin
    (context : SemanticContext T)
    (result : context.interpretAtom .sharpKMassSpectrum) :
    context.framework.SharpKFirstPassageSourceFormulaAt := by
  change context.framework.SharpKMassSpectrumResult at result
  exact
    context.framework
      |>.sharp_k_mass_spectrum_result_retains_reflection_diffusion_and_first_passage
        result

/-- The absorbing density vanishes where the unrestricted Gaussian is positive. -/
theorem sharp_k_mass_spectrum_atom_separates_one_point_and_surviving_densities
    (context : SemanticContext T)
    (result : context.interpretAtom .sharpKMassSpectrum) :
    0 <
        context.framework.sharpKFirstPassageReadout.unrestrictedDensityValueAt
            context.framework.sharpKFirstPassageReadout.collapseBarrierValue /\
      context.framework.sharpKFirstPassageReadout.survivingDensityValueAt
          context.framework.sharpKFirstPassageReadout.collapseBarrierValue =
        0 := by
  change context.framework.SharpKMassSpectrumResult at result
  exact
    context.framework
      |>.sharp_k_mass_spectrum_distinguishes_one_point_and_survival_densities
        result

/-- The factor of two is obtained from earlier reflected crossings. -/
theorem sharp_k_mass_spectrum_atom_derives_reflected_factor_two
    (context : SemanticContext T)
    (result : context.interpretAtom .sharpKMassSpectrum) :
    context.framework.sharpKFirstPassageReadout.absorbedFirstCrossingFractionValue =
      2 * context.framework.sharpKFirstPassageReadout.rawGaussianTailFractionValue := by
  change context.framework.SharpKMassSpectrumResult at result
  exact
    context.framework
      |>.sharp_k_mass_spectrum_derives_factor_two_from_reflected_prior_crossings
        result

/-- Both general filters retain value-level survival histories and crossing bounds. -/
theorem general_filter_atom_retains_selected_crossing_formula_readouts
    (context : SemanticContext T)
    (result : context.interpretAtom .generalFilterAssessment) :
    context.framework.GeneralFilterCrossingSourceFormulaAt := by
  change context.framework.EstablishedGeneralFilterAssessment at result
  exact
    context.framework
      |>.general_filter_assessment_retains_selected_crossing_formula_readouts
        result

/-- Complete coverage keeps both stochastic mechanisms and the source formula. -/
theorem complete_result_atom_retains_sharp_and_correlated_filter_semantics
    (context : SemanticContext T)
    (result : context.interpretAtom .completePaperResult) :
    context.framework.SharpKFirstPassageSourceFormulaAt /\
      context.framework.EquationThreeNineMassSpectrumFormulaAt /\
        context.framework.GeneralFilterCrossingSourceFormulaAt := by
  change context.framework.CompletePaperResult at result
  exact
    ⟨result.2.1.2.2, result.2.1.2.1,
      context.framework
        |>.general_filter_assessment_retains_selected_crossing_formula_readouts
          result.2.2.1⟩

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

theorem excursion_set_setup_route_is_semantically_realized
    (context : SemanticContext T)
    (hierarchy : context.framework.GaussianHierarchySetup)
    (mapping : context.framework.ThresholdMassInterpretationSetup) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .excursionSetSetup := by
  have stepsSound :
      argument.StepsSound context.interpretAtom setupRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateHierarchySetup, .stateThresholdMapping, .deriveExcursionSetup]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateHierarchySetup
        .hierarchySetup (by decide)
        (atomClaim context .hierarchySetup .gaussianHierarchySetup
          (by rfl) hierarchy)
    · exact certifyPremiseFreeStep context .stateThresholdMapping
        .thresholdMapping (by decide)
        (atomClaim context .thresholdMapping
          .thresholdMassInterpretationSetup (by rfl) mapping)
    · apply certifyPremiseAwareStep context .deriveExcursionSetup
        [.hierarchySetup, .thresholdMapping] .excursionSetup (by decide)
      intro premises
      have hierarchyFromPremises := atomOfPremise context
        [.hierarchySetup, .thresholdMapping] premises .hierarchySetup
          .gaussianHierarchySetup (by simp) (by rfl)
      have mappingFromPremises := atomOfPremise context
        [.hierarchySetup, .thresholdMapping] premises .thresholdMapping
          .thresholdMassInterpretationSetup (by simp) (by rfl)
      exact atomClaim context .excursionSetup .establishedExcursionSetSetup
        (by rfl)
        (context.framework
          |>.gaussian_hierarchy_and_threshold_mapping_establish_excursion_setup
            hierarchyFromPremises mappingFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds setupRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .excursionSetSetup setupRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem sharp_k_first_crossing_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .excursionSetSetup)
    (localSetup : context.framework.SharpKFirstCrossingLocalSetup)
    (calculation : context.framework.SharpKFirstCrossingCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .sharpKFirstCrossing := by
  have stepsSound :
      argument.StepsSound context.interpretAtom sharpRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSharpLocalSetup, .assembleSharpSetup,
        .supplySharpCalculation, .deriveSharpResult,
        .realizeSharedAbundance]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSharpLocalSetup
        .sharpLocalSetup (by decide)
        (atomClaim context .sharpLocalSetup .sharpKFirstCrossingLocalSetup
          (by rfl) localSetup)
    · apply certifyPremiseAwareStep context .assembleSharpSetup
        [.excursionSetup, .sharpLocalSetup] .sharpSetup (by decide)
      intro premises
      have excursion := atomOfPremise context
        [.excursionSetup, .sharpLocalSetup] premises .excursionSetup
          .establishedExcursionSetSetup (by simp) (by rfl)
      have selectedLocalSetup := atomOfPremise context
        [.excursionSetup, .sharpLocalSetup] premises .sharpLocalSetup
          .sharpKFirstCrossingLocalSetup (by simp) (by rfl)
      exact atomClaim context .sharpSetup .sharpKFirstCrossingSetup
        (by rfl) ⟨excursion, selectedLocalSetup⟩
    · exact certifyPremiseFreeStep context .supplySharpCalculation
        .sharpCalculation (by decide)
        (atomClaim context .sharpCalculation .sharpKFirstCrossingCalculation
          (by rfl) calculation)
    · apply certifyPremiseAwareStep context .deriveSharpResult
        [.sharpSetup, .sharpCalculation] .sharpResult (by decide)
      intro premises
      have setup := atomOfPremise context
        [.sharpSetup, .sharpCalculation] premises .sharpSetup
          .sharpKFirstCrossingSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.sharpSetup, .sharpCalculation] premises .sharpCalculation
          .sharpKFirstCrossingCalculation (by simp) (by rfl)
      exact atomClaim context .sharpResult .sharpKMassSpectrum
        (by rfl)
        (context.framework
          |>.sharp_k_absorbing_barrier_establishes_normalized_mass_spectrum_with_equation_three_nine
            setup selectedCalculation)
    · apply certifyPremiseAwareStep context .realizeSharedAbundance
        [.sharpResult] .sharedAbundance (by decide)
      intro premises
      have sharp := atomOfPremise context [.sharpResult] premises
        .sharpResult .sharpKMassSpectrum (by simp) (by rfl)
      exact atomClaim context .sharedAbundance .sharedThresholdedAbundance
        (by rfl)
        (context.framework
          |>.bond_established_sharp_k_result_realizes_shared_thresholded_abundance
            sharp.1)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds sharpRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.excursionSetSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact setupCertificate
  exact certifyRoute context .sharpKFirstCrossing sharpRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem general_filter_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .excursionSetSetup)
    (localSetup : context.framework.GeneralFilterLocalSetup)
    (calculation : context.framework.GeneralFilterCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .generalFilters := by
  have stepsSound :
      argument.StepsSound context.interpretAtom generalRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateGeneralLocalSetup, .assembleGeneralSetup,
        .supplyGeneralCalculation, .deriveGeneralResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateGeneralLocalSetup
        .generalLocalSetup (by decide)
        (atomClaim context .generalLocalSetup .generalFilterLocalSetup
          (by rfl) localSetup)
    · apply certifyPremiseAwareStep context .assembleGeneralSetup
        [.excursionSetup, .generalLocalSetup] .generalSetup (by decide)
      intro premises
      have excursion := atomOfPremise context
        [.excursionSetup, .generalLocalSetup] premises .excursionSetup
          .establishedExcursionSetSetup (by simp) (by rfl)
      have selectedLocalSetup := atomOfPremise context
        [.excursionSetup, .generalLocalSetup] premises .generalLocalSetup
          .generalFilterLocalSetup (by simp) (by rfl)
      exact atomClaim context .generalSetup .generalFilterSetup
        (by rfl) ⟨excursion, selectedLocalSetup⟩
    · exact certifyPremiseFreeStep context .supplyGeneralCalculation
        .generalCalculation (by decide)
        (atomClaim context .generalCalculation .generalFilterCalculation
          (by rfl) calculation)
    · apply certifyPremiseAwareStep context .deriveGeneralResult
        [.generalSetup, .generalCalculation] .generalResult (by decide)
      intro premises
      have setup := atomOfPremise context
        [.generalSetup, .generalCalculation] premises .generalSetup
          .generalFilterSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.generalSetup, .generalCalculation] premises .generalCalculation
          .generalFilterCalculation (by simp) (by rfl)
      exact atomClaim context .generalResult .generalFilterAssessment
        (by rfl)
        (context.framework
          |>.correlated_filter_histories_require_numerical_first_crossings
            setup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds generalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.excursionSetSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact setupCertificate
  exact certifyRoute context .generalFilters generalRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem n_body_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .excursionSetSetup)
    (sharpCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .sharpKFirstCrossing)
    (generalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalFilters)
    (localSetup : context.framework.NBodyComparisonLocalSetup)
    (calculation : context.framework.NBodyComparisonCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .nBodyAssessment := by
  have stepsSound :
      argument.StepsSound context.interpretAtom simulationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSimulationLocalSetup, .assembleSimulationSetup,
        .supplySimulationCalculation, .deriveSimulationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSimulationLocalSetup
        .simulationLocalSetup (by decide)
        (atomClaim context .simulationLocalSetup .nBodyComparisonLocalSetup
          (by rfl) localSetup)
    · apply certifyPremiseAwareStep context .assembleSimulationSetup
        [.sharpResult, .generalResult, .simulationLocalSetup]
          .simulationSetup (by decide)
      intro premises
      have sharp := atomOfPremise context
        [.sharpResult, .generalResult, .simulationLocalSetup]
        premises .sharpResult .sharpKMassSpectrum (by simp) (by rfl)
      have general := atomOfPremise context
        [.sharpResult, .generalResult, .simulationLocalSetup]
        premises .generalResult .generalFilterAssessment
          (by simp) (by rfl)
      have selectedLocalSetup := atomOfPremise context
        [.sharpResult, .generalResult, .simulationLocalSetup]
        premises .simulationLocalSetup .nBodyComparisonLocalSetup
          (by simp) (by rfl)
      exact atomClaim context .simulationSetup .nBodyComparisonSetup
        (by rfl) ⟨sharp.1, general, selectedLocalSetup⟩
    · exact certifyPremiseFreeStep context .supplySimulationCalculation
        .simulationCalculation (by decide)
        (atomClaim context .simulationCalculation
          .nBodyComparisonCalculation (by rfl) calculation)
    · apply certifyPremiseAwareStep context .deriveSimulationResult
        [.simulationSetup, .simulationCalculation] .simulationResult
          (by decide)
      intro premises
      have setup := atomOfPremise context
        [.simulationSetup, .simulationCalculation] premises .simulationSetup
          .nBodyComparisonSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.simulationSetup, .simulationCalculation] premises
          .simulationCalculation .nBodyComparisonCalculation
            (by simp) (by rfl)
      exact atomClaim context .simulationResult .qualifiedNBodyAssessment
        (by rfl)
        (context.framework
          |>.mean_mass_function_agreement_retains_particle_level_failure
            setup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds simulationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.sharpKFirstCrossing, .generalFilters, .excursionSetSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact sharpCertificate
    · exact generalCertificate
    · exact setupCertificate
  exact certifyRoute context .nBodyAssessment simulationRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem merger_and_bias_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .excursionSetSetup)
    (sharpCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .sharpKFirstCrossing)
    (localSetup : context.framework.TwoBarrierLocalSetup)
    (calculation : context.framework.TwoBarrierCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .mergerAndBias := by
  have stepsSound :
      argument.StepsSound context.interpretAtom mergerRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMergerLocalSetup, .assembleMergerSetup,
        .supplyMergerCalculation, .deriveMergerResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateMergerLocalSetup
        .mergerLocalSetup (by decide)
        (atomClaim context .mergerLocalSetup .twoBarrierLocalSetup
          (by rfl) localSetup)
    · apply certifyPremiseAwareStep context .assembleMergerSetup
        [.sharpResult, .mergerLocalSetup] .mergerSetup (by decide)
      intro premises
      have sharp := atomOfPremise context
        [.sharpResult, .mergerLocalSetup] premises .sharpResult
          .sharpKMassSpectrum (by simp) (by rfl)
      have selectedLocalSetup := atomOfPremise context
        [.sharpResult, .mergerLocalSetup] premises .mergerLocalSetup
          .twoBarrierLocalSetup (by simp) (by rfl)
      exact atomClaim context .mergerSetup .twoBarrierSetup
        (by rfl) ⟨sharp.1, selectedLocalSetup⟩
    · exact certifyPremiseFreeStep context .supplyMergerCalculation
        .mergerCalculation (by decide)
        (atomClaim context .mergerCalculation .twoBarrierCalculation
          (by rfl) calculation)
    · apply certifyPremiseAwareStep context .deriveMergerResult
        [.mergerSetup, .mergerCalculation] .mergerResult (by decide)
      intro premises
      have setup := atomOfPremise context
        [.mergerSetup, .mergerCalculation] premises .mergerSetup
          .twoBarrierSetup (by simp) (by rfl)
      have selectedCalculation := atomOfPremise context
        [.mergerSetup, .mergerCalculation] premises .mergerCalculation
          .twoBarrierCalculation (by simp) (by rfl)
      exact atomClaim context .mergerResult .mergerAndBiasResult
        (by rfl)
        (context.framework
          |>.two_barrier_absorption_establishes_merger_bias_result
            setup selectedCalculation)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds mergerRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.sharpKFirstCrossing, .excursionSetSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact sharpCertificate
    · exact setupCertificate
  exact certifyRoute context .mergerAndBias mergerRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem qualified_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .excursionSetSetup)
    (sharpCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .sharpKFirstCrossing)
    (generalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalFilters)
    (simulationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .nBodyAssessment)
    (localScope : context.framework.QualifiedScopeLocal) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedScope := by
  have stepsSound :
      argument.StepsSound context.interpretAtom scopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateQualifiedScopeLocal, .deriveQualifiedScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .stateQualifiedScopeLocal
        .scopeLocal (by decide)
        (atomClaim context .scopeLocal .qualifiedScopeLocal
          (by rfl) localScope)
    · apply certifyPremiseAwareStep context .deriveQualifiedScope
        [.sharpResult, .generalResult, .simulationResult, .scopeLocal]
          .scope (by decide)
      intro premises
      have sharp := atomOfPremise context
        [.sharpResult, .generalResult, .simulationResult, .scopeLocal]
        premises .sharpResult .sharpKMassSpectrum (by simp) (by rfl)
      have general := atomOfPremise context
        [.sharpResult, .generalResult, .simulationResult, .scopeLocal]
        premises .generalResult .generalFilterAssessment
          (by simp) (by rfl)
      have simulation := atomOfPremise context
        [.sharpResult, .generalResult, .simulationResult, .scopeLocal]
        premises .simulationResult .qualifiedNBodyAssessment
          (by simp) (by rfl)
      have selectedLocalScope := atomOfPremise context
        [.sharpResult, .generalResult, .simulationResult, .scopeLocal]
        premises .scopeLocal .qualifiedScopeLocal (by simp) (by rfl)
      exact atomClaim context .scope .qualifiedScope (by rfl)
        (context.framework
          |>.dependent_results_and_scope_establish_qualified_scope
            sharp.1 general simulation selectedLocalScope)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds scopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.sharpKFirstCrossing, .generalFilters, .nBodyAssessment,
        .excursionSetSetup]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact sharpCertificate
    · exact generalCertificate
    · exact simulationCertificate
    · exact setupCertificate
  exact certifyRoute context .qualifiedScope scopeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem complete_result_route_is_semantically_realized
    (context : SemanticContext T)
    (setupCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .excursionSetSetup)
    (sharpCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .sharpKFirstCrossing)
    (generalCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .generalFilters)
    (simulationCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .nBodyAssessment)
    (mergerCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .mergerAndBias)
    (scopeCertificate :
      routedArgument.RouteSemanticallyCertified
        context.interpretAtom .qualifiedScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeResult := by
  have stepsSound :
      argument.StepsSound context.interpretAtom completeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.assembleCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .assembleCompleteResult
      [.excursionSetup, .sharpResult, .generalResult,
        .simulationResult, .mergerResult, .scope]
      .completeResult (by decide)
    intro premises
    have setup := atomOfPremise context
      [.excursionSetup, .sharpResult, .generalResult,
        .simulationResult, .mergerResult, .scope]
      premises .excursionSetup .establishedExcursionSetSetup
        (by simp) (by rfl)
    have sharp := atomOfPremise context
      [.excursionSetup, .sharpResult, .generalResult,
        .simulationResult, .mergerResult, .scope]
      premises .sharpResult .sharpKMassSpectrum (by simp) (by rfl)
    have general := atomOfPremise context
      [.excursionSetup, .sharpResult, .generalResult,
        .simulationResult, .mergerResult, .scope]
      premises .generalResult .generalFilterAssessment
        (by simp) (by rfl)
    have simulation := atomOfPremise context
      [.excursionSetup, .sharpResult, .generalResult,
        .simulationResult, .mergerResult, .scope]
      premises .simulationResult .qualifiedNBodyAssessment
        (by simp) (by rfl)
    have merger := atomOfPremise context
      [.excursionSetup, .sharpResult, .generalResult,
        .simulationResult, .mergerResult, .scope]
      premises .mergerResult .mergerAndBiasResult (by simp) (by rfl)
    have scope := atomOfPremise context
      [.excursionSetup, .sharpResult, .generalResult,
        .simulationResult, .mergerResult, .scope]
      premises .scope .qualifiedScope (by simp) (by rfl)
    exact atomClaim context .completeResult .completePaperResult
      (by rfl)
      (context.framework
        |>.independent_routes_establish_complete_qualified_result
          setup sharp general simulation merger scope)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.excursionSetSetup, .sharpKFirstCrossing, .generalFilters,
        .nBodyAssessment, .mergerAndBias, .qualifiedScope]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact setupCertificate
    · exact sharpCertificate
    · exact generalCertificate
    · exact simulationCertificate
    · exact mergerCertificate
    · exact scopeCertificate
  exact certifyRoute context .completeResult completeRoute
    (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (hierarchy : context.framework.GaussianHierarchySetup)
    (mapping : context.framework.ThresholdMassInterpretationSetup)
    (sharpLocalSetup : context.framework.SharpKFirstCrossingLocalSetup)
    (sharpCalculation : context.framework.SharpKFirstCrossingCalculation)
    (generalLocalSetup : context.framework.GeneralFilterLocalSetup)
    (generalCalculation : context.framework.GeneralFilterCalculation)
    (simulationLocalSetup : context.framework.NBodyComparisonLocalSetup)
    (simulationCalculation : context.framework.NBodyComparisonCalculation)
    (mergerLocalSetup : context.framework.TwoBarrierLocalSetup)
    (mergerCalculation : context.framework.TwoBarrierCalculation)
    (scopeLocal : context.framework.QualifiedScopeLocal) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have setupCertificate :=
    excursion_set_setup_route_is_semantically_realized
      context hierarchy mapping
  have sharpCertificate :=
    sharp_k_first_crossing_route_is_semantically_realized
      context setupCertificate sharpLocalSetup sharpCalculation
  have generalCertificate :=
    general_filter_route_is_semantically_realized
      context setupCertificate generalLocalSetup generalCalculation
  have simulationCertificate :=
    n_body_assessment_route_is_semantically_realized
      context setupCertificate sharpCertificate generalCertificate
        simulationLocalSetup simulationCalculation
  have mergerCertificate :=
    merger_and_bias_route_is_semantically_realized
      context setupCertificate sharpCertificate mergerLocalSetup
        mergerCalculation
  have scopeCertificate :=
    qualified_scope_route_is_semantically_realized
      context setupCertificate sharpCertificate generalCertificate
        simulationCertificate scopeLocal
  have completeCertificate :=
    complete_result_route_is_semantically_realized
      context setupCertificate sharpCertificate generalCertificate
        simulationCertificate mergerCertificate scopeCertificate
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.excursionSetSetup, .sharpKFirstCrossing, .generalFilters,
      .nBodyAssessment, .mergerAndBias, .qualifiedScope, .completeResult]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact setupCertificate
  · exact sharpCertificate
  · exact generalCertificate
  · exact simulationCertificate
  · exact mergerCertificate
  · exact scopeCertificate
  · exact completeCertificate

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.BondColeEfstathiouKaiser1991
