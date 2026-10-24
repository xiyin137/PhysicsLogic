import PhysicsLogic.Papers.HaxelJensenSuess1949
import PhysicsLogic.Papers.HaxelJensenSuess1949.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Haxel-Jensen-Suess 1949

Every source-map atom is interpreted by the paper-local oscillator,
spin-orbit, shell-filling, empirical, and scope propositions. Every named
route has a checked semantic realization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.HaxelJensenSuess1949

open PhysicsLogic.Logic

structure SemanticContext (T : HJSTypes) where
  framework : ShellFramework T

namespace SemanticContext

variable {T : HJSTypes}

def interpretAtom (context : SemanticContext T) : Atom → Prop
  | .levelClassificationSetup =>
      context.framework.LevelClassificationSetup
  | .oscillatorTableCalculation =>
      context.framework.OscillatorTableCalculation
  | .oscillatorSpinOrbitCalculation =>
      context.framework.OscillatorAndSpinOrbitCalculation
  | .classifiedSplitLevels =>
      context.framework.EstablishedLevelClassification
  | .magicClosureCalculation =>
      context.framework.MagicClosureCalculation
  | .successiveGroupHighJEnergyPlacement =>
      context.framework.SelectedMarkedHighJSuccessorGroupEnergyPlacementsAt
  | .displayedMagicClosures =>
      context.framework.EstablishedMagicClosures ∧
        (context.framework.toStructuralMagicNumberExplanationContext
          |>.StructurallyExplains
            context.framework.spinOrbitScheme hjsDisplayedMagicClosures
              context.framework.nuclearShellRegime)
  | .empiricalScopeAssessment =>
      context.framework.EmpiricalAndScopeAssessment
  | .qualifiedMagicNumberExplanation =>
      context.framework.CompleteScopedResult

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

theorem oscillator_table_atom_retains_spin_doubled_counting_and_filling
    (context : SemanticContext T)
    (table : context.interpretAtom .oscillatorTableCalculation) :
    context.framework.PrintedSpatialOscillatorDegeneraciesAt ∧
      context.framework.PrintedOscillatorGroupOccupanciesAt ∧
        context.framework.PrintedCumulativeOscillatorOccupanciesAt ∧
          context.framework.PrintedCumulativeSuccessorAdditionsAt := by
  change context.framework.OscillatorTableCalculation at table
  exact
    ⟨context.framework
        |>.oscillator_table_retains_spin_doubled_spatial_degeneracies table,
      context.framework.oscillator_table_retains_actual_group_occupancies table,
      context.framework.oscillator_table_retains_actual_cumulative_occupancies
        table,
      context.framework
        |>.oscillator_table_retains_successive_cumulative_occupancy_addition
          table⟩

theorem oscillator_table_atom_retains_zero_based_excitation_indices
    (context : SemanticContext T)
    (table : context.interpretAtom .oscillatorTableCalculation) :
    context.framework.PrintedZeroBasedOscillatorExcitationsAt := by
  change context.framework.OscillatorTableCalculation at table
  exact context.framework.oscillator_table_retains_zero_based_excitation_indices
    table

theorem oscillator_table_atom_retains_physical_cartesian_occupation_spectrum
    (context : SemanticContext T)
    (table : context.interpretAtom .oscillatorTableCalculation) :
    context.framework.PhysicalCartesianOccupationSpectrumAt
      context.framework.isotropicOscillatorScheme
        context.framework.nuclearShellRegime := by
  change context.framework.OscillatorTableCalculation at table
  exact table.2.2.1.2.2

theorem oscillator_table_atom_retains_unique_physical_ground_state
    (context : SemanticContext T)
    (table : context.interpretAtom .oscillatorTableCalculation) :
    ∃ state,
      context.framework.oscillatorStateOccursInGroupAt
          state context.framework.firstGroup
            context.framework.isotropicOscillatorScheme
              context.framework.nuclearShellRegime ∧
        (context.framework.physicalCartesianOccupationsOfState state).first = 0 ∧
          (context.framework.physicalCartesianOccupationsOfState state).second = 0 ∧
            (context.framework.physicalCartesianOccupationsOfState state).third = 0 ∧
              (context.framework.oscillatorCoordinatesOfState state).first +
                  (context.framework.oscillatorCoordinatesOfState state).second +
                  (context.framework.oscillatorCoordinatesOfState state).third = 1 ∧
                (context.framework.physicalCartesianOccupationStatesAt
                  context.framework.firstGroup).card = 1 := by
  change context.framework.OscillatorTableCalculation at table
  obtain ⟨state, occurs⟩ := table.2.2.1.1 context.framework.firstGroup
  exact
    ⟨state, occurs,
      context.framework
        |>.oscillator_table_ground_state_has_zero_physical_cartesian_occupations
          table occurs⟩

theorem classified_level_atom_retains_marked_two_j_plus_one_capacities
    (context : SemanticContext T)
    (classification : context.interpretAtom .classifiedSplitLevels) :
    context.framework.PrintedMarkedJTermCapacityFormulaeAt := by
  change context.framework.EstablishedLevelClassification at classification
  exact
    context.framework.classified_levels_retain_marked_two_j_plus_one_capacities
      classification

theorem classified_level_atom_retains_zero_based_excitation_indices_and_parity
    (context : SemanticContext T)
    (classification : context.interpretAtom .classifiedSplitLevels) :
    context.framework.PrintedZeroBasedOscillatorExcitationsAt ∧
      context.framework.OrbitalParityMatchesZeroBasedExcitationAt
        context.framework.anharmonicOrbitalScheme
          context.framework.nuclearShellRegime := by
  change context.framework.EstablishedLevelClassification at classification
  exact
    context.framework
      |>.classified_levels_retain_zero_based_excitation_indices_and_orbital_parity
        classification

theorem classified_level_atom_retains_physical_cartesian_occupation_spectrum
    (context : SemanticContext T)
    (classification : context.interpretAtom .classifiedSplitLevels) :
    context.framework.PhysicalCartesianOccupationSpectrumAt
      context.framework.isotropicOscillatorScheme
        context.framework.nuclearShellRegime := by
  change context.framework.EstablishedLevelClassification at classification
  exact
    context.framework.classified_levels_retain_physical_cartesian_occupation_spectrum
      classification

theorem magic_closure_atom_retains_complete_oscillator_counting_physics
    (context : SemanticContext T)
    (closures : context.interpretAtom .displayedMagicClosures) :
    context.framework.PrintedSpatialOscillatorDegeneraciesAt ∧
      context.framework.PrintedOscillatorGroupOccupanciesAt ∧
        context.framework.PrintedCumulativeOscillatorOccupanciesAt ∧
          context.framework.PrintedCumulativeSuccessorAdditionsAt ∧
            context.framework.PrintedMarkedJTermCapacityFormulaeAt := by
  change context.framework.EstablishedMagicClosures ∧ _ at closures
  exact
    context.framework.established_magic_closures_retain_complete_oscillator_counting_physics
      closures.1

theorem magic_closure_atom_retains_zero_based_excitation_indices_and_parity
    (context : SemanticContext T)
    (closures : context.interpretAtom .displayedMagicClosures) :
    context.framework.PrintedZeroBasedOscillatorExcitationsAt ∧
      context.framework.OrbitalParityMatchesZeroBasedExcitationAt
        context.framework.anharmonicOrbitalScheme
          context.framework.nuclearShellRegime := by
  change context.framework.EstablishedMagicClosures ∧ _ at closures
  exact context.framework.established_magic_closures_retain_zero_based_excitation_indexing
    closures.1

theorem magic_closure_atom_retains_physical_cartesian_occupation_spectrum
    (context : SemanticContext T)
    (closures : context.interpretAtom .displayedMagicClosures) :
    context.framework.PhysicalCartesianOccupationSpectrumAt
      context.framework.isotropicOscillatorScheme
        context.framework.nuclearShellRegime := by
  change context.framework.EstablishedMagicClosures ∧ _ at closures
  exact
    context.framework.established_magic_closures_retain_physical_cartesian_occupation_spectrum
      closures.1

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
    (premises :
      argument.ClaimsHold context.interpretAtom premiseIds)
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
    (id : StepId) (premises : List ClaimId) (conclusion : ClaimId)
    (lookup : argument.stepRule? id = some (premises, conclusion))
    (rule :
      argument.ClaimsHold context.interpretAtom premises ->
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

theorem level_classification_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.LevelClassificationSetup)
    (table : context.framework.OscillatorTableCalculation)
    (calculation :
      context.framework.OscillatorAndSpinOrbitCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .levelClassification := by
  have setupClaim :=
    atomClaim context .classificationSetup .levelClassificationSetup
      (by rfl) setup
  have tableClaim :=
    atomClaim context .oscillatorTable .oscillatorTableCalculation
      (by rfl) table
  have calculationClaim :=
    atomClaim context .classificationCalculation
      .oscillatorSpinOrbitCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        classificationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateClassificationSetup, .supplyOscillatorTableCalculation,
        .supplyClassificationCalculation, .deriveClassificationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateClassificationSetup
        .classificationSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context
        .supplyOscillatorTableCalculation .oscillatorTable
          (by decide) tableClaim
    · exact certifyPremiseFreeStep context
        .supplyClassificationCalculation .classificationCalculation
          (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveClassificationResult
        [.classificationSetup, .oscillatorTable, .classificationCalculation]
          .classificationResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.classificationSetup, .oscillatorTable, .classificationCalculation]
          premises .classificationSetup .levelClassificationSetup
            (by simp) (by rfl)
      have tableFromPremises := atomOfPremise context
        [.classificationSetup, .oscillatorTable, .classificationCalculation]
          premises .oscillatorTable .oscillatorTableCalculation
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.classificationSetup, .oscillatorTable, .classificationCalculation]
          premises .classificationCalculation .oscillatorSpinOrbitCalculation
            (by simp) (by rfl)
      exact atomClaim context .classificationResult .classifiedSplitLevels
        (by rfl)
        (context.framework
          |>.oscillator_anharmonicity_and_spin_orbit_split_classify_levels
            setupFromPremises tableFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds classificationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .levelClassification
      classificationRoute (by rfl) dependencies
        stepsSound (by rfl) (by rfl) (by rfl)

theorem magic_closures_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds closureRoute))
    (calculation : context.framework.MagicClosureCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .magicClosures := by
  have calculationClaim :=
    atomClaim context .closureCalculation .magicClosureCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom closureRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyClosureCalculation, .deriveHighJEnergyPlacement,
        .deriveClosureResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .supplyClosureCalculation
        .closureCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveHighJEnergyPlacement
        [.classificationResult, .closureCalculation]
          .highJEnergyPlacement (by decide)
      intro premises
      have classificationFromPremises := atomOfPremise context
        [.classificationResult, .closureCalculation]
          premises .classificationResult .classifiedSplitLevels
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.classificationResult, .closureCalculation]
          premises .closureCalculation .magicClosureCalculation
            (by simp) (by rfl)
      exact atomClaim context .highJEnergyPlacement
        .successiveGroupHighJEnergyPlacement (by rfl)
        (context.framework
          |>.marked_high_j_energy_inequalities_derive_successive_shell_regrouping
            classificationFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveClosureResult
        [.classificationResult, .highJEnergyPlacement, .closureCalculation]
          .closureResult (by decide)
      intro premises
      have classificationFromPremises := atomOfPremise context
        [.classificationResult, .highJEnergyPlacement, .closureCalculation]
          premises .classificationResult .classifiedSplitLevels
            (by simp) (by rfl)
      have energyPlacementFromPremises := atomOfPremise context
        [.classificationResult, .highJEnergyPlacement, .closureCalculation]
          premises .highJEnergyPlacement .successiveGroupHighJEnergyPlacement
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.classificationResult, .highJEnergyPlacement, .closureCalculation]
          premises .closureCalculation .magicClosureCalculation
            (by simp) (by rfl)
      have result :=
        context.framework
          |>.marked_high_j_splitting_and_filling_yield_magic_numbers
            classificationFromPremises energyPlacementFromPremises
              calculationFromPremises
      have explanation :=
        context.framework
          |>.established_level_classification_and_marked_high_j_filling_realize_structural_magic_number_explanation
            classificationFromPremises calculationFromPremises
      exact atomClaim context .closureResult .displayedMagicClosures
        (by rfl) ⟨result, explanation⟩
  exact
    certifyRoute context .magicClosures closureRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem qualified_assessment_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds assessmentRoute))
    (assessment : context.framework.EmpiricalAndScopeAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedAssessment := by
  have assessmentClaim :=
    atomClaim context .assessment .empiricalScopeAssessment
      (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom assessmentRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateAssessment, .deriveCompleteResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .stateAssessment
        .assessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .deriveCompleteResult
        [.closureResult, .assessment] .completeResult
          (by decide)
      intro premises
      have closureFromPremises := atomOfPremise context
        [.closureResult, .assessment] premises
          .closureResult .displayedMagicClosures (by simp) (by rfl)
      have assessmentFromPremises := atomOfPremise context
        [.closureResult, .assessment] premises
          .assessment .empiricalScopeAssessment (by simp) (by rfl)
      exact atomClaim context .completeResult
        .qualifiedMagicNumberExplanation (by rfl)
        (context.framework
          |>.magic_number_calculation_supports_a_qualified_shell_classification
            closureFromPremises.1 assessmentFromPremises)
  exact
    certifyRoute context .qualifiedAssessment assessmentRoute
      (by rfl) dependencies stepsSound (by rfl) (by rfl) (by rfl)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (setup : context.framework.LevelClassificationSetup)
    (table : context.framework.OscillatorTableCalculation)
    (classificationCalculation :
      context.framework.OscillatorAndSpinOrbitCalculation)
    (closureCalculation : context.framework.MagicClosureCalculation)
    (assessment : context.framework.EmpiricalAndScopeAssessment) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have classificationCertificate :=
    level_classification_route_is_semantically_realized
      context setup table classificationCalculation
  have closureDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds closureRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.levelClassification]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact classificationCertificate
  have closureCertificate :=
    magic_closures_route_is_semantically_realized
      context closureDependencies closureCalculation
  have assessmentDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds assessmentRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom [.magicClosures, .levelClassification]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact closureCertificate
    · exact classificationCertificate
  have assessmentCertificate :=
    qualified_assessment_route_is_semantically_realized
      context assessmentDependencies assessment
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.levelClassification, .magicClosures, .qualifiedAssessment]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl
  · exact classificationCertificate
  · exact closureCertificate
  · exact assessmentCertificate

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

end SemanticContext

end PhysicsLogic.Papers.HaxelJensenSuess1949
