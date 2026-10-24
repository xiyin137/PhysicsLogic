import PhysicsLogic.Papers.Ramsey1950
import PhysicsLogic.Papers.Ramsey1950.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Ramsey 1950

Every source-map atom receives proposition-valued paper-local semantics. Every
declared route has a checked semantic realization from explicit physical,
calculation, observational, interpretive, and scope hypotheses.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Ramsey1950

open PhysicsLogic.Logic

structure SemanticContext (T : RamseyTypes) where
  framework : SeparatedFieldFramework T

namespace SemanticContext

variable {T : RamseyTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .separatedFieldSetup => context.framework.SeparatedFieldSetup
  | .separatedEvolutionCalculation =>
      context.framework.SeparatedEvolutionCalculation
  | .establishedSeparatedFieldTransition =>
      context.framework.EstablishedSeparatedFieldTransition
  | .magneticMomentSpecializationSetup =>
      context.framework.MagneticMomentSpecializationSetup
  | .magneticMomentSpecializationCalculation =>
      context.framework.MagneticMomentSpecializationCalculation
  | .establishedMagneticMomentSpecialization =>
      context.framework.EstablishedMagneticMomentSpecialization
  | .velocityAveragingSetup => context.framework.VelocityAveragingSetup
  | .resonanceMechanismCalculation =>
      context.framework.ResonanceMechanismCalculation
  | .establishedResonanceMechanism =>
      context.framework.EstablishedResonanceMechanism
  | .velocityDistributionAverageCalculation =>
      context.framework.VelocityDistributionAverageCalculation
  | .establishedVelocityAveragedResonance =>
      context.framework.EstablishedVelocityAveragedResonance
  | .intermediateIntervalAssessment =>
      context.framework.IntermediateIntervalAssessment
  | .establishedApproximationAndInterpolationScope =>
      context.framework.EstablishedApproximationAndInterpolationScope
  | .torreyPeakOptimizationInput =>
      context.framework.TorreyPeakOptimizationInputAt
  | .pulseStrengthAndWidthCalculation =>
      context.framework.LineShapeNumericalCalculation
  | .equationsTwentyThroughTwentyTwoFormula =>
      context.framework.EquationsTwentyThroughTwentyTwoLineShapeFormulaAt
  | .establishedPulseStrengthAndWidths =>
      context.framework.EstablishedPulseStrengthAndWidths
  | .empiricalComparisonSetup => context.framework.EmpiricalComparisonSetup
  | .empiricalComparisonCalculation =>
      context.framework.EmpiricalComparisonCalculation
  | .establishedEmpiricalComparison =>
      context.framework.EstablishedEmpiricalComparison
  | .resonanceOffsetInterpretationAssessment =>
      context.framework.ResonanceOffsetInterpretationAssessment
  | .establishedResonanceOffsetInterpretation =>
      context.framework.EstablishedResonanceOffsetInterpretation
  | .discrepancyInterpretationAssessment =>
      context.framework.DiscrepancyInterpretationAssessment
  | .establishedDiscrepancyInterpretation =>
      context.framework.EstablishedDiscrepancyInterpretation
  | .fieldAveragingAndPrecisionAssessment =>
      context.framework.FieldAveragingAndPrecisionAssessment
  | .establishedFieldAveragingAndPrecision =>
      context.framework.EstablishedFieldAveragingAndPrecision
  | .spectroscopyApplicationAssessment =>
      context.framework.SpectroscopyApplicationAssessment
  | .establishedSpectroscopyApplications =>
      context.framework.EstablishedSpectroscopyApplications
  | .methodAdvantagesSetup => context.framework.MethodAdvantagesSetup
  | .establishedIntermediateSplittingAccess =>
      context.framework.EstablishedIntermediateSplittingAccess
  | .completeRamseyConclusion => context.framework.CompleteRamseyConclusion

def interpretFormula
    (context : SemanticContext T) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

theorem line_shape_formula_atom_retains_the_actual_pulse_area
    (context : SemanticContext T)
    (formula : context.interpretAtom .equationsTwentyThroughTwentyTwoFormula) :
    2 * context.framework.oscillatingCouplingValue *
      context.framework.lengthValue context.framework.interactionRegionLength /
        context.framework.velocityValue context.framework.mostProbableVelocity =
      (3 : Real) / 5 * Real.pi :=
  context.framework.the_selected_prescription_uses_the_actual_source_coupling formula.1

theorem line_shape_result_atom_retains_resolved_fringe_structure
    (context : SemanticContext T)
    (lineShape : context.interpretAtom .establishedPulseStrengthAndWidths) :
    context.framework.SourceResolvedFringeStructureInputAt :=
  context.framework.established_line_shape_retains_the_resolved_fringe_structure lineShape

theorem line_shape_result_atom_retains_calculated_profile_width_errors
    (context : SemanticContext T)
    (lineShape : context.interpretAtom .establishedPulseStrengthAndWidths) :
    context.framework.CalculatedProfileWidthsAt :=
  context.framework.established_line_shape_retains_both_calculated_profile_width_errors lineShape

theorem line_shape_result_atom_retains_peak_normalized_full_width
    (context : SemanticContext T)
    (lineShape : context.interpretAtom .establishedPulseStrengthAndWidths) :
    WeakPerturbationSelection.ConditioningAdmissibleAt context.framework.selectedSourceBeamParameters.pulseArea ∧
      ResonanceLineShape.CentralFWHMAt
        (ResonanceLineShape.normalizedNearResponse context.framework.selectedSourceBeamParameters.pulseArea)
        context.framework.sourceLineShapeControls.selectedDimensionlessFWHM := by
  have normalized := context.framework.established_line_shape_retains_peak_normalized_selected_interference lineShape
  exact ⟨normalized.1, normalized.2.2⟩

theorem separated_transition_atom_retains_actual_coherent_dynamics
    (context : SemanticContext T)
    (transition : context.interpretAtom .establishedSeparatedFieldTransition) :
    PhysicsLogic.Framework.CoherentTwoState.NonvacuousCoherentTransitionAt
      (PhysicsLogic.Framework.CoherentTwoState.pulseFreePulseMatrix
        context.framework.mixingSineValue context.framework.mixingCosineValue
        context.framework.pulsePhaseValue context.framework.freeDetuningPhaseValue)
      PhysicsLogic.Framework.CoherentTwoState.lowerState
      context.framework.coherentPulseSequenceReadout.afterSecondPulse
      (context.framework.probabilityValue context.framework.singleVelocityProbability) :=
  context.framework.established_transition_retains_actual_coherent_dynamics transition

theorem velocity_average_atom_retains_actual_coherent_beam_and_frequency_sweeps
    (context : SemanticContext T)
    (averaging : context.interpretAtom .establishedVelocityAveragedResonance) :
    context.framework.ExactSourceBeamAverageAt ∧
      context.framework.SourceNearFrequencySweepAt ∧
      context.framework.SourceFarFrequencySweepAt ∧
      context.framework.SourceBeamHarmonicReductionAt :=
  ⟨context.framework.established_velocity_average_retains_normalized_molecular_beam_formula averaging,
    context.framework.established_velocity_average_retains_source_frequency_sweeps averaging⟩

theorem velocity_average_atom_retains_conditioned_speed_selection
    (context : SemanticContext T)
    (averaging : context.interpretAtom .establishedVelocityAveragedResonance)
    (pulseResonance : context.framework.selectedSourceBeamParameters.interactionDetuning = 0)
    (freeResonance : context.framework.selectedSourceBeamParameters.freeDetuning = 0)
    (admissible : WeakPerturbationSelection.ConditioningAdmissibleAt
      context.framework.selectedSourceBeamParameters.pulseArea) :
    MolecularBeamVelocityAverageReadout.sourceIntegral (fun speed =>
      MolecularBeamVelocityAverageReadout.molecularBeamWeightAt speed *
        context.framework.beamVelocityAverageReadout.velocityResolvedTransitionProbabilityAt speed /
          context.framework.probabilityValue context.framework.averagedTransitionProbability) = 1 :=
  context.framework.established_beam_at_double_resonance_has_normalized_selected_speed_law
    averaging pulseResonance freeResonance admissible

def interpretedClaims
    (context : SemanticContext T) : List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics
    (context : SemanticContext T) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

theorem empirical_comparison_atom_retains_original_table_one_widths
    (context : SemanticContext T)
    (empirical : context.interpretAtom .establishedEmpiricalComparison) :
    context.framework.TableOnePotassiumWidthEvidenceAt := by
  change context.framework.EstablishedEmpiricalComparison at empirical
  exact
    context.framework.established_empirical_comparison_retains_original_table_one_values
      empirical

theorem empirical_comparison_atom_retains_actual_coefficient_to_table_residuals
    (context : SemanticContext T)
    (empirical : context.interpretAtom .establishedEmpiricalComparison) :
    context.framework.TableOneTheoreticalWidthResidualsAt ∧
      ¬context.framework.TableOneCentralEntryHasHundredthRoundingBoundAt :=
  context.framework.established_empirical_comparison_retains_the_nonrounding_residuals empirical

theorem empirical_comparison_atom_retains_twenty_percent_broad_discrepancy
    (context : SemanticContext T)
    (empirical : context.interpretAtom .establishedEmpiricalComparison) :
    (context.framework.reportedWidthKilocyclesPerSecondValueAt
          context.framework.observedBroadWidth -
        context.framework.reportedWidthKilocyclesPerSecondValueAt
          context.framework.broadBackgroundWidth) /
      context.framework.reportedWidthKilocyclesPerSecondValueAt
        context.framework.observedBroadWidth = (1 : Real) / 5 := by
  change context.framework.EstablishedEmpiricalComparison at empirical
  exact
    context.framework
      |>.established_empirical_comparison_retains_twenty_percent_discrepancy
        empirical

theorem empirical_comparison_atom_retains_twenty_fivefold_observed_narrowing
    (context : SemanticContext T)
    (empirical : context.interpretAtom .establishedEmpiricalComparison) :
    context.framework.reportedWidthKilocyclesPerSecondValueAt
        context.framework.observedBroadWidth /
      context.framework.reportedWidthKilocyclesPerSecondValueAt
        context.framework.observedCentralWidth = (25 : Real) := by
  have evidence :=
    context.empirical_comparison_atom_retains_original_table_one_widths
      empirical
  exact
    context.framework
      |>.table_one_observed_broad_to_central_width_ratio_is_twenty_five
        evidence.2.2.1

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

theorem separated_transition_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.SeparatedFieldSetup)
    (calculation : context.framework.SeparatedEvolutionCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .separatedTransition := by
  have setupClaim := atomClaim context .separatedSetup
    .separatedFieldSetup (by rfl) setup
  have calculationClaim := atomClaim context .separatedCalculation
    .separatedEvolutionCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        separatedTransitionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateSeparatedSetup, .supplySeparatedCalculation,
        .deriveSeparatedResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateSeparatedSetup
        .separatedSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplySeparatedCalculation
        .separatedCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveSeparatedResult
        [.separatedSetup, .separatedCalculation] .separatedResult
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.separatedSetup, .separatedCalculation]
          premises .separatedSetup .separatedFieldSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.separatedSetup, .separatedCalculation]
          premises .separatedCalculation .separatedEvolutionCalculation
            (by simp) (by rfl)
      exact atomClaim context .separatedResult
        .establishedSeparatedFieldTransition (by rfl)
        (context.framework
          |>.pulse_free_phase_and_second_pulse_establish_transition_probability
            setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds separatedTransitionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .separatedTransition separatedTransitionRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem magnetic_moment_specialization_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          magneticMomentSpecializationRoute))
    (spinHalf : context.framework.isSpinHalfAt
      context.framework.spinHalfMoment context.framework.molecularBeam
        context.framework.selectedRegime)
    (higherSpin : context.framework.isHigherThanSpinHalfAt
      context.framework.higherSpinMoment context.framework.molecularBeam
        context.framework.selectedRegime)
    (fieldGeometry :
      context.framework.oscillatingFieldWeakPerpendicularAndRotatingAboutFixedAt
        context.framework.firstOscillatingField context.framework.fixedField
          context.framework.molecularBeam context.framework.selectedRegime)
    (calculation :
      context.framework.MagneticMomentSpecializationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .magneticMomentSpecialization := by
  have setup : context.framework.MagneticMomentSpecializationSetup :=
    ⟨spinHalf, higherSpin, fieldGeometry⟩
  have setupClaim := atomClaim context .magneticSetup
    .magneticMomentSpecializationSetup (by rfl) setup
  have calculationClaim := atomClaim context .magneticCalculation
    .magneticMomentSpecializationCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        magneticMomentSpecializationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMagneticSetup, .supplyMagneticCalculation,
        .deriveMagneticResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateMagneticSetup
        .magneticSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyMagneticCalculation
        .magneticCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveMagneticResult
        [.separatedResult, .magneticSetup, .magneticCalculation]
          .magneticResult (by decide)
      intro premises
      have transitionFromPremises := atomOfPremise context
        [.separatedResult, .magneticSetup, .magneticCalculation]
          premises .separatedResult .establishedSeparatedFieldTransition
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.separatedResult, .magneticSetup, .magneticCalculation]
          premises .magneticSetup .magneticMomentSpecializationSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.separatedResult, .magneticSetup, .magneticCalculation]
          premises .magneticCalculation
            .magneticMomentSpecializationCalculation (by simp) (by rfl)
      exact atomClaim context .magneticResult
        .establishedMagneticMomentSpecialization (by rfl)
        (context.framework
          |>.spin_half_case_and_majorana_formula_establish_magnetic_specialization
            transitionFromPremises setupFromPremises
              calculationFromPremises)
  exact certifyRoute context .magneticMomentSpecialization
    magneticMomentSpecializationRoute (by rfl) dependencies stepsSound
      (by decide) (by decide) (by decide)

theorem resonance_mechanism_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds resonanceMechanismRoute))
    (distribution : context.framework.beamHasVelocityDistributionAt
      context.framework.molecularBeam
        context.framework.beamVelocityDistribution
          context.framework.selectedRegime)
    (transitTimeVariation :
      context.framework.beamVelocityDistributionChangesTransitTimesAt
        context.framework.beamVelocityDistribution
          context.framework.separatedFieldApparatus
            context.framework.molecularBeam context.framework.selectedRegime)
    (calculation : context.framework.ResonanceMechanismCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .resonanceMechanism := by
  have setup : context.framework.VelocityAveragingSetup :=
    ⟨distribution, transitTimeVariation⟩
  have setupClaim := atomClaim context .averagingSetup
    .velocityAveragingSetup (by rfl) setup
  have calculationClaim := atomClaim context .mechanismCalculation
    .resonanceMechanismCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        resonanceMechanismRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateAveragingSetup, .supplyMechanismCalculation,
        .deriveMechanismResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateAveragingSetup
        .averagingSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyMechanismCalculation
        .mechanismCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveMechanismResult
        [.separatedResult, .averagingSetup, .mechanismCalculation]
          .mechanismResult (by decide)
      intro premises
      have transitionFromPremises := atomOfPremise context
        [.separatedResult, .averagingSetup, .mechanismCalculation]
          premises .separatedResult .establishedSeparatedFieldTransition
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.separatedResult, .averagingSetup, .mechanismCalculation]
          premises .averagingSetup .velocityAveragingSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.separatedResult, .averagingSetup, .mechanismCalculation]
          premises .mechanismCalculation .resonanceMechanismCalculation
            (by simp) (by rfl)
      exact atomClaim context .mechanismResult .establishedResonanceMechanism
        (by rfl)
        (context.framework
          |>.exact_and_off_resonant_mechanisms_establish_velocity_sensitive_resonance
            transitionFromPremises setupFromPremises
              calculationFromPremises)
  exact certifyRoute context .resonanceMechanism resonanceMechanismRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem velocity_distribution_average_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          velocityDistributionAverageRoute))
    (calculation : context.framework.VelocityDistributionAverageCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .velocityDistributionAverage := by
  have calculationClaim := atomClaim context .beamAverageCalculation
    .velocityDistributionAverageCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        velocityDistributionAverageRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyBeamAverageCalculation, .deriveBeamAverageResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .supplyBeamAverageCalculation
        .beamAverageCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveBeamAverageResult
        [.mechanismResult, .beamAverageCalculation] .beamAverageResult
          (by decide)
      intro premises
      have mechanismFromPremises := atomOfPremise context
        [.mechanismResult, .beamAverageCalculation]
          premises .mechanismResult .establishedResonanceMechanism
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.mechanismResult, .beamAverageCalculation]
          premises .beamAverageCalculation
            .velocityDistributionAverageCalculation (by simp) (by rfl)
      exact atomClaim context .beamAverageResult
        .establishedVelocityAveragedResonance (by rfl)
        (context.framework
          |>.velocity_distribution_and_resonance_calculation_establish_beam_curve
            mechanismFromPremises calculationFromPremises)
  exact certifyRoute context .velocityDistributionAverage
    velocityDistributionAverageRoute (by rfl) dependencies stepsSound
      (by decide) (by decide) (by decide)

theorem interpolation_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds interpolationScopeRoute))
    (assessment : context.framework.IntermediateIntervalAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .interpolationScope := by
  have assessmentClaim := atomClaim context .intervalAssessment
    .intermediateIntervalAssessment (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom
        interpolationScopeRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyIntervalAssessment, .deriveInterpolationScope]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .supplyIntervalAssessment
        .intervalAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .deriveInterpolationScope
        [.beamAverageResult, .intervalAssessment]
          .interpolationScopeResult (by decide)
      intro premises
      have averageFromPremises := atomOfPremise context
        [.beamAverageResult, .intervalAssessment]
          premises .beamAverageResult .establishedVelocityAveragedResonance
            (by simp) (by rfl)
      have assessmentFromPremises := atomOfPremise context
        [.beamAverageResult, .intervalAssessment]
          premises .intervalAssessment .intermediateIntervalAssessment
            (by simp) (by rfl)
      exact atomClaim context .interpolationScopeResult
        .establishedApproximationAndInterpolationScope (by rfl)
        (context.framework
          |>.near_far_calculations_and_interpolation_assessment_establish_scope
            averageFromPremises assessmentFromPremises)
  exact certifyRoute context .interpolationScope interpolationScopeRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem pulse_strength_and_widths_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds pulseStrengthAndWidthsRoute))
    (calculation : context.framework.PulseStrengthAndWidthCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .pulseStrengthAndWidths := by
  have calculationClaim := atomClaim context .lineShapeCalculation
    .pulseStrengthAndWidthCalculation (by rfl) calculation.2
  have torreyClaim := atomClaim context .torreyOptimization
    .torreyPeakOptimizationInput (by rfl) calculation.1
  have stepsSound :
      argument.StepsSound context.interpretAtom
        pulseStrengthAndWidthsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.importTorreyOptimization, .supplyLineShapeCalculation, .deriveLineShapeFormula,
        .deriveLineShapeResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .importTorreyOptimization
        .torreyOptimization (by decide) torreyClaim
    · exact certifyPremiseFreeStep context .supplyLineShapeCalculation
        .lineShapeCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveLineShapeFormula
        [.interpolationScopeResult, .lineShapeCalculation]
          .lineShapeFormula (by decide)
      intro premises
      have scopeFromPremises := atomOfPremise context
        [.interpolationScopeResult, .lineShapeCalculation]
          premises .interpolationScopeResult
            .establishedApproximationAndInterpolationScope
              (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.interpolationScopeResult, .lineShapeCalculation]
          premises .lineShapeCalculation .pulseStrengthAndWidthCalculation
            (by simp) (by rfl)
      exact atomClaim context .lineShapeFormula
        .equationsTwentyThroughTwentyTwoFormula (by rfl)
        (context.framework
          |>.line_shape_calculation_retains_equations_twenty_through_twenty_two
            scopeFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveLineShapeResult
        [.interpolationScopeResult, .lineShapeCalculation, .lineShapeFormula, .torreyOptimization]
          .lineShapeResult (by decide)
      intro premises
      have scopeFromPremises := atomOfPremise context
        [.interpolationScopeResult, .lineShapeCalculation, .lineShapeFormula, .torreyOptimization]
          premises .interpolationScopeResult
            .establishedApproximationAndInterpolationScope
              (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.interpolationScopeResult, .lineShapeCalculation, .lineShapeFormula, .torreyOptimization]
          premises .lineShapeCalculation .pulseStrengthAndWidthCalculation
            (by simp) (by rfl)
      have formulaFromPremises := atomOfPremise context
        [.interpolationScopeResult, .lineShapeCalculation, .lineShapeFormula, .torreyOptimization]
          premises .lineShapeFormula
            .equationsTwentyThroughTwentyTwoFormula
              (by simp) (by rfl)
      have torreyFromPremises := atomOfPremise context
        [.interpolationScopeResult, .lineShapeCalculation, .lineShapeFormula, .torreyOptimization]
          premises .torreyOptimization .torreyPeakOptimizationInput (by simp) (by rfl)
      exact atomClaim context .lineShapeResult
        .establishedPulseStrengthAndWidths (by rfl)
        (context.framework
          |>.selected_strengths_and_width_calculation_establish_line_shape
            scopeFromPremises ⟨torreyFromPremises, calculationFromPremises⟩ formulaFromPremises)
  exact certifyRoute context .pulseStrengthAndWidths
    pulseStrengthAndWidthsRoute (by rfl) dependencies stepsSound
      (by decide) (by decide) (by decide)

theorem empirical_comparison_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds empiricalComparisonRoute))
    (observed : context.framework.observationPerformedAt
      context.framework.potassiumObservation context.framework.molecularBeam
        context.framework.selectedRegime)
    (usesMethod : context.framework.observationUsesSeparatedFieldMethodAt
      context.framework.potassiumObservation
        context.framework.separatedFieldApparatus
          context.framework.selectedRegime)
    (calculation : context.framework.EmpiricalComparisonCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .empiricalComparison := by
  have setup : context.framework.EmpiricalComparisonSetup :=
    ⟨observed, usesMethod⟩
  have setupClaim := atomClaim context .empiricalSetup
    .empiricalComparisonSetup (by rfl) setup
  have calculationClaim := atomClaim context .empiricalCalculation
    .empiricalComparisonCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom
        empiricalComparisonRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateEmpiricalSetup, .supplyEmpiricalCalculation,
        .deriveEmpiricalResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateEmpiricalSetup
        .empiricalSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyEmpiricalCalculation
        .empiricalCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveEmpiricalResult
        [.lineShapeResult, .empiricalSetup, .empiricalCalculation]
          .empiricalResult (by decide)
      intro premises
      have lineShapeFromPremises := atomOfPremise context
        [.lineShapeResult, .empiricalSetup, .empiricalCalculation]
          premises .lineShapeResult .establishedPulseStrengthAndWidths
            (by simp) (by rfl)
      have setupFromPremises := atomOfPremise context
        [.lineShapeResult, .empiricalSetup, .empiricalCalculation]
          premises .empiricalSetup .empiricalComparisonSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.lineShapeResult, .empiricalSetup, .empiricalCalculation]
          premises .empiricalCalculation .empiricalComparisonCalculation
            (by simp) (by rfl)
      exact atomClaim context .empiricalResult
        .establishedEmpiricalComparison (by rfl)
        (context.framework
          |>.reported_potassium_widths_establish_qualified_empirical_comparison
            lineShapeFromPremises setupFromPremises
              calculationFromPremises)
  exact certifyRoute context .empiricalComparison empiricalComparisonRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem resonance_offset_interpretation_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          resonanceOffsetInterpretationRoute))
    (assessment :
      context.framework.ResonanceOffsetInterpretationAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .resonanceOffsetInterpretation := by
  have assessmentClaim := atomClaim context .offsetAssessment
    .resonanceOffsetInterpretationAssessment (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom
        resonanceOffsetInterpretationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyOffsetAssessment, .deriveOffsetResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .supplyOffsetAssessment
        .offsetAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .deriveOffsetResult
        [.empiricalResult, .offsetAssessment] .offsetResult
          (by decide)
      intro premises
      have empiricalFromPremises := atomOfPremise context
        [.empiricalResult, .offsetAssessment] premises .empiricalResult
          .establishedEmpiricalComparison (by simp) (by rfl)
      have assessmentFromPremises := atomOfPremise context
        [.empiricalResult, .offsetAssessment] premises .offsetAssessment
          .resonanceOffsetInterpretationAssessment (by simp) (by rfl)
      exact atomClaim context .offsetResult
        .establishedResonanceOffsetInterpretation (by rfl)
        (context.framework
          |>.empirical_comparison_and_offset_assessment_retain_interpretive_scope
            empiricalFromPremises assessmentFromPremises)
  exact certifyRoute context .resonanceOffsetInterpretation
    resonanceOffsetInterpretationRoute (by rfl) dependencies stepsSound
      (by decide) (by decide) (by decide)

theorem discrepancy_interpretation_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds discrepancyInterpretationRoute))
    (assessment : context.framework.DiscrepancyInterpretationAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .discrepancyInterpretation := by
  have assessmentClaim := atomClaim context .discrepancyAssessment
    .discrepancyInterpretationAssessment (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom
        discrepancyInterpretationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyDiscrepancyAssessment, .deriveDiscrepancyResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .supplyDiscrepancyAssessment
        .discrepancyAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .deriveDiscrepancyResult
        [.empiricalResult, .discrepancyAssessment] .discrepancyResult
          (by decide)
      intro premises
      have empiricalFromPremises := atomOfPremise context
        [.empiricalResult, .discrepancyAssessment]
          premises .empiricalResult .establishedEmpiricalComparison
            (by simp) (by rfl)
      have assessmentFromPremises := atomOfPremise context
        [.empiricalResult, .discrepancyAssessment]
          premises .discrepancyAssessment .discrepancyInterpretationAssessment
            (by simp) (by rfl)
      exact atomClaim context .discrepancyResult
        .establishedDiscrepancyInterpretation (by rfl)
        (context.framework
          |>.empirical_comparison_and_discrepancy_assessment_retain_interpretive_scope
            empiricalFromPremises assessmentFromPremises)
  exact certifyRoute context .discrepancyInterpretation
    discrepancyInterpretationRoute (by rfl) dependencies stepsSound
      (by decide) (by decide) (by decide)

theorem field_averaging_and_precision_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds fieldAveragingAndPrecisionRoute))
    (assessment : context.framework.FieldAveragingAndPrecisionAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .fieldAveragingAndPrecision := by
  have assessmentClaim := atomClaim context .precisionAssessment
    .fieldAveragingAndPrecisionAssessment (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom
        fieldAveragingAndPrecisionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyPrecisionAssessment, .derivePrecisionResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .supplyPrecisionAssessment
        .precisionAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .derivePrecisionResult
        [.lineShapeResult, .empiricalResult, .precisionAssessment]
          .precisionResult (by decide)
      intro premises
      have lineShapeFromPremises := atomOfPremise context
        [.lineShapeResult, .empiricalResult, .precisionAssessment]
          premises .lineShapeResult .establishedPulseStrengthAndWidths
            (by simp) (by rfl)
      have empiricalFromPremises := atomOfPremise context
        [.lineShapeResult, .empiricalResult, .precisionAssessment]
          premises .empiricalResult .establishedEmpiricalComparison
            (by simp) (by rfl)
      have assessmentFromPremises := atomOfPremise context
        [.lineShapeResult, .empiricalResult, .precisionAssessment]
          premises .precisionAssessment .fieldAveragingAndPrecisionAssessment
            (by simp) (by rfl)
      exact atomClaim context .precisionResult
        .establishedFieldAveragingAndPrecision (by rfl)
        (context.framework
          |>.line_shape_and_observation_establish_scoped_precision_assessment
            lineShapeFromPremises empiricalFromPremises
              assessmentFromPremises)
  exact certifyRoute context .fieldAveragingAndPrecision
    fieldAveragingAndPrecisionRoute (by rfl) dependencies stepsSound
      (by decide) (by decide) (by decide)

theorem spectroscopy_applications_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds spectroscopyApplicationsRoute))
    (assessment : context.framework.SpectroscopyApplicationAssessment) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .spectroscopyApplications := by
  have assessmentClaim := atomClaim context .applicationAssessment
    .spectroscopyApplicationAssessment (by rfl) assessment
  have stepsSound :
      argument.StepsSound context.interpretAtom
        spectroscopyApplicationsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyApplicationAssessment, .deriveApplicationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .supplyApplicationAssessment
        .applicationAssessment (by decide) assessmentClaim
    · apply certifyPremiseAwareStep context .deriveApplicationResult
        [.separatedResult, .applicationAssessment] .applicationResult
          (by decide)
      intro premises
      have transitionFromPremises := atomOfPremise context
        [.separatedResult, .applicationAssessment]
          premises .separatedResult .establishedSeparatedFieldTransition
            (by simp) (by rfl)
      have assessmentFromPremises := atomOfPremise context
        [.separatedResult, .applicationAssessment]
          premises .applicationAssessment .spectroscopyApplicationAssessment
            (by simp) (by rfl)
      exact atomClaim context .applicationResult
        .establishedSpectroscopyApplications (by rfl)
        (context.framework
          |>.transition_and_application_assessment_establish_scoped_applications
            transitionFromPremises assessmentFromPremises)
  exact certifyRoute context .spectroscopyApplications
    spectroscopyApplicationsRoute (by rfl) dependencies stepsSound
      (by decide) (by decide) (by decide)

theorem operational_access_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.MethodAdvantagesSetup) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .operationalAccess := by
  have setupClaim := atomClaim context .accessSetup .methodAdvantagesSetup
    (by rfl) setup
  have stepsSound :
      argument.StepsSound context.interpretAtom
        operationalAccessRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateAccessSetup, .deriveAccessResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeStep context .stateAccessSetup
        .accessSetup (by decide) setupClaim
    · apply certifyPremiseAwareStep context .deriveAccessResult
        [.accessSetup] .accessResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.accessSetup] premises .accessSetup .methodAdvantagesSetup
          (by simp) (by rfl)
      exact atomClaim context .accessResult
        .establishedIntermediateSplittingAccess (by rfl)
        (context.framework
          |>.separated_field_method_establishes_intermediate_splitting_access
            setupFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds operationalAccessRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .operationalAccess operationalAccessRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem complete_scoped_result_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeScopedResultRoute)) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .completeScopedResult := by
  have stepsSound :
      argument.StepsSound context.interpretAtom
        completeScopedResultRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.composeCompleteConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    apply certifyPremiseAwareStep context .composeCompleteConclusion
      [.magneticResult, .offsetResult, .discrepancyResult,
        .precisionResult, .applicationResult, .accessResult]
        .completeConclusion (by decide)
    intro premises
    have magneticFromPremises := atomOfPremise context
      [.magneticResult, .offsetResult, .discrepancyResult,
        .precisionResult, .applicationResult, .accessResult]
        premises .magneticResult .establishedMagneticMomentSpecialization
          (by simp) (by rfl)
    have offsetFromPremises := atomOfPremise context
      [.magneticResult, .offsetResult, .discrepancyResult,
        .precisionResult, .applicationResult, .accessResult]
        premises .offsetResult .establishedResonanceOffsetInterpretation
          (by simp) (by rfl)
    have discrepancyFromPremises := atomOfPremise context
      [.magneticResult, .offsetResult, .discrepancyResult,
        .precisionResult, .applicationResult, .accessResult]
        premises .discrepancyResult .establishedDiscrepancyInterpretation
          (by simp) (by rfl)
    have precisionFromPremises := atomOfPremise context
      [.magneticResult, .offsetResult, .discrepancyResult,
        .precisionResult, .applicationResult, .accessResult]
        premises .precisionResult .establishedFieldAveragingAndPrecision
          (by simp) (by rfl)
    have applicationsFromPremises := atomOfPremise context
      [.magneticResult, .offsetResult, .discrepancyResult,
        .precisionResult, .applicationResult, .accessResult]
        premises .applicationResult .establishedSpectroscopyApplications
          (by simp) (by rfl)
    have accessFromPremises := atomOfPremise context
      [.magneticResult, .offsetResult, .discrepancyResult,
        .precisionResult, .applicationResult, .accessResult]
        premises .accessResult .establishedIntermediateSplittingAccess
          (by simp) (by rfl)
    exact atomClaim context .completeConclusion .completeRamseyConclusion
      (by rfl)
      (context.framework
        |>.all_routes_establish_complete_ramsey_conclusion
          magneticFromPremises offsetFromPremises discrepancyFromPremises
            precisionFromPremises applicationsFromPremises
              accessFromPremises)
  exact certifyRoute context .completeScopedResult completeScopedResultRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (separatedSetup : context.framework.SeparatedFieldSetup)
    (separatedCalculation :
      context.framework.SeparatedEvolutionCalculation)
    (spinHalf : context.framework.isSpinHalfAt
      context.framework.spinHalfMoment context.framework.molecularBeam
        context.framework.selectedRegime)
    (higherSpin : context.framework.isHigherThanSpinHalfAt
      context.framework.higherSpinMoment context.framework.molecularBeam
        context.framework.selectedRegime)
    (fieldGeometry :
      context.framework.oscillatingFieldWeakPerpendicularAndRotatingAboutFixedAt
        context.framework.firstOscillatingField context.framework.fixedField
          context.framework.molecularBeam context.framework.selectedRegime)
    (magneticCalculation :
      context.framework.MagneticMomentSpecializationCalculation)
    (distribution : context.framework.beamHasVelocityDistributionAt
      context.framework.molecularBeam
        context.framework.beamVelocityDistribution
          context.framework.selectedRegime)
    (transitTimeVariation :
      context.framework.beamVelocityDistributionChangesTransitTimesAt
        context.framework.beamVelocityDistribution
          context.framework.separatedFieldApparatus
            context.framework.molecularBeam context.framework.selectedRegime)
    (mechanismCalculation : context.framework.ResonanceMechanismCalculation)
    (beamAverageCalculation :
      context.framework.VelocityDistributionAverageCalculation)
    (intervalAssessment : context.framework.IntermediateIntervalAssessment)
    (lineShapeCalculation :
      context.framework.PulseStrengthAndWidthCalculation)
    (observed : context.framework.observationPerformedAt
      context.framework.potassiumObservation context.framework.molecularBeam
        context.framework.selectedRegime)
    (usesMethod : context.framework.observationUsesSeparatedFieldMethodAt
      context.framework.potassiumObservation
        context.framework.separatedFieldApparatus
          context.framework.selectedRegime)
    (empiricalCalculation : context.framework.EmpiricalComparisonCalculation)
    (offsetAssessment :
      context.framework.ResonanceOffsetInterpretationAssessment)
    (discrepancyAssessment :
      context.framework.DiscrepancyInterpretationAssessment)
    (precisionAssessment :
      context.framework.FieldAveragingAndPrecisionAssessment)
    (applicationAssessment :
      context.framework.SpectroscopyApplicationAssessment)
    (accessSetup : context.framework.MethodAdvantagesSetup) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have transitionCertificate :=
    separated_transition_route_is_semantically_realized context
      separatedSetup separatedCalculation
  have magneticDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          magneticMomentSpecializationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.separatedTransition]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact transitionCertificate
  have magneticCertificate :=
    magnetic_moment_specialization_route_is_semantically_realized context
      magneticDependencies spinHalf higherSpin fieldGeometry
        magneticCalculation
  have mechanismDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds resonanceMechanismRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.separatedTransition]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact transitionCertificate
  have mechanismCertificate :=
    resonance_mechanism_route_is_semantically_realized context
      mechanismDependencies distribution transitTimeVariation
        mechanismCalculation
  have averageDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          velocityDistributionAverageRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.resonanceMechanism, .separatedTransition]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact mechanismCertificate
    · exact transitionCertificate
  have averageCertificate :=
    velocity_distribution_average_route_is_semantically_realized context
      averageDependencies beamAverageCalculation
  have interpolationDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds interpolationScopeRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.velocityDistributionAverage, .resonanceMechanism,
        .separatedTransition]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact averageCertificate
    · exact mechanismCertificate
    · exact transitionCertificate
  have interpolationCertificate :=
    interpolation_scope_route_is_semantically_realized context
      interpolationDependencies intervalAssessment
  have lineShapeDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds pulseStrengthAndWidthsRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.interpolationScope, .velocityDistributionAverage,
        .resonanceMechanism, .separatedTransition]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact interpolationCertificate
    · exact averageCertificate
    · exact mechanismCertificate
    · exact transitionCertificate
  have lineShapeCertificate :=
    pulse_strength_and_widths_route_is_semantically_realized context
      lineShapeDependencies lineShapeCalculation
  have empiricalDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds empiricalComparisonRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.pulseStrengthAndWidths, .interpolationScope,
        .velocityDistributionAverage, .resonanceMechanism,
        .separatedTransition]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact lineShapeCertificate
    · exact interpolationCertificate
    · exact averageCertificate
    · exact mechanismCertificate
    · exact transitionCertificate
  have empiricalCertificate :=
    empirical_comparison_route_is_semantically_realized context
      empiricalDependencies observed usesMethod empiricalCalculation
  have offsetDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          resonanceOffsetInterpretationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.empiricalComparison, .pulseStrengthAndWidths, .interpolationScope,
        .velocityDistributionAverage, .resonanceMechanism,
        .separatedTransition]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact empiricalCertificate
    · exact lineShapeCertificate
    · exact interpolationCertificate
    · exact averageCertificate
    · exact mechanismCertificate
    · exact transitionCertificate
  have offsetCertificate :=
    resonance_offset_interpretation_route_is_semantically_realized context
      offsetDependencies offsetAssessment
  have discrepancyDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds discrepancyInterpretationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.empiricalComparison, .pulseStrengthAndWidths, .interpolationScope,
        .velocityDistributionAverage, .resonanceMechanism,
        .separatedTransition]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact empiricalCertificate
    · exact lineShapeCertificate
    · exact interpolationCertificate
    · exact averageCertificate
    · exact mechanismCertificate
    · exact transitionCertificate
  have discrepancyCertificate :=
    discrepancy_interpretation_route_is_semantically_realized context
      discrepancyDependencies discrepancyAssessment
  have precisionDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds
          fieldAveragingAndPrecisionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.pulseStrengthAndWidths, .empiricalComparison, .interpolationScope,
        .velocityDistributionAverage, .resonanceMechanism,
        .separatedTransition]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact lineShapeCertificate
    · exact empiricalCertificate
    · exact interpolationCertificate
    · exact averageCertificate
    · exact mechanismCertificate
    · exact transitionCertificate
  have precisionCertificate :=
    field_averaging_and_precision_route_is_semantically_realized context
      precisionDependencies precisionAssessment
  have applicationDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds spectroscopyApplicationsRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.separatedTransition]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact transitionCertificate
  have applicationCertificate :=
    spectroscopy_applications_route_is_semantically_realized context
      applicationDependencies applicationAssessment
  have accessCertificate :=
    operational_access_route_is_semantically_realized context accessSetup
  have completeDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds completeScopedResultRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.magneticMomentSpecialization, .resonanceOffsetInterpretation,
        .discrepancyInterpretation, .fieldAveragingAndPrecision,
        .spectroscopyApplications, .operationalAccess,
        .separatedTransition, .empiricalComparison,
        .pulseStrengthAndWidths, .interpolationScope,
        .velocityDistributionAverage, .resonanceMechanism]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl
    · exact magneticCertificate
    · exact offsetCertificate
    · exact discrepancyCertificate
    · exact precisionCertificate
    · exact applicationCertificate
    · exact accessCertificate
    · exact transitionCertificate
    · exact empiricalCertificate
    · exact lineShapeCertificate
    · exact interpolationCertificate
    · exact averageCertificate
    · exact mechanismCertificate
  have completeCertificate :=
    complete_scoped_result_route_is_semantically_realized context
      completeDependencies
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.separatedTransition, .magneticMomentSpecialization,
      .resonanceMechanism, .velocityDistributionAverage,
      .interpolationScope, .pulseStrengthAndWidths,
      .empiricalComparison, .resonanceOffsetInterpretation,
      .discrepancyInterpretation, .fieldAveragingAndPrecision,
      .spectroscopyApplications, .operationalAccess,
      .completeScopedResult]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
  · exact transitionCertificate
  · exact magneticCertificate
  · exact mechanismCertificate
  · exact averageCertificate
  · exact interpolationCertificate
  · exact lineShapeCertificate
  · exact empiricalCertificate
  · exact offsetCertificate
  · exact discrepancyCertificate
  · exact precisionCertificate
  · exact applicationCertificate
  · exact accessCertificate
  · exact completeCertificate

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (separatedSetup : context.framework.SeparatedFieldSetup)
    (separatedCalculation :
      context.framework.SeparatedEvolutionCalculation)
    (spinHalf : context.framework.isSpinHalfAt
      context.framework.spinHalfMoment context.framework.molecularBeam
        context.framework.selectedRegime)
    (higherSpin : context.framework.isHigherThanSpinHalfAt
      context.framework.higherSpinMoment context.framework.molecularBeam
        context.framework.selectedRegime)
    (fieldGeometry :
      context.framework.oscillatingFieldWeakPerpendicularAndRotatingAboutFixedAt
        context.framework.firstOscillatingField context.framework.fixedField
          context.framework.molecularBeam context.framework.selectedRegime)
    (magneticCalculation :
      context.framework.MagneticMomentSpecializationCalculation)
    (distribution : context.framework.beamHasVelocityDistributionAt
      context.framework.molecularBeam
        context.framework.beamVelocityDistribution
          context.framework.selectedRegime)
    (transitTimeVariation :
      context.framework.beamVelocityDistributionChangesTransitTimesAt
        context.framework.beamVelocityDistribution
          context.framework.separatedFieldApparatus
            context.framework.molecularBeam context.framework.selectedRegime)
    (mechanismCalculation : context.framework.ResonanceMechanismCalculation)
    (beamAverageCalculation :
      context.framework.VelocityDistributionAverageCalculation)
    (intervalAssessment : context.framework.IntermediateIntervalAssessment)
    (lineShapeCalculation :
      context.framework.PulseStrengthAndWidthCalculation)
    (observed : context.framework.observationPerformedAt
      context.framework.potassiumObservation context.framework.molecularBeam
        context.framework.selectedRegime)
    (usesMethod : context.framework.observationUsesSeparatedFieldMethodAt
      context.framework.potassiumObservation
        context.framework.separatedFieldApparatus
          context.framework.selectedRegime)
    (empiricalCalculation : context.framework.EmpiricalComparisonCalculation)
    (offsetAssessment :
      context.framework.ResonanceOffsetInterpretationAssessment)
    (discrepancyAssessment :
      context.framework.DiscrepancyInterpretationAssessment)
    (precisionAssessment :
      context.framework.FieldAveragingAndPrecisionAssessment)
    (applicationAssessment :
      context.framework.SpectroscopyApplicationAssessment)
    (accessSetup : context.framework.MethodAdvantagesSetup) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds :=
  all_routes_are_semantically_realizable context separatedSetup
    separatedCalculation spinHalf higherSpin fieldGeometry
      magneticCalculation distribution transitTimeVariation
        mechanismCalculation beamAverageCalculation intervalAssessment
          lineShapeCalculation observed usesMethod empiricalCalculation
            offsetAssessment discrepancyAssessment precisionAssessment
              applicationAssessment accessSetup

end SemanticContext

end PhysicsLogic.Papers.Ramsey1950
