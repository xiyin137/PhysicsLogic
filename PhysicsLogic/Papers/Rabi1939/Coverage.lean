import PhysicsLogic.Papers.Rabi1939
import PhysicsLogic.Papers.Rabi1939.SourceMap
import PhysicsLogic.Logic.Semantics

/-!
# Semantic Coverage for Rabi et al. 1939

Every source-map atom receives proposition-valued paper-local semantics. Each
declared route is certified from the outputs of its predecessor routes and
explicit physical, calculation, observational, or scope hypotheses.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Rabi1939

open PhysicsLogic.Logic

structure SemanticContext (T : RabiTypes) where
  framework : MolecularBeamResonanceFramework T

namespace SemanticContext

variable {T : RabiTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .resonanceDynamicsSetup => context.framework.ResonanceDynamicsSetup
  | .resonanceDynamicsCalculation =>
      context.framework.ResonanceDynamicsCalculation
  | .resonanceFormula =>
      context.framework.EquationsOneAndTwoResonanceFormulaAt
  | .normalizedDrivenTransitionOutcomes =>
      context.framework.NormalizedAuxiliaryAndLi7TransitionsAt
  | .oscillatingSignedMomentAmbiguity =>
      context.framework.OscillatingSignedMomentAmbiguityAt
  | .establishedResonanceDynamics =>
      context.framework.EstablishedResonanceDynamics
  | .beamReadoutSetup => context.framework.BeamReadoutSetup
  | .beamReadoutCalculation => context.framework.BeamReadoutCalculation
  | .molecularBeamForceSetup => context.framework.MolecularBeamForceSetup
  | .molecularBeamForceCalculation => context.framework.MolecularBeamForceCalculation
  | .establishedMolecularBeamReduction => context.framework.EstablishedMolecularBeamReduction
  | .establishedBeamResonanceReadout =>
      context.framework.EstablishedBeamResonanceReadout
  | .calibratedObservationSetup =>
      context.framework.CalibratedObservationSetup
  | .calibrationAndObservationCalculation =>
      context.framework.CalibrationAndObservationCalculation
  | .establishedCalibratedResonanceObservation =>
      context.framework.EstablishedCalibratedResonanceObservation
  | .nuclearMomentInferenceSetup =>
      context.framework.NuclearMomentInferenceSetup
  | .nuclearMomentInferenceCalculation =>
      context.framework.NuclearMomentInferenceCalculation
  | .nuclearMomentFormula =>
      context.framework.NuclearMomentExtractionSourceFormulaAt
  | .establishedNuclearMoments =>
      context.framework.EstablishedNuclearMoments
  | .li7FormulaSetup => context.framework.Li7FormulaSetup
  | .establishedLi7MomentRepresentation =>
      context.framework.AssignedLi7MomentRepresentation ∧
        context.framework.RecordedLi7MomentEstimate
  | .molecularHighFieldSetup => context.framework.MolecularHighFieldSetup
  | .molecularInteractionCalculation => context.framework.MolecularInteractionCalculation
  | .establishedMolecularMomentPrecision => context.framework.EstablishedMolecularMomentPrecision
  | .reportedPrecisionAssessment => context.framework.ReportedPrecisionAssessment
  | .tentativeLineShiftAssessment => context.framework.TentativeLineShiftAssessment
  | .precisionCalculationAssessment =>
      context.framework.PrecisionCalculationAssessment
  | .lineShapeOpenScope => context.framework.LineShapeOpenScope
  | .methodLimitationScope => context.framework.MethodLimitationScope
  | .establishedPrecisionScope => context.framework.EstablishedPrecisionScope
  | .directHyperfineComparison => context.framework.DirectHyperfineComparison
  | .alternativeInterpretationScope =>
      context.framework.AlternativeInterpretationScope
  | .unresolvedComparisonScope =>
      context.framework.UnresolvedComparisonScope
  | .modelComparisonScope => context.framework.ModelComparisonScope
  | .establishedQualifiedDiscussion =>
      context.framework.EstablishedQualifiedDiscussion
  | .completeRabiConclusion => context.framework.CompleteRabiConclusion

def interpretFormula
    (context : SemanticContext T) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

theorem dynamics_atom_retains_actual_coherent_pulse
    (context : SemanticContext T)
    (dynamics : context.interpretAtom .establishedResonanceDynamics) :
    PhysicsLogic.Framework.CoherentTwoState.NonvacuousCoherentTransitionAt
      context.framework.selectedResonanceFormulaReadout.printedPulseMatrix
      PhysicsLogic.Framework.CoherentTwoState.lowerState
      (context.framework.selectedResonanceFormulaReadout.printedPulseMatrix.mulVec
        PhysicsLogic.Framework.CoherentTwoState.lowerState)
      context.framework.selectedResonanceFormulaReadout.transitionProbability :=
  context.framework.established_resonance_dynamics_realizes_actual_coherent_pulse dynamics

theorem molecular_precision_atom_retains_the_actual_li7_moment_error_bound
    (context : SemanticContext T)
    (precision : context.interpretAtom .establishedMolecularMomentPrecision) :
    ∀ branch spectator,
      |context.framework.selectedMolecularHighFieldCase.spectrum.inferredMomentMagnitude
          context.framework.selectedMolecularHighFieldCase.field branch spectator -
        abs (context.framework.signedMomentValueAt context.framework.li7Nucleus)| /
        abs (context.framework.signedMomentValueAt context.framework.li7Nucleus) <
          context.framework.selectedMolecularHighFieldCase.relativeTolerance :=
  context.framework.established_molecular_precision_bounds_the_actual_li7_moment_error precision

theorem molecular_precision_atom_retains_the_conditional_valid_field_family_extension
    (context : SemanticContext T)
    (precision : context.interpretAtom .establishedMolecularMomentPrecision)
    (available : context.framework.selectedMolecularHighFieldCase.UnboundedValidFieldsAt)
    (calculation : context.framework.selectedMolecularHighFieldCase.UniformFieldFamilyCalculationAt)
    (epsilon : Real) (positive : 0 < epsilon) :
    ∃ field, ({ context.framework.selectedMolecularHighFieldCase with field := field, relativeTolerance := epsilon } :
      MolecularRegime.HighFieldCase 3 T.SpectatorState).EstablishedAt :=
  context.framework.the_molecular_precision_result_retains_the_conditional_arbitrary_precision_extension
    precision available calculation epsilon positive

theorem molecular_force_atom_retains_the_actual_joint_readout_and_integration_domains
    (context : SemanticContext T)
    (reduction : context.interpretAtom .establishedMolecularBeamReduction) :
    (context.framework.molecularBeamReadoutAt context.framework.liClMolecule context.framework.selectedRegime).baselineSignal =
        (context.framework.beamReadoutDataAt context.framework.liClMolecule context.framework.selectedRegime).baselineSignal ∧
      (context.framework.molecularBeamReadoutAt context.framework.liClMolecule context.framework.selectedRegime).drivenSignal =
        (context.framework.beamReadoutDataAt context.framework.liClMolecule context.framework.selectedRegime).drivenSignal ∧
      MeasureTheory.Integrable
        (context.framework.molecularBeamReadoutAt context.framework.liClMolecule context.framework.selectedRegime).baselineDensity
        (context.framework.beamReadoutDataAt context.framework.liClMolecule context.framework.selectedRegime).sourceMeasure ∧
      MeasureTheory.Integrable
        (context.framework.molecularBeamReadoutAt context.framework.liClMolecule context.framework.selectedRegime).drivenDensity
        (context.framework.beamReadoutDataAt context.framework.liClMolecule context.framework.selectedRegime).sourceMeasure ∧
      (∀ᵐ speed ∂(context.framework.beamReadoutDataAt context.framework.liClMolecule context.framework.selectedRegime).sourceMeasure,
        (context.framework.molecularBeamReadoutAt context.framework.liClMolecule context.framework.selectedRegime).ConditionalExpectationsDefinedAt speed) :=
  reduction.2.2

def interpretedClaims
    (context : SemanticContext T) : List (ClaimId × Prop) :=
  claims.map fun claim =>
    (claim.id, context.interpretFormula claim.formula)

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

theorem resonant_transition_dynamics_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ResonanceDynamicsSetup)
    (calculation : context.framework.ResonanceDynamicsCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .resonantTransitionDynamics := by
  have setupClaim :=
    atomClaim context .dynamicsSetup .resonanceDynamicsSetup (by rfl) setup
  have calculationClaim :=
    atomClaim context .dynamicsCalculation .resonanceDynamicsCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom dynamicsRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateDynamicsSetup, .supplyDynamicsCalculation,
        .retainResonanceFormula, .deriveNormalizedTransitionProbability,
        .deriveOscillatingSignedMomentAmbiguity, .deriveDynamicsResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateDynamicsSetup
        .dynamicsSetup (by decide) setupClaim
    · exact certifyPremiseFreeStep context .supplyDynamicsCalculation
        .dynamicsCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .retainResonanceFormula
        [.dynamicsSetup, .dynamicsCalculation] .dynamicsFormula
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.dynamicsSetup, .dynamicsCalculation] premises .dynamicsSetup
          .resonanceDynamicsSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.dynamicsSetup, .dynamicsCalculation] premises
          .dynamicsCalculation .resonanceDynamicsCalculation
            (by simp) (by rfl)
      exact atomClaim context .dynamicsFormula .resonanceFormula
        (by rfl)
        (context.framework
          |>.resonance_dynamics_calculation_retains_equations_one_and_two
            setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context
        .deriveNormalizedTransitionProbability [.dynamicsFormula]
          .dynamicsProbability (by decide)
      intro premises
      have formulaFromPremises := atomOfPremise context
        [.dynamicsFormula] premises .dynamicsFormula
          .resonanceFormula (by simp) (by rfl)
      exact atomClaim context .dynamicsProbability
        .normalizedDrivenTransitionOutcomes (by rfl)
        (context.framework.the_source_formula_normalizes_the_auxiliary_and_li7_transition_matrix
          formulaFromPremises)
    · apply certifyPremiseAwareStep context
        .deriveOscillatingSignedMomentAmbiguity [.dynamicsFormula]
          .dynamicsSignAmbiguity (by decide)
      intro premises
      have formulaFromPremises := atomOfPremise context
        [.dynamicsFormula] premises .dynamicsFormula
          .resonanceFormula (by simp) (by rfl)
      exact atomClaim context .dynamicsSignAmbiguity
        .oscillatingSignedMomentAmbiguity (by rfl)
        (context.framework
          |>.resonance_formula_derives_opposite_signed_moment_ambiguity
            formulaFromPremises)
    · apply certifyPremiseAwareStep context .deriveDynamicsResult
        [.dynamicsSetup, .dynamicsCalculation] .dynamicsResult
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.dynamicsSetup, .dynamicsCalculation] premises .dynamicsSetup
          .resonanceDynamicsSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.dynamicsSetup, .dynamicsCalculation] premises
          .dynamicsCalculation .resonanceDynamicsCalculation
            (by simp) (by rfl)
      exact atomClaim context .dynamicsResult
        .establishedResonanceDynamics (by rfl)
        (context.framework
          |>.larmor_and_transition_calculations_establish_resonance_dynamics
            setupFromPremises calculationFromPremises)
  have dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds dynamicsRoute) := by
    change routedArgument.RoutesSemanticallyCertified
      context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact
    certifyRoute context .resonantTransitionDynamics dynamicsRoute
      (by rfl) dependencies stepsSound
        (by decide) (by decide) (by decide)

theorem beam_refocusing_readout_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds readoutRoute))
    (ordered : context.framework.regionsOccurInOrderAt
      context.framework.sourceRegion context.framework.firstDeflectionRegion
        context.framework.resonanceRegion
          context.framework.secondDeflectionRegion
            context.framework.detectorRegion context.framework.liClMolecule
              context.framework.selectedRegime)
    (deflection : context.framework.firstGradientDeflectsByProjectionAt
      context.framework.firstGradientField context.framework.liClMolecule
        context.framework.firstDeflectionRegion
          context.framework.selectedRegime)
    (matched :
      context.framework.oppositeGradientFieldsMatchedForRefocusingAt
        context.framework.firstGradientField
          context.framework.secondGradientField
            context.framework.liClMolecule context.framework.selectedRegime)
    (pathField :
      context.framework.strongPathFieldSuppressesUncontrolledTransitionsAt
        context.framework.homogeneousField context.framework.liClMolecule
          context.framework.selectedRegime)
    (calculation : context.framework.BeamReadoutCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .beamRefocusingReadout := by
  have calculationClaim :=
    atomClaim context .readoutCalculation .beamReadoutCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom readoutRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateReadoutSetup, .supplyReadoutCalculation,
        .stateMolecularBeamForceSetup, .supplyMolecularBeamForceCalculation,
        .deriveMolecularBeamReduction, .deriveReadoutResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .stateReadoutSetup
        [.dynamicsResult] .readoutSetup (by decide)
      intro premises
      have dynamicsFromPremises := atomOfPremise context
        [.dynamicsResult] premises .dynamicsResult
          .establishedResonanceDynamics (by simp) (by rfl)
      exact atomClaim context .readoutSetup .beamReadoutSetup
        (by rfl)
        ⟨dynamicsFromPremises, ordered, deflection, matched, pathField⟩
    · exact certifyPremiseFreeStep context .supplyReadoutCalculation
        .readoutCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .stateMolecularBeamForceSetup
        [.readoutSetup, .readoutCalculation] .forceSetup (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.readoutSetup, .readoutCalculation] premises .readoutSetup .beamReadoutSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.readoutSetup, .readoutCalculation] premises .readoutCalculation .beamReadoutCalculation (by simp) (by rfl)
      exact atomClaim context .forceSetup .molecularBeamForceSetup (by rfl)
        (context.framework.beam_calculation_retains_explicit_molecular_force_and_population_inputs
          setupFromPremises calculationFromPremises).1
    · apply certifyPremiseAwareStep context .supplyMolecularBeamForceCalculation
        [.readoutSetup, .readoutCalculation] .forceCalculation (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.readoutSetup, .readoutCalculation] premises .readoutSetup .beamReadoutSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.readoutSetup, .readoutCalculation] premises .readoutCalculation .beamReadoutCalculation (by simp) (by rfl)
      exact atomClaim context .forceCalculation .molecularBeamForceCalculation (by rfl)
        (context.framework.beam_calculation_retains_explicit_molecular_force_and_population_inputs
          setupFromPremises calculationFromPremises).2
    · apply certifyPremiseAwareStep context .deriveMolecularBeamReduction
        [.readoutSetup, .readoutCalculation, .forceSetup, .forceCalculation] .forceReduction (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.readoutSetup, .readoutCalculation, .forceSetup, .forceCalculation] premises
        .readoutSetup .beamReadoutSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.readoutSetup, .readoutCalculation, .forceSetup, .forceCalculation] premises
        .readoutCalculation .beamReadoutCalculation (by simp) (by rfl)
      have forceSetupFromPremises := atomOfPremise context
        [.readoutSetup, .readoutCalculation, .forceSetup, .forceCalculation] premises
        .forceSetup .molecularBeamForceSetup (by simp) (by rfl)
      have forceCalculationFromPremises := atomOfPremise context
        [.readoutSetup, .readoutCalculation, .forceSetup, .forceCalculation] premises
        .forceCalculation .molecularBeamForceCalculation (by simp) (by rfl)
      exact atomClaim context .forceReduction .establishedMolecularBeamReduction (by rfl)
        (context.framework.molecular_force_and_joint_calculations_establish_the_actual_detector_reduction
          setupFromPremises (calculationFromPremises setupFromPremises).1
          forceSetupFromPremises forceCalculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveReadoutResult
        [.readoutSetup, .readoutCalculation, .forceReduction] .readoutResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.readoutSetup, .readoutCalculation, .forceReduction] premises .readoutSetup
          .beamReadoutSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.readoutSetup, .readoutCalculation, .forceReduction] premises .readoutCalculation
          .beamReadoutCalculation (by simp) (by rfl)
      have reductionFromPremises := atomOfPremise context
        [.readoutSetup, .readoutCalculation, .forceReduction] premises .forceReduction
          .establishedMolecularBeamReduction (by simp) (by rfl)
      have output := context.framework.beam_model_inputs_derive_the_actual_readout_output
        setupFromPremises (calculationFromPremises setupFromPremises)
      rcases output with ⟨unchanged, velocity, localized, projection, failure, lower, indicated, _reduction⟩
      exact atomClaim context .readoutResult
        .establishedBeamResonanceReadout (by rfl)
        ⟨setupFromPremises,
          ⟨unchanged, velocity, localized, projection, failure, lower, indicated, reductionFromPremises⟩,
          calculationFromPremises⟩
  exact
    certifyRoute context .beamRefocusingReadout readoutRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem calibrated_observation_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds observationRoute))
    (operational : context.framework.OperationalMeasurementSetup)
    (aligned : context.framework.apparatusAlignedAt
      context.framework.resonanceApparatus context.framework.selectedRegime)
    (equalWeakening :
      context.framework.equalSeparateWeakeningCriterionSatisfiedAt
        context.framework.firstGradientField
          context.framework.secondGradientField
            context.framework.resonanceApparatus
              context.framework.selectedRegime)
    (baseline : context.framework.baselineRefocusingEstablishedAt
      context.framework.refocusedSignal context.framework.resonanceApparatus
        context.framework.selectedRegime)
    (calculation : context.framework.CalibrationAndObservationCalculation) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .calibratedObservation := by
  have calculationClaim :=
    atomClaim context .observationCalculation
      .calibrationAndObservationCalculation (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom observationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateObservationSetup, .supplyObservationCalculation,
        .deriveObservationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .stateObservationSetup
        [.readoutResult] .observationSetup (by decide)
      intro premises
      have readoutFromPremises := atomOfPremise context
        [.readoutResult] premises .readoutResult
          .establishedBeamResonanceReadout (by simp) (by rfl)
      exact atomClaim context .observationSetup .calibratedObservationSetup
        (by rfl)
        ⟨readoutFromPremises, operational, aligned, equalWeakening,
          baseline⟩
    · exact certifyPremiseFreeStep context .supplyObservationCalculation
        .observationCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .deriveObservationResult
        [.observationSetup, .observationCalculation] .observationResult
          (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.observationSetup, .observationCalculation] premises
          .observationSetup .calibratedObservationSetup
            (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.observationSetup, .observationCalculation] premises
          .observationCalculation .calibrationAndObservationCalculation
            (by simp) (by rfl)
      exact atomClaim context .observationResult
        .establishedCalibratedResonanceObservation (by rfl)
        (context.framework
          |>.aligned_apparatus_and_calibrations_establish_observed_resonances
            setupFromPremises calculationFromPremises)
  exact
    certifyRoute context .calibratedObservation observationRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem isotope_moment_inference_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds momentRoute))
    (li6Confirmation : context.framework.resonanceMinimumObservedAt
      context.framework.li6ConfirmingObservation context.framework.li2Molecule
        context.framework.resonanceMinimumSignal
          context.framework.selectedRegime)
    (li7Confirmation : context.framework.resonanceMinimumObservedAt
      context.framework.li7ConfirmingObservation context.framework.liFMolecule
        context.framework.resonanceMinimumSignal
          context.framework.selectedRegime)
    (f19Confirmation : context.framework.resonanceMinimumObservedAt
      context.framework.f19ConfirmingObservation context.framework.liFMolecule
        context.framework.resonanceMinimumSignal
          context.framework.selectedRegime)
    (li6Ratio : context.framework.observationHasFrequencyFieldRatioAt
      context.framework.li6PrimaryObservation
        context.framework.li6FrequencyFieldRatio
          context.framework.selectedRegime)
    (li7Ratio : context.framework.observationHasFrequencyFieldRatioAt
      context.framework.li7PrimaryObservation
        context.framework.li7FrequencyFieldRatio
          context.framework.selectedRegime)
    (f19Ratio : context.framework.observationHasFrequencyFieldRatioAt
      context.framework.f19PrimaryObservation
        context.framework.f19FrequencyFieldRatio
          context.framework.selectedRegime)
    (calculation : context.framework.NuclearMomentInferenceCalculation)
    (accepted : context.framework.observationAcceptedAt
      context.framework.li7PrimaryObservation context.framework.selectedRegime)
    (formulaAdmissible : context.framework.momentFormulaAdmissibleAt
      context.framework.li7MomentFormula context.framework.selectedRegime)
    (formulaCalculated : context.framework.momentFormulaCalculatedAt
      context.framework.li7MomentFormula
        context.framework.li7PrimaryObservation context.framework.li7Moment
          context.framework.selectedRegime) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .isotopeMomentInference := by
  have calculationClaim :=
    atomClaim context .momentCalculation .nuclearMomentInferenceCalculation
      (by rfl) calculation
  have stepsSound :
      argument.StepsSound context.interpretAtom momentRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMomentSetup, .supplyMomentCalculation,
        .retainNuclearMomentFormula, .deriveMomentResult,
          .stateRepresentationSetup, .deriveRepresentationResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · apply certifyPremiseAwareStep context .stateMomentSetup
        [.observationResult] .momentSetup (by decide)
      intro premises
      have observationFromPremises := atomOfPremise context
        [.observationResult] premises .observationResult
          .establishedCalibratedResonanceObservation (by simp) (by rfl)
      exact atomClaim context .momentSetup .nuclearMomentInferenceSetup
        (by rfl)
        ⟨observationFromPremises, li6Confirmation, li7Confirmation,
          f19Confirmation, li6Ratio, li7Ratio, f19Ratio⟩
    · exact certifyPremiseFreeStep context .supplyMomentCalculation
        .momentCalculation (by decide) calculationClaim
    · apply certifyPremiseAwareStep context .retainNuclearMomentFormula
        [.momentSetup, .momentCalculation] .momentFormula (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.momentSetup, .momentCalculation] premises .momentSetup
          .nuclearMomentInferenceSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.momentSetup, .momentCalculation] premises .momentCalculation
          .nuclearMomentInferenceCalculation (by simp) (by rfl)
      exact atomClaim context .momentFormula .nuclearMomentFormula
        (by rfl)
        (context.framework
          |>.nuclear_moment_inference_calculation_retains_ratio_g_factor_and_moment_formula
            setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .deriveMomentResult
        [.momentSetup, .momentCalculation] .momentResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.momentSetup, .momentCalculation] premises .momentSetup
          .nuclearMomentInferenceSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.momentSetup, .momentCalculation] premises .momentCalculation
          .nuclearMomentInferenceCalculation (by simp) (by rfl)
      exact atomClaim context .momentResult .establishedNuclearMoments
        (by rfl)
        (context.framework
          |>.cross_molecule_resonances_and_known_spins_establish_nuclear_moments
            setupFromPremises calculationFromPremises)
    · apply certifyPremiseAwareStep context .stateRepresentationSetup
        [.momentResult] .representationSetup (by decide)
      intro premises
      have momentsFromPremises := atomOfPremise context
        [.momentResult] premises .momentResult .establishedNuclearMoments
          (by simp) (by rfl)
      exact atomClaim context .representationSetup .li7FormulaSetup
        (by rfl)
        ⟨momentsFromPremises, accepted, formulaAdmissible,
          formulaCalculated⟩
    · apply certifyPremiseAwareStep context .deriveRepresentationResult
        [.representationSetup] .representationResult (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.representationSetup] premises .representationSetup
          .li7FormulaSetup (by simp) (by rfl)
      exact atomClaim context .representationResult
        .establishedLi7MomentRepresentation (by rfl)
        (context.framework
          |>.li7_formula_setup_establishes_representation_and_recorded_estimate
            setupFromPremises)
  exact
    certifyRoute context .isotopeMomentInference momentRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem moment_route_recovers_ratio_g_factor_and_moment_source_formula
    (context : SemanticContext T)
    (setup : context.framework.NuclearMomentInferenceSetup)
    (calculation : context.framework.NuclearMomentInferenceCalculation) :
    context.interpretAtom .nuclearMomentFormula :=
  context.framework
    |>.nuclear_moment_inference_calculation_retains_ratio_g_factor_and_moment_formula
      setup calculation

theorem precision_and_method_scope_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds precisionRoute))
    (molecularSetup : context.framework.MolecularHighFieldSetup)
    (molecularCalculation : context.framework.MolecularInteractionCalculation)
    (precision : context.framework.PrecisionCalculationAssessment)
    (lineShape : context.framework.LineShapeOpenScope)
    (methodScope : context.framework.MethodLimitationScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .precisionAndMethodScope := by
  have reportedClaim :=
    atomClaim context .reportedPrecision .reportedPrecisionAssessment
      (by rfl) ⟨precision.1, precision.2.1, precision.2.2.1, precision.2.2.2.2⟩
  have tentativeClaim :=
    atomClaim context .tentativeShiftAssessment .tentativeLineShiftAssessment
      (by rfl) precision.2.2.2.1
  have lineShapeClaim :=
    atomClaim context .lineShapeScope .lineShapeOpenScope
      (by rfl) lineShape
  have methodClaim :=
    atomClaim context .methodScope .methodLimitationScope
      (by rfl) methodScope
  have molecularSetupClaim := atomClaim context .molecularSetup .molecularHighFieldSetup (by rfl) molecularSetup
  have molecularCalculationClaim := atomClaim context .molecularCalculation .molecularInteractionCalculation (by rfl) molecularCalculation
  have stepsSound :
      argument.StepsSound context.interpretAtom precisionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateMolecularHighFieldSetup, .supplyMolecularInteractionCalculation,
        .deriveMolecularMomentPrecision, .stateReportedPrecision, .stateTentativeShiftAssessment,
        .statePrecisionAssessment, .stateLineShapeScope,
        .stateMethodScope, .derivePrecisionResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateMolecularHighFieldSetup
        .molecularSetup (by decide) molecularSetupClaim
    · exact certifyPremiseFreeStep context .supplyMolecularInteractionCalculation
        .molecularCalculation (by decide) molecularCalculationClaim
    · apply certifyPremiseAwareStep context .deriveMolecularMomentPrecision
        [.molecularSetup, .molecularCalculation] .molecularPrecision (by decide)
      intro premises
      have setupFromPremises := atomOfPremise context
        [.molecularSetup, .molecularCalculation] premises .molecularSetup .molecularHighFieldSetup (by simp) (by rfl)
      have calculationFromPremises := atomOfPremise context
        [.molecularSetup, .molecularCalculation] premises .molecularCalculation .molecularInteractionCalculation (by simp) (by rfl)
      exact atomClaim context .molecularPrecision .establishedMolecularMomentPrecision (by rfl)
        (context.framework.molecular_regime_and_interaction_control_establish_relative_moment_precision
          setupFromPremises calculationFromPremises)
    · exact certifyPremiseFreeStep context .stateReportedPrecision
        .reportedPrecision (by decide) reportedClaim
    · exact certifyPremiseFreeStep context .stateTentativeShiftAssessment
        .tentativeShiftAssessment (by decide) tentativeClaim
    · apply certifyPremiseAwareStep context .statePrecisionAssessment
        [.reportedPrecision, .tentativeShiftAssessment] .precisionAssessment (by decide)
      intro premises
      have reportedFromPremises := atomOfPremise context
        [.reportedPrecision, .tentativeShiftAssessment] premises
          .reportedPrecision .reportedPrecisionAssessment (by simp) (by rfl)
      have tentativeFromPremises := atomOfPremise context
        [.reportedPrecision, .tentativeShiftAssessment] premises
          .tentativeShiftAssessment .tentativeLineShiftAssessment (by simp) (by rfl)
      exact atomClaim context .precisionAssessment .precisionCalculationAssessment (by rfl)
        (context.framework.reported_precision_and_tentative_shift_assemble_assessment
          reportedFromPremises tentativeFromPremises)
    · exact certifyPremiseFreeStep context .stateLineShapeScope
        .lineShapeScope (by decide) lineShapeClaim
    · exact certifyPremiseFreeStep context .stateMethodScope
        .methodScope (by decide) methodClaim
    · apply certifyPremiseAwareStep context .derivePrecisionResult
        [.momentResult, .precisionAssessment, .lineShapeScope, .methodScope, .molecularPrecision]
          .precisionResult (by decide)
      intro premises
      have momentsFromPremises := atomOfPremise context
        [.momentResult, .precisionAssessment, .lineShapeScope, .methodScope, .molecularPrecision]
          premises .momentResult .establishedNuclearMoments
            (by simp) (by rfl)
      have precisionFromPremises := atomOfPremise context
        [.momentResult, .precisionAssessment, .lineShapeScope, .methodScope, .molecularPrecision]
          premises .precisionAssessment .precisionCalculationAssessment
            (by simp) (by rfl)
      have lineShapeFromPremises := atomOfPremise context
        [.momentResult, .precisionAssessment, .lineShapeScope, .methodScope, .molecularPrecision]
          premises .lineShapeScope .lineShapeOpenScope
            (by simp) (by rfl)
      have methodFromPremises := atomOfPremise context
        [.momentResult, .precisionAssessment, .lineShapeScope, .methodScope, .molecularPrecision]
          premises .methodScope .methodLimitationScope
            (by simp) (by rfl)
      have molecularFromPremises := atomOfPremise context
        [.momentResult, .precisionAssessment, .lineShapeScope, .methodScope, .molecularPrecision]
          premises .molecularPrecision .establishedMolecularMomentPrecision (by simp) (by rfl)
      exact atomClaim context .precisionResult .establishedPrecisionScope
        (by rfl)
        (context.framework
          |>.established_moments_and_qualifications_retain_precision_scope
            momentsFromPremises
              ⟨precisionFromPremises, lineShapeFromPremises,
                methodFromPremises, molecularFromPremises⟩)
  exact
    certifyRoute context .precisionAndMethodScope precisionRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem qualified_discussion_route_is_semantically_realized
    (context : SemanticContext T)
    (dependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds discussionRoute))
    (direct : context.framework.DirectHyperfineComparison)
    (alternatives : context.framework.AlternativeInterpretationScope)
    (unresolved : context.framework.UnresolvedComparisonScope)
    (model : context.framework.ModelComparisonScope) :
    routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedDiscussion := by
  have directClaim :=
    atomClaim context .directComparison .directHyperfineComparison
      (by rfl) direct
  have alternativeClaim :=
    atomClaim context .alternativeInterpretation
      .alternativeInterpretationScope (by rfl) alternatives
  have unresolvedClaim :=
    atomClaim context .unresolvedComparison .unresolvedComparisonScope
      (by rfl) unresolved
  have modelClaim :=
    atomClaim context .modelComparison .modelComparisonScope
      (by rfl) model
  have stepsSound :
      argument.StepsSound context.interpretAtom discussionRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateDirectComparison, .stateAlternativeInterpretation,
        .stateUnresolvedComparison, .stateModelComparison,
          .deriveDiscussionResult, .composeCompleteConclusion]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeStep context .stateDirectComparison
        .directComparison (by decide) directClaim
    · exact certifyPremiseFreeStep context .stateAlternativeInterpretation
        .alternativeInterpretation (by decide) alternativeClaim
    · exact certifyPremiseFreeStep context .stateUnresolvedComparison
        .unresolvedComparison (by decide) unresolvedClaim
    · exact certifyPremiseFreeStep context .stateModelComparison
        .modelComparison (by decide) modelClaim
    · apply certifyPremiseAwareStep context .deriveDiscussionResult
        [.precisionResult, .directComparison, .alternativeInterpretation,
          .unresolvedComparison, .modelComparison]
            .discussionResult (by decide)
      intro premises
      have scopeFromPremises := atomOfPremise context
        [.precisionResult, .directComparison, .alternativeInterpretation,
          .unresolvedComparison, .modelComparison] premises
            .precisionResult .establishedPrecisionScope
              (by simp) (by rfl)
      have directFromPremises := atomOfPremise context
        [.precisionResult, .directComparison, .alternativeInterpretation,
          .unresolvedComparison, .modelComparison] premises
            .directComparison .directHyperfineComparison
              (by simp) (by rfl)
      have alternativesFromPremises := atomOfPremise context
        [.precisionResult, .directComparison, .alternativeInterpretation,
          .unresolvedComparison, .modelComparison] premises
            .alternativeInterpretation .alternativeInterpretationScope
              (by simp) (by rfl)
      have unresolvedFromPremises := atomOfPremise context
        [.precisionResult, .directComparison, .alternativeInterpretation,
          .unresolvedComparison, .modelComparison] premises
            .unresolvedComparison .unresolvedComparisonScope
              (by simp) (by rfl)
      have modelFromPremises := atomOfPremise context
        [.precisionResult, .directComparison, .alternativeInterpretation,
          .unresolvedComparison, .modelComparison] premises
            .modelComparison .modelComparisonScope
              (by simp) (by rfl)
      exact atomClaim context .discussionResult
        .establishedQualifiedDiscussion (by rfl)
        (context.framework
          |>.comparison_retains_open_physical_and_error_alternatives
            scopeFromPremises
              ⟨directFromPremises,
                ⟨⟨alternativesFromPremises, unresolvedFromPremises⟩,
                  modelFromPremises⟩⟩)
    · apply certifyPremiseAwareStep context .composeCompleteConclusion
        [.dynamicsResult, .readoutResult, .observationResult,
          .momentResult, .representationResult, .precisionResult,
            .discussionResult]
            .completeConclusion (by decide)
      intro premises
      have dynamicsFromPremises := atomOfPremise context
        [.dynamicsResult, .readoutResult, .observationResult,
          .momentResult, .representationResult, .precisionResult,
            .discussionResult] premises .dynamicsResult
              .establishedResonanceDynamics (by simp) (by rfl)
      have readoutFromPremises := atomOfPremise context
        [.dynamicsResult, .readoutResult, .observationResult,
          .momentResult, .representationResult, .precisionResult,
            .discussionResult] premises .readoutResult
              .establishedBeamResonanceReadout (by simp) (by rfl)
      have observationFromPremises := atomOfPremise context
        [.dynamicsResult, .readoutResult, .observationResult,
          .momentResult, .representationResult, .precisionResult,
            .discussionResult] premises .observationResult
              .establishedCalibratedResonanceObservation
                (by simp) (by rfl)
      have momentsFromPremises := atomOfPremise context
        [.dynamicsResult, .readoutResult, .observationResult,
          .momentResult, .representationResult, .precisionResult,
            .discussionResult] premises .momentResult
              .establishedNuclearMoments (by simp) (by rfl)
      have representationFromPremises := atomOfPremise context
        [.dynamicsResult, .readoutResult, .observationResult,
          .momentResult, .representationResult, .precisionResult,
            .discussionResult] premises .representationResult
              .establishedLi7MomentRepresentation (by simp) (by rfl)
      have scopeFromPremises := atomOfPremise context
        [.dynamicsResult, .readoutResult, .observationResult,
          .momentResult, .representationResult, .precisionResult,
            .discussionResult] premises .precisionResult
              .establishedPrecisionScope (by simp) (by rfl)
      have discussionFromPremises := atomOfPremise context
        [.dynamicsResult, .readoutResult, .observationResult,
          .momentResult, .representationResult, .precisionResult,
            .discussionResult] premises .discussionResult
              .establishedQualifiedDiscussion (by simp) (by rfl)
      exact atomClaim context .completeConclusion .completeRabiConclusion
        (by rfl)
        (context.framework
          |>.all_routes_establish_complete_rabi_conclusion
            dynamicsFromPremises readoutFromPremises
              observationFromPremises momentsFromPremises
                representationFromPremises.1 representationFromPremises.2
                  scopeFromPremises discussionFromPremises)
  exact
    certifyRoute context .qualifiedDiscussion discussionRoute
      (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem all_routes_are_semantically_realizable
    (context : SemanticContext T)
    (dynamicsSetup : context.framework.ResonanceDynamicsSetup)
    (dynamicsCalculation : context.framework.ResonanceDynamicsCalculation)
    (ordered : context.framework.regionsOccurInOrderAt
      context.framework.sourceRegion context.framework.firstDeflectionRegion
        context.framework.resonanceRegion
          context.framework.secondDeflectionRegion
            context.framework.detectorRegion context.framework.liClMolecule
              context.framework.selectedRegime)
    (deflection : context.framework.firstGradientDeflectsByProjectionAt
      context.framework.firstGradientField context.framework.liClMolecule
        context.framework.firstDeflectionRegion
          context.framework.selectedRegime)
    (matched :
      context.framework.oppositeGradientFieldsMatchedForRefocusingAt
        context.framework.firstGradientField
          context.framework.secondGradientField
            context.framework.liClMolecule context.framework.selectedRegime)
    (pathField :
      context.framework.strongPathFieldSuppressesUncontrolledTransitionsAt
        context.framework.homogeneousField context.framework.liClMolecule
          context.framework.selectedRegime)
    (readoutCalculation : context.framework.BeamReadoutCalculation)
    (operational : context.framework.OperationalMeasurementSetup)
    (aligned : context.framework.apparatusAlignedAt
      context.framework.resonanceApparatus context.framework.selectedRegime)
    (equalWeakening :
      context.framework.equalSeparateWeakeningCriterionSatisfiedAt
        context.framework.firstGradientField
          context.framework.secondGradientField
            context.framework.resonanceApparatus
              context.framework.selectedRegime)
    (baseline : context.framework.baselineRefocusingEstablishedAt
      context.framework.refocusedSignal context.framework.resonanceApparatus
        context.framework.selectedRegime)
    (observationCalculation :
      context.framework.CalibrationAndObservationCalculation)
    (li6Confirmation : context.framework.resonanceMinimumObservedAt
      context.framework.li6ConfirmingObservation context.framework.li2Molecule
        context.framework.resonanceMinimumSignal
          context.framework.selectedRegime)
    (li7Confirmation : context.framework.resonanceMinimumObservedAt
      context.framework.li7ConfirmingObservation context.framework.liFMolecule
        context.framework.resonanceMinimumSignal
          context.framework.selectedRegime)
    (f19Confirmation : context.framework.resonanceMinimumObservedAt
      context.framework.f19ConfirmingObservation context.framework.liFMolecule
        context.framework.resonanceMinimumSignal
          context.framework.selectedRegime)
    (li6Ratio : context.framework.observationHasFrequencyFieldRatioAt
      context.framework.li6PrimaryObservation
        context.framework.li6FrequencyFieldRatio
          context.framework.selectedRegime)
    (li7Ratio : context.framework.observationHasFrequencyFieldRatioAt
      context.framework.li7PrimaryObservation
        context.framework.li7FrequencyFieldRatio
          context.framework.selectedRegime)
    (f19Ratio : context.framework.observationHasFrequencyFieldRatioAt
      context.framework.f19PrimaryObservation
        context.framework.f19FrequencyFieldRatio
          context.framework.selectedRegime)
    (momentCalculation : context.framework.NuclearMomentInferenceCalculation)
    (accepted : context.framework.observationAcceptedAt
      context.framework.li7PrimaryObservation context.framework.selectedRegime)
    (formulaAdmissible : context.framework.momentFormulaAdmissibleAt
      context.framework.li7MomentFormula context.framework.selectedRegime)
    (formulaCalculated : context.framework.momentFormulaCalculatedAt
      context.framework.li7MomentFormula
        context.framework.li7PrimaryObservation context.framework.li7Moment
          context.framework.selectedRegime)
    (molecularSetup : context.framework.MolecularHighFieldSetup)
    (molecularCalculation : context.framework.MolecularInteractionCalculation)
    (precision : context.framework.PrecisionCalculationAssessment)
    (lineShape : context.framework.LineShapeOpenScope)
    (methodScope : context.framework.MethodLimitationScope)
    (direct : context.framework.DirectHyperfineComparison)
    (alternatives : context.framework.AlternativeInterpretationScope)
    (unresolved : context.framework.UnresolvedComparisonScope)
    (model : context.framework.ModelComparisonScope) :
    routedArgument.RoutesSemanticallyCertified
      context.interpretAtom routedArgument.routeIds := by
  have dynamicsCertificate :=
    resonant_transition_dynamics_route_is_semantically_realized
      context dynamicsSetup dynamicsCalculation
  have readoutDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds readoutRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.resonantTransitionDynamics]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl
    exact dynamicsCertificate
  have readoutCertificate :=
    beam_refocusing_readout_route_is_semantically_realized context
      readoutDependencies ordered deflection matched pathField
        readoutCalculation
  have observationDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds observationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.beamRefocusingReadout, .resonantTransitionDynamics]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact readoutCertificate
    · exact dynamicsCertificate
  have observationCertificate :=
    calibrated_observation_route_is_semantically_realized context
      observationDependencies operational aligned equalWeakening baseline
        observationCalculation
  have momentDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds momentRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.calibratedObservation, .beamRefocusingReadout,
        .resonantTransitionDynamics]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl
    · exact observationCertificate
    · exact readoutCertificate
    · exact dynamicsCertificate
  have momentCertificate :=
    isotope_moment_inference_route_is_semantically_realized context
      momentDependencies li6Confirmation li7Confirmation f19Confirmation
        li6Ratio li7Ratio f19Ratio momentCalculation accepted
          formulaAdmissible formulaCalculated
  have precisionDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds precisionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.isotopeMomentInference, .calibratedObservation,
        .beamRefocusingReadout, .resonantTransitionDynamics]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl
    · exact momentCertificate
    · exact observationCertificate
    · exact readoutCertificate
    · exact dynamicsCertificate
  have precisionCertificate :=
    precision_and_method_scope_route_is_semantically_realized context
      precisionDependencies molecularSetup molecularCalculation precision lineShape methodScope
  have discussionDependencies :
      routedArgument.RoutesSemanticallyCertified context.interpretAtom
        (routedArgument.routeDependencyIds discussionRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.precisionAndMethodScope, .isotopeMomentInference,
        .calibratedObservation, .beamRefocusingReadout,
          .resonantTransitionDynamics]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact precisionCertificate
    · exact momentCertificate
    · exact observationCertificate
    · exact readoutCertificate
    · exact dynamicsCertificate
  have discussionCertificate :=
    qualified_discussion_route_is_semantically_realized context
      discussionDependencies direct alternatives unresolved model
  change routedArgument.RoutesSemanticallyCertified context.interpretAtom
    [.resonantTransitionDynamics, .beamRefocusingReadout,
      .calibratedObservation, .isotopeMomentInference,
      .precisionAndMethodScope, .qualifiedDiscussion]
  intro routeId routeMem
  simp at routeMem
  rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact dynamicsCertificate
  · exact readoutCertificate
  · exact observationCertificate
  · exact momentCertificate
  · exact precisionCertificate
  · exact discussionCertificate

alias route_semantic_realization_is_exhaustive :=
  all_routes_are_semantically_realizable

theorem readout_atom_retains_the_actual_detector_count_identity
    (context : SemanticContext T)
    (holds : context.interpretAtom .establishedBeamResonanceReadout) :
    let data := context.framework.beamReadoutDataAt
      context.framework.liClMolecule context.framework.selectedRegime
    data.baselineIntensity - data.drivenIntensity =
      ∫ packet, data.rejectedTransitionDensity packet ∂data.sourceMeasure :=
  context.framework.established_readout_has_the_actual_rejected_transition_identity holds

theorem readout_atom_retains_the_actual_baseline_velocity_law
    (context : SemanticContext T)
    (holds : context.interpretAtom .establishedBeamResonanceReadout) :
    (context.framework.beamReadoutDataAt context.framework.liClMolecule context.framework.selectedRegime)
      |>.BaselineVelocityLawPreservedAt :=
  context.framework.established_readout_retains_the_actual_baseline_velocity_law holds

theorem readout_atom_excludes_an_absent_actual_transition
    (context : SemanticContext T)
    (holds : context.interpretAtom .establishedBeamResonanceReadout) :
    ¬(∀ᵐ speed ∂(context.framework.beamReadoutDataAt
        context.framework.liClMolecule context.framework.selectedRegime).sourceMeasure,
      (context.framework.beamReadoutDataAt context.framework.liClMolecule
        context.framework.selectedRegime).PopulatedReorientationAbsentAt speed) :=
  context.framework.established_readout_excludes_an_absent_actual_transition holds

theorem dynamics_atom_retains_the_actual_higher_spin_transition_matrix
    (context : SemanticContext T)
    (holds : context.interpretAtom .establishedResonanceDynamics) :
    context.framework.probabilityValue context.framework.transitionProbability =
        context.framework.li7TransitionProbability context.framework.selectedLi7InitialSublevel
          context.framework.selectedLi7FinalSublevel ∧
      (∀ initial, ∑ final, context.framework.li7TransitionProbability initial final = 1) ∧
        ∀ initial final, 0 ≤ context.framework.li7TransitionProbability initial final ∧
          context.framework.li7TransitionProbability initial final ≤ 1 :=
  context.framework.established_resonance_dynamics_has_the_actual_li7_transition_matrix holds

end SemanticContext

end PhysicsLogic.Papers.Rabi1939
