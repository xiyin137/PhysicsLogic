import PhysicsLogic.Papers.PoundRebka1960
import PhysicsLogic.Papers.PoundRebka1960.SourceMap
import PhysicsLogic.Logic.Semantics

/-! # Semantic Coverage for Pound-Rebka 1960 -/

set_option autoImplicit false

namespace PhysicsLogic.Papers.PoundRebka1960

open PhysicsLogic.Logic

structure SemanticContext (T : PoundRebkaTypes) where
  framework : PoundRebkaFramework T

namespace SemanticContext

variable {T : PoundRebkaTypes}

def interpretAtom (context : SemanticContext T) : Atom -> Prop
  | .apparatusSetup => context.framework.ApparatusSetup
  | .sensitivityCalibration => context.framework.SensitivityCalibration
  | .systematicControlPackage => context.framework.SystematicControlPackage
  | .reversalObservation => context.framework.ReversalObservation
  | .offsetDiagnosisCalculation => context.framework.OffsetDiagnosisCalculation
  | .qualifiedOffsetDiagnosis =>
      context.framework.QualifiedOffsetDiagnosis /\
        context.framework.OriginalReversalAverageFormulaAt
  | .stableInherentOffsetAssumption =>
      context.framework.inherentOffsetUnchangedByInversionAt
        context.framework.cobaltIronSource context.framework.ironAbsorber
          context.framework.selectedRegime
  | .gravityIsolationCalculation => context.framework.GravityIsolationCalculation
  | .observedShiftCalculation => context.framework.ObservedShiftCalculation
  | .calibratedObservedShift => context.framework.CalibratedObservedShift
  | .predictedShiftCalculation => context.framework.PredictedShiftCalculation
  | .agreementCalculation => context.framework.AgreementCalculation
  | .reportedTwoWayShiftValues => context.framework.ReportedTwoWayShiftValuesAt
  | .controlledRedshiftAgreement =>
      context.framework.EstablishedControlledRedshiftAgreement
  | .reversalArithmeticFormulaPackage =>
      context.framework.OriginalReversalArithmeticFormulaPackageAt
  | .redshiftInterpretationBridge => context.framework.RedshiftInterpretationBridge
  | .precisionScope =>
      context.framework.substantiallyHigherPrecisionRequiresNewArrangementAt
        context.framework.selectedRegime
  | .qualifiedRedshiftResult => context.framework.EstablishedQualifiedRedshiftResult
  | .evidenceAccessible =>
      context.framework.evidenceAccessibleAt
        context.framework.reportedExperimentEvidence
          context.framework.selectedRegime
  | .evidenceObtained =>
      context.framework.evidenceObtainedAt
        context.framework.reportedExperimentEvidence
          context.framework.selectedRegime
  | .supportBridge => context.framework.QualifiedResultSupportsRedshiftModel
  | .redshiftModelSupport =>
      context.framework.toEvidenceSupportContext.SupportsModel
        context.framework.reportedExperimentEvidence
          context.framework.terrestrialRedshiftModel
            context.framework.selectedRegime

def interpretFormula
    (context : SemanticContext T) (formula : Formula Atom) : Prop :=
  formula.eval context.interpretAtom

def interpretedClaims (context : SemanticContext T) : List (ClaimId × Prop) :=
  claims.map fun claim => (claim.id, context.interpretFormula claim.formula)

theorem every_source_claim_has_semantics (context : SemanticContext T) :
    context.interpretedClaims.length = claims.length := by
  simp [interpretedClaims]

/--
The prediction atom is stronger than a named imported prediction: its selected
semantics retain the physical 74-foot tower and the 148-foot reversal-effective
height difference before the imported Einstein value is used.
-/
theorem predicted_shift_atom_retains_two_way_prediction_geometry
    (context : SemanticContext T)
    (predicted : context.interpretAtom .predictedShiftCalculation) :
    context.framework.TwoWayPredictionGeometryAt := by
  change context.framework.PredictedShiftCalculation at predicted
  exact
    context.framework
      |>.predicted_shift_calculation_retains_two_way_prediction_geometry
        predicted

theorem predicted_shift_atom_retains_einstein_potential_formula
    (context : SemanticContext T)
    (predicted : context.interpretAtom .predictedShiftCalculation) :
    0 < context.framework.localGravityAccelerationFeetPerSecondSquaredAt
          context.framework.terrestrialRedshiftModel
            context.framework.selectedRegime ∧
      0 < context.framework.referenceLightSpeedFeetPerSecondAt
          context.framework.terrestrialRedshiftModel
            context.framework.selectedRegime ∧
        context.framework.gravitationalPotentialDifferenceFeetSquaredPerSecondSquaredAt
            context.framework.terrestrialRedshiftModel
              context.framework.twoWayEffectiveBaseline
                context.framework.selectedRegime =
          context.framework.localGravityAccelerationFeetPerSecondSquaredAt
              context.framework.terrestrialRedshiftModel
                context.framework.selectedRegime *
            context.framework.baselineLengthFeetAt
              context.framework.twoWayEffectiveBaseline ∧
          context.framework.fractionalShiftValueAt
              context.framework.predictedTwoWayShift =
            -(context.framework.gravitationalPotentialDifferenceFeetSquaredPerSecondSquaredAt
                context.framework.terrestrialRedshiftModel
                  context.framework.twoWayEffectiveBaseline
                    context.framework.selectedRegime /
              context.framework.referenceLightSpeedFeetPerSecondAt
                context.framework.terrestrialRedshiftModel
                  context.framework.selectedRegime ^ 2) := by
  change context.framework.PredictedShiftCalculation at predicted
  exact
    context.framework.predicted_shift_calculation_retains_einstein_potential_formula
      predicted

theorem predicted_shift_atom_doubles_one_way_gravitational_potential
    (context : SemanticContext T)
    (predicted : context.interpretAtom .predictedShiftCalculation) :
    context.framework.gravitationalPotentialDifferenceFeetSquaredPerSecondSquaredAt
        context.framework.terrestrialRedshiftModel
          context.framework.twoWayEffectiveBaseline
            context.framework.selectedRegime =
      2 *
        context.framework.gravitationalPotentialDifferenceFeetSquaredPerSecondSquaredAt
          context.framework.terrestrialRedshiftModel
            context.framework.towerBaseline
              context.framework.selectedRegime := by
  change context.framework.PredictedShiftCalculation at predicted
  exact
    context.framework.reversal_effective_baseline_doubles_gravitational_potential
      predicted

theorem predicted_shift_atom_has_negative_redshift_sign
    (context : SemanticContext T)
    (predicted : context.interpretAtom .predictedShiftCalculation) :
    context.framework.fractionalShiftValueAt
      context.framework.predictedTwoWayShift < 0 := by
  change context.framework.PredictedShiftCalculation at predicted
  exact
    context.framework.positive_gravity_and_height_imply_negative_two_way_redshift
      predicted

theorem observed_shift_atom_has_actual_counting_records_and_a_sampling_rms
    (context : SemanticContext T) (observed : context.interpretAtom .calibratedObservedShift) :
    context.framework.CalibratedCountingRecordAt context.framework.upwardRecord ∧
      context.framework.CalibratedCountingRecordAt context.framework.downwardRecord ∧
      context.framework.samplingModel.MomentsAt ∧
      context.framework.uncertaintyValueAt context.framework.reportedUncertainty ^ 2 =
        context.framework.samplingModel.variance := by
  change context.framework.CalibratedObservedShift at observed
  have rms := context.framework.the_calibrated_report_retains_rms_as_a_sampling_moment observed
  exact ⟨observed.2.1, observed.2.2.1, rms.1, rms.2.2⟩

theorem controlled_result_atom_retains_the_actual_gravity_reconstruction_residual
    (context : SemanticContext T) (controlled : context.interpretAtom .controlledRedshiftAgreement) :
    context.framework.fractionalShiftValueAt context.framework.measuredTwoWayShift =
      2 * context.framework.physicalOneWayGravityShiftAt context.framework.selectedRegime +
        (context.framework.reversalExperimentAt context.framework.selectedRegime).residual := by
  change context.framework.EstablishedControlledRedshiftAgreement at controlled
  exact (context.framework.controlled_result_retains_calibrated_counts_sampling_rms_and_the_gravity_residual controlled).2.2.2.2

theorem reported_values_atom_does_not_identify_the_displayed_ratio_with_the_exact_quotient
    (context : SemanticContext T) (reported : context.interpretAtom .reportedTwoWayShiftValues) :
    context.framework.agreementRatioValueAt context.framework.agreementRatio ≠
      context.framework.exactMeasuredPredictionRatio context.framework.measuredTwoWayShift context.framework.predictedTwoWayShift := by
  change context.framework.ReportedTwoWayShiftValuesAt at reported
  exact (context.framework.the_printed_ratio_is_not_the_exact_quotient_of_the_printed_shifts reported).2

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
        (routedArgument.routeDependencyClaims route) route.steps).contains = true) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom id :=
  RoutedArgument.routeSemanticallyCertified_of_certified_dependencies
    routedArgument context.interpretAtom id route lookup (by decide)
      dependencies stepsSound derivable noReductio outputs

theorem apparatus_route_is_semantically_realized
    (context : SemanticContext T)
    (setup : context.framework.ApparatusSetup) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .apparatus := by
  have stepsSound : argument.StepsSound context.interpretAtom
      apparatusRoute.steps := by
    change argument.StepsSound context.interpretAtom [.stateApparatus]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    exact certifyPremiseFreeAtomStep context .stateApparatus
      .apparatus .apparatusSetup (by decide) (by rfl) setup
  have dependencies : routedArgument.RoutesSemanticallyCertified
      context.interpretAtom (routedArgument.routeDependencyIds apparatusRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .apparatus apparatusRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem calibration_route_is_semantically_realized
    (context : SemanticContext T)
    (calibration : context.framework.SensitivityCalibration) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .calibration := by
  have stepsSound : argument.StepsSound context.interpretAtom
      calibrationRoute.steps := by
    change argument.StepsSound context.interpretAtom [.stateCalibration]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    exact certifyPremiseFreeAtomStep context .stateCalibration
      .calibration .sensitivityCalibration (by decide) (by rfl)
        calibration
  have dependencies : routedArgument.RoutesSemanticallyCertified
      context.interpretAtom (routedArgument.routeDependencyIds calibrationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .calibration calibrationRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem controls_route_is_semantically_realized
    (context : SemanticContext T)
    (controls : context.framework.SystematicControlPackage) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .controls := by
  have stepsSound : argument.StepsSound context.interpretAtom
      controlsRoute.steps := by
    change argument.StepsSound context.interpretAtom [.stateControls]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    exact certifyPremiseFreeAtomStep context .stateControls
      .controls .systematicControlPackage (by decide) (by rfl) controls
  have dependencies : routedArgument.RoutesSemanticallyCertified
      context.interpretAtom (routedArgument.routeDependencyIds controlsRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .controls controlsRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem reversal_route_is_semantically_realized
    (context : SemanticContext T)
    (observation : context.framework.ReversalObservation) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .reversal := by
  have stepsSound : argument.StepsSound context.interpretAtom
      reversalRoute.steps := by
    change argument.StepsSound context.interpretAtom [.recordReversal]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl
    exact certifyPremiseFreeAtomStep context .recordReversal
      .reversal .reversalObservation (by decide) (by rfl) observation
  have dependencies : routedArgument.RoutesSemanticallyCertified
      context.interpretAtom (routedArgument.routeDependencyIds reversalRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom []
    intro routeId routeMem
    simp at routeMem
  exact certifyRoute context .reversal reversalRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem offset_diagnosis_route_is_semantically_realized
    (context : SemanticContext T)
    (controlsCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .controls)
    (reversalCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .reversal)
    (calculation : context.framework.OffsetDiagnosisCalculation) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .offsetDiagnosis := by
  have stepsSound : argument.StepsSound context.interpretAtom
      offsetDiagnosisRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.supplyOffsetDiagnosisCalculation, .deriveOffsetDiagnosis]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl
    · exact certifyPremiseFreeAtomStep context
        .supplyOffsetDiagnosisCalculation .offsetDiagnosisCalculation
          .offsetDiagnosisCalculation (by decide) (by rfl) calculation
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveOffsetDiagnosis
          [.controls, .reversal, .offsetDiagnosisCalculation]
          .offsetDiagnosis (by decide) (by decide)
      intro premises
      have selectedControls :=
        atomOfPremiseIn context premises .controls
          .systematicControlPackage (by simp) (by rfl)
      have selectedObservation :=
        atomOfPremiseIn context premises .reversal
          .reversalObservation (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .offsetDiagnosisCalculation
          .offsetDiagnosisCalculation (by simp) (by rfl)
      exact atomClaim context .offsetDiagnosis .qualifiedOffsetDiagnosis
        (by rfl)
          (context.framework
            |>.offset_diagnosis_calculation_establishes_diagnosis_and_average_formula
              selectedControls selectedObservation selectedCalculation)
  have dependencies : routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        (routedArgument.routeDependencyIds offsetDiagnosisRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.controls, .reversal]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl
    · exact controlsCertificate
    · exact reversalCertificate
  exact certifyRoute context .offsetDiagnosis offsetDiagnosisRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem controlled_agreement_route_is_semantically_realized
    (context : SemanticContext T)
    (apparatusCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .apparatus)
    (calibrationCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .calibration)
    (controlsCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .controls)
    (reversalCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .reversal)
    (offsetDiagnosisCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .offsetDiagnosis)
    (offsetStable : context.framework.inherentOffsetUnchangedByInversionAt
      context.framework.cobaltIronSource context.framework.ironAbsorber
        context.framework.selectedRegime)
    (isolation : context.framework.GravityIsolationCalculation)
    (observed : context.framework.ObservedShiftCalculation)
    (predicted : context.framework.PredictedShiftCalculation)
    (agreement : context.framework.AgreementCalculation) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .controlledAgreement := by
  have stepsSound : argument.StepsSound context.interpretAtom
      controlledAgreementRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateOffsetAssumption, .supplyIsolationCalculation,
        .supplyObservedCalculation, .deriveObservedShift, .supplyPrediction,
        .supplyAgreementCalculation, .deriveReportedValues,
        .deriveControlledResult, .retainReversalArithmeticFormulaPackage]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateOffsetAssumption
        .offsetAssumption .stableInherentOffsetAssumption
          (by decide) (by rfl) offsetStable
    · exact certifyPremiseFreeAtomStep context .supplyIsolationCalculation
        .isolation .gravityIsolationCalculation
          (by decide) (by rfl) isolation
    · exact certifyPremiseFreeAtomStep context .supplyObservedCalculation
        .observedCalculation .observedShiftCalculation
          (by decide) (by rfl) observed
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveObservedShift
          [.calibration, .controls, .reversal, .observedCalculation]
          .observedShift (by decide) (by decide)
      intro premises
      have selectedCalibration :=
        atomOfPremiseIn context premises .calibration
          .sensitivityCalibration (by simp) (by rfl)
      have selectedControls :=
        atomOfPremiseIn context premises .controls
          .systematicControlPackage (by simp) (by rfl)
      have selectedObservation :=
        atomOfPremiseIn context premises .reversal
          .reversalObservation (by simp) (by rfl)
      have selectedCalculation :=
        atomOfPremiseIn context premises .observedCalculation
          .observedShiftCalculation (by simp) (by rfl)
      exact atomClaim context .observedShift .calibratedObservedShift
        (by rfl)
          (context.framework
            |>.calibration_controls_and_reversal_extract_observed_shift
              selectedCalibration selectedControls selectedObservation
                selectedCalculation)
    · exact certifyPremiseFreeAtomStep context .supplyPrediction
        .predictedShift .predictedShiftCalculation
          (by decide) (by rfl) predicted
    · exact certifyPremiseFreeAtomStep context .supplyAgreementCalculation
        .agreement .agreementCalculation (by decide) (by rfl) agreement
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveReportedValues
          [.observedShift, .predictedShift, .agreement]
          .reportedValues (by decide) (by decide)
      intro premises
      have selectedObserved :=
        atomOfPremiseIn context premises .observedShift
          .calibratedObservedShift (by simp) (by rfl)
      have selectedPredicted :=
        atomOfPremiseIn context premises .predictedShift
          .predictedShiftCalculation (by simp) (by rfl)
      have selectedAgreement :=
        atomOfPremiseIn context premises .agreement
          .agreementCalculation (by simp) (by rfl)
      exact atomClaim context .reportedValues .reportedTwoWayShiftValues
        (by rfl)
          (context.framework
            |>.agreement_calculation_retains_reported_two_way_shift_values
              selectedObserved selectedPredicted selectedAgreement)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveControlledResult
          [.apparatus, .calibration, .controls, .reversal, .offsetDiagnosis,
            .offsetAssumption, .isolation, .observedShift, .predictedShift,
            .agreement, .reportedValues]
          .controlledResult (by decide) (by decide)
      intro premises
      have selectedSetup :=
        atomOfPremiseIn context premises .apparatus
          .apparatusSetup (by simp) (by rfl)
      have selectedCalibration :=
        atomOfPremiseIn context premises .calibration
          .sensitivityCalibration (by simp) (by rfl)
      have selectedControls :=
        atomOfPremiseIn context premises .controls
          .systematicControlPackage (by simp) (by rfl)
      have selectedObservation :=
        atomOfPremiseIn context premises .reversal
          .reversalObservation (by simp) (by rfl)
      have selectedDiagnosis :=
        atomOfPremiseIn context premises .offsetDiagnosis
          .qualifiedOffsetDiagnosis (by simp) (by rfl)
      have selectedOffset :=
        atomOfPremiseIn context premises .offsetAssumption
          .stableInherentOffsetAssumption (by simp) (by rfl)
      have selectedIsolation :=
        atomOfPremiseIn context premises .isolation
          .gravityIsolationCalculation (by simp) (by rfl)
      have selectedObserved :=
        atomOfPremiseIn context premises .observedShift
          .calibratedObservedShift (by simp) (by rfl)
      have selectedPredicted :=
        atomOfPremiseIn context premises .predictedShift
          .predictedShiftCalculation (by simp) (by rfl)
      have selectedAgreement :=
        atomOfPremiseIn context premises .agreement
          .agreementCalculation (by simp) (by rfl)
      have selectedFormula :=
        atomOfPremiseIn context premises .reportedValues
          .reportedTwoWayShiftValues (by simp) (by rfl)
      exact atomClaim context .controlledResult
        .controlledRedshiftAgreement (by rfl)
          (context.framework
            |>.reversal_controls_and_calculations_establish_redshift_agreement
              selectedSetup selectedCalibration selectedControls
                selectedObservation selectedDiagnosis selectedOffset
                  selectedIsolation selectedObserved selectedPredicted
                    selectedAgreement selectedFormula)
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom
          .retainReversalArithmeticFormulaPackage
          [.controlledResult] .reversalArithmetic (by decide) (by decide)
      intro premises
      have selectedControlled :=
        atomOfPremiseIn context premises .controlledResult
          .controlledRedshiftAgreement (by simp) (by rfl)
      exact atomClaim context .reversalArithmetic
        .reversalArithmeticFormulaPackage (by rfl)
          (context.framework
            |>.controlled_result_retains_original_reversal_arithmetic
              selectedControlled)
  have dependencies : routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        [.apparatus, .calibration, .controls, .reversal,
          .offsetDiagnosis] := by
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl
    · exact apparatusCertificate
    · exact calibrationCertificate
    · exact controlsCertificate
    · exact reversalCertificate
    · exact offsetDiagnosisCertificate
  exact certifyRoute context .controlledAgreement
    controlledAgreementRoute (by rfl) dependencies stepsSound
      (by decide) (by decide) (by decide)

theorem qualified_interpretation_route_is_semantically_realized
    (context : SemanticContext T)
    (apparatusCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .apparatus)
    (calibrationCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .calibration)
    (controlsCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .controls)
    (reversalCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .reversal)
    (offsetDiagnosisCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .offsetDiagnosis)
    (controlledCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .controlledAgreement)
    (interpretation : context.framework.RedshiftInterpretationBridge)
    (scope : context.framework.substantiallyHigherPrecisionRequiresNewArrangementAt
      context.framework.selectedRegime) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .qualifiedInterpretation := by
  have stepsSound : argument.StepsSound context.interpretAtom
      qualifiedInterpretationRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateInterpretation, .retainPrecisionScope, .deriveQualifiedResult]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateInterpretation
        .interpretation .redshiftInterpretationBridge
          (by decide) (by rfl) interpretation
    · exact certifyPremiseFreeAtomStep context .retainPrecisionScope
        .scope .precisionScope (by decide) (by rfl) scope
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveQualifiedResult
          [.controlledResult, .interpretation, .scope]
          .qualifiedResult (by decide) (by decide)
      intro premises
      have selectedControlled :=
        atomOfPremiseIn context premises .controlledResult
          .controlledRedshiftAgreement (by simp) (by rfl)
      have selectedInterpretation :=
        atomOfPremiseIn context premises .interpretation
          .redshiftInterpretationBridge (by simp) (by rfl)
      have selectedScope :=
        atomOfPremiseIn context premises .scope
          .precisionScope (by simp) (by rfl)
      exact atomClaim context .qualifiedResult .qualifiedRedshiftResult
        (by rfl)
          (context.framework
            |>.controlled_agreement_and_interpretation_establish_qualified_result
              selectedControlled selectedInterpretation selectedScope)
  have dependencies : routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        (routedArgument.routeDependencyIds qualifiedInterpretationRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.controlledAgreement, .apparatus, .calibration, .controls, .reversal,
        .offsetDiagnosis]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact controlledCertificate
    · exact apparatusCertificate
    · exact calibrationCertificate
    · exact controlsCertificate
    · exact reversalCertificate
    · exact offsetDiagnosisCertificate
  exact certifyRoute context .qualifiedInterpretation
    qualifiedInterpretationRoute (by rfl) dependencies stepsSound
      (by decide) (by decide) (by decide)

theorem evidence_support_route_is_semantically_realized
    (context : SemanticContext T)
    (apparatusCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .apparatus)
    (calibrationCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .calibration)
    (controlsCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .controls)
    (reversalCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .reversal)
    (offsetDiagnosisCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .offsetDiagnosis)
    (controlledCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .controlledAgreement)
    (qualifiedCertificate : routedArgument.RouteSemanticallyCertified
      context.interpretAtom .qualifiedInterpretation)
    (accessible : context.framework.evidenceAccessibleAt
      context.framework.reportedExperimentEvidence
        context.framework.selectedRegime)
    (obtained : context.framework.evidenceObtainedAt
      context.framework.reportedExperimentEvidence
        context.framework.selectedRegime)
    (bridge : context.framework.QualifiedResultSupportsRedshiftModel) :
    routedArgument.RouteSemanticallyCertified context.interpretAtom
      .evidenceSupport := by
  have stepsSound : argument.StepsSound context.interpretAtom
      evidenceSupportRoute.steps := by
    change argument.StepsSound context.interpretAtom
      [.stateAccessibleEvidence, .stateObtainedEvidence,
        .stateSupportBridge, .deriveModelSupport]
    intro stepId stepMem
    simp at stepMem
    rcases stepMem with rfl | rfl | rfl | rfl
    · exact certifyPremiseFreeAtomStep context .stateAccessibleEvidence
        .accessibleEvidence .evidenceAccessible
          (by decide) (by rfl) accessible
    · exact certifyPremiseFreeAtomStep context .stateObtainedEvidence
        .obtainedEvidence .evidenceObtained
          (by decide) (by rfl) obtained
    · exact certifyPremiseFreeAtomStep context .stateSupportBridge
        .supportBridge .supportBridge (by decide) (by rfl) bridge
    · apply PaperArgument.stepSound_of_rule_lookup
        argument context.interpretAtom .deriveModelSupport
          [.qualifiedResult, .accessibleEvidence, .obtainedEvidence,
            .supportBridge]
          .modelSupport (by decide) (by decide)
      intro premises
      have selectedResult :=
        atomOfPremiseIn context premises .qualifiedResult
          .qualifiedRedshiftResult (by simp) (by rfl)
      have selectedAccessible :=
        atomOfPremiseIn context premises .accessibleEvidence
          .evidenceAccessible (by simp) (by rfl)
      have selectedObtained :=
        atomOfPremiseIn context premises .obtainedEvidence
          .evidenceObtained (by simp) (by rfl)
      have selectedBridge :=
        atomOfPremiseIn context premises .supportBridge
          .supportBridge (by simp) (by rfl)
      exact atomClaim context .modelSupport .redshiftModelSupport
        (by rfl)
          (context.framework
            |>.qualified_result_realizes_model_support_only_through_bridge
              selectedResult selectedAccessible selectedObtained
                selectedBridge)
  have dependencies : routedArgument.RoutesSemanticallyCertified
      context.interpretAtom
        (routedArgument.routeDependencyIds evidenceSupportRoute) := by
    change routedArgument.RoutesSemanticallyCertified context.interpretAtom
      [.qualifiedInterpretation, .controlledAgreement, .apparatus,
        .calibration, .controls, .reversal, .offsetDiagnosis]
    intro routeId routeMem
    simp at routeMem
    rcases routeMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact qualifiedCertificate
    · exact controlledCertificate
    · exact apparatusCertificate
    · exact calibrationCertificate
    · exact controlsCertificate
    · exact reversalCertificate
    · exact offsetDiagnosisCertificate
  exact certifyRoute context .evidenceSupport evidenceSupportRoute
    (by rfl) dependencies stepsSound (by decide) (by decide) (by decide)

theorem route_semantic_realization_is_exhaustive
    (context : SemanticContext T)
    (setup : context.framework.ApparatusSetup)
    (calibration : context.framework.SensitivityCalibration)
    (controls : context.framework.SystematicControlPackage)
    (observation : context.framework.ReversalObservation)
    (offsetDiagnosisCalculation : context.framework.OffsetDiagnosisCalculation)
    (offsetStable : context.framework.inherentOffsetUnchangedByInversionAt
      context.framework.cobaltIronSource context.framework.ironAbsorber
        context.framework.selectedRegime)
    (isolation : context.framework.GravityIsolationCalculation)
    (observed : context.framework.ObservedShiftCalculation)
    (predicted : context.framework.PredictedShiftCalculation)
    (agreement : context.framework.AgreementCalculation)
    (interpretation : context.framework.RedshiftInterpretationBridge)
    (scope : context.framework.substantiallyHigherPrecisionRequiresNewArrangementAt
      context.framework.selectedRegime)
    (accessible : context.framework.evidenceAccessibleAt
      context.framework.reportedExperimentEvidence
        context.framework.selectedRegime)
    (obtained : context.framework.evidenceObtainedAt
      context.framework.reportedExperimentEvidence
        context.framework.selectedRegime)
    (supportBridge : context.framework.QualifiedResultSupportsRedshiftModel) :
    forall routeId, routedArgument.RouteSemanticallyCertified
      context.interpretAtom routeId := by
  have apparatusCertificate := apparatus_route_is_semantically_realized
    context setup
  have calibrationCertificate := calibration_route_is_semantically_realized
    context calibration
  have controlsCertificate := controls_route_is_semantically_realized
    context controls
  have reversalCertificate := reversal_route_is_semantically_realized
    context observation
  have offsetDiagnosisCertificate :=
    offset_diagnosis_route_is_semantically_realized context
      controlsCertificate reversalCertificate offsetDiagnosisCalculation
  have controlledCertificate := controlled_agreement_route_is_semantically_realized
    context apparatusCertificate calibrationCertificate controlsCertificate
      reversalCertificate offsetDiagnosisCertificate offsetStable isolation
        observed predicted agreement
  have qualifiedCertificate :=
    qualified_interpretation_route_is_semantically_realized context
      apparatusCertificate calibrationCertificate controlsCertificate
        reversalCertificate offsetDiagnosisCertificate controlledCertificate
          interpretation scope
  have evidenceCertificate := evidence_support_route_is_semantically_realized
    context apparatusCertificate calibrationCertificate controlsCertificate
      reversalCertificate offsetDiagnosisCertificate controlledCertificate
        qualifiedCertificate accessible obtained supportBridge
  intro routeId
  cases routeId with
  | apparatus => exact apparatusCertificate
  | calibration => exact calibrationCertificate
  | controls => exact controlsCertificate
  | reversal => exact reversalCertificate
  | offsetDiagnosis => exact offsetDiagnosisCertificate
  | controlledAgreement => exact controlledCertificate
  | qualifiedInterpretation => exact qualifiedCertificate
  | evidenceSupport => exact evidenceCertificate

end SemanticContext

end PhysicsLogic.Papers.PoundRebka1960
