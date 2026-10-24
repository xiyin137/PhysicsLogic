import PhysicsLogic.Logic.Route

/-! # Pound-Rebka 1960 Source Map -/

set_option autoImplicit false

namespace PhysicsLogic.Papers.PoundRebka1960

open PhysicsLogic.Logic

inductive Atom where
  | apparatusSetup
  | sensitivityCalibration
  | systematicControlPackage
  | reversalObservation
  | offsetDiagnosisCalculation
  | qualifiedOffsetDiagnosis
  | stableInherentOffsetAssumption
  | gravityIsolationCalculation
  | observedShiftCalculation
  | calibratedObservedShift
  | predictedShiftCalculation
  | agreementCalculation
  | reportedTwoWayShiftValues
  | controlledRedshiftAgreement
  | reversalArithmeticFormulaPackage
  | redshiftInterpretationBridge
  | precisionScope
  | qualifiedRedshiftResult
  | evidenceAccessible
  | evidenceObtained
  | supportBridge
  | redshiftModelSupport
deriving DecidableEq, Repr

inductive ClaimId where
  | apparatus
  | calibration
  | controls
  | reversal
  | offsetDiagnosisCalculation
  | offsetDiagnosis
  | offsetAssumption
  | isolation
  | observedCalculation
  | observedShift
  | predictedShift
  | agreement
  | reportedValues
  | controlledResult
  | reversalArithmetic
  | interpretation
  | scope
  | qualifiedResult
  | accessibleEvidence
  | obtainedEvidence
  | supportBridge
  | modelSupport
deriving DecidableEq, Repr

inductive StepId where
  | stateApparatus
  | stateCalibration
  | stateControls
  | recordReversal
  | supplyOffsetDiagnosisCalculation
  | deriveOffsetDiagnosis
  | stateOffsetAssumption
  | supplyIsolationCalculation
  | supplyObservedCalculation
  | deriveObservedShift
  | supplyPrediction
  | supplyAgreementCalculation
  | deriveReportedValues
  | deriveControlledResult
  | retainReversalArithmeticFormulaPackage
  | stateInterpretation
  | retainPrecisionScope
  | deriveQualifiedResult
  | stateAccessibleEvidence
  | stateObtainedEvidence
  | stateSupportBridge
  | deriveModelSupport
deriving DecidableEq, Repr

inductive RouteId where
  | apparatus
  | calibration
  | controls
  | reversal
  | offsetDiagnosis
  | controlledAgreement
  | qualifiedInterpretation
  | evidenceSupport
deriving DecidableEq, Repr

inductive RouteKind where
  | apparatusConstruction
  | dopplerCalibration
  | systematicControl
  | invertedObservation
  | qualifiedOffsetControl
  | redshiftExtraction
  | qualifiedInterpretation
  | epistemicSupport
deriving DecidableEq, Repr

def originalPaper (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "R. V. Pound and G. A. Rebka, Jr., Apparent Weight of Photons, Physical Review Letters 4 (1960) 337-341"
    locator := locator
    relation := relation }

def journalPage
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("Physical Review Letters p. " ++ toString page ++ ": " ++ description)
    relation

def temperaturePaper (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work := "R. V. Pound and G. A. Rebka, Jr., Variation with Temperature of the Energy of Recoil-Free Gamma Rays from Solids, Physical Review Letters 4 (1960) 274-275"
    locator := "Physical Review Letters p. " ++ toString page ++ ": " ++ description
    relation := relation }

def josephsonCompanion (description : String) : SourceRef :=
  { work := "B. D. Josephson, Temperature-Dependent Shift of Gamma Rays Emitted by a Solid, Physical Review Letters 4 (1960) 341-342"
    locator := "pp. 341-342: " ++ description ++ "; separately attributed companion, not cited by the redshift paper"
    relation := .reconstructedStep }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .apparatus .apparatusSetup .setupPremise
      [journalPage 337 "recoil-free Fe-57 source and absorber",
       journalPage 338 "74-foot vertical baseline and detector assembly"],
    paperClaim .calibration .sensitivityCalibration .setupPremise
      [journalPage 339
        "opposite known Doppler shifts calibrate sensitivity and track drift",
       journalPage 338 "quarter-cycle counting gates centered on maximum opposite source velocities",
       temperaturePaper 275
        "the difference and sum of opposite-Doppler count-rate contrasts determine sensitivity and center only in the local small-shift response regime"],
    paperClaim .controls .systematicControlPackage .evidence
      [journalPage 339
        "temperature, monitor, interchange, and distinct close-baseline offset controls",
       journalPage 339 "count-period integrated temperature difference, 0.03 C mean accuracy, and Debye-temperature-420-K specific-heat correction",
       temperaturePaper 274 "second-order Doppler coefficient -nu C_L/(2 M c^2), despite recoil-free emission",
       josephsonCompanion "unchanged phonon numbers, emitter mass loss, and first-order lattice-energy shift; equal sharing and harmonicity are separate inputs"],
    paperClaim .reversal .reversalObservation .evidence
      [journalPage 339
        "distinct source-below and source-above directions and corrected records",
       journalPage 340 "Table I shows only the first four days",
       journalPage 341 "the final reported data were collected over about ten days"],
    paperClaim .offsetDiagnosisCalculation .offsetDiagnosisCalculation
      .intermediate
      [journalPage 339
        "the literal rising/falling average formula diagnoses an offset of other origin and the short-baseline measurement checks it"
        .reconstructedStep],
    paperClaim .offsetDiagnosis .qualifiedOffsetDiagnosis .intermediate
      [journalPage 339
        "the short-baseline offset agrees with the main average, whose value is the literal half-sum of the rising and falling shifts",
       journalPage 339
        "the offset check is explicitly inexact because only about half of each absorber area is involved"],
    paperClaim .offsetAssumption .stableInherentOffsetAssumption .setupPremise
      [journalPage 340
        "the inherent source-absorber frequency difference is assumed unchanged by inversion"],
    paperClaim .isolation .gravityIsolationCalculation .intermediate
      [journalPage 339
        "the literal rising-minus-falling difference isolates gravity, while their half-sum tracks other offsets"
        .reconstructedStep],
    paperClaim .observedCalculation .observedShiftCalculation .setupPremise
      [journalPage 339
        "sensitivity-calibrated and temperature-corrected extraction of the two-way shift"
        .reconstructedStep,
       journalPage 340 "the RMS statistical error includes calibrations treated as representative of their periods",
       temperaturePaper 275 "actual count-rate sum and difference, with an independently needed nonzero calibration denominator"],
    paperClaim .observedShift .calibratedObservedShift .intermediate
      [journalPage 340 "final temperature-corrected two-way shift with RMS statistical uncertainty, not the four-day Table I difference",
       journalPage 340 "reconstruct the repeated nonlinear count/calibration estimator and retain its covariance; RMS is not a deterministic error bound" .reconstructedStep],
    paperClaim .predictedShift .predictedShiftCalculation .intermediate
      [journalPage 337
        "import the weak-field gravitational frequency prediction from the cited Einstein 1911 paper",
       journalPage 338 "the apparatus has a 74-foot vertical baseline",
       journalPage 339 "the reversal gives a two-way baseline of 148 feet",
       journalPage 339
        "the six-inch close-baseline offset check remains a different baseline role",
       journalPage 340
        "Einstein gravitational prediction uses this two-way height difference",
       journalPage 340
        "apply DeltaPhi = g h and fractional shift -DeltaPhi / c^2 to the 148-foot reversal-effective height rather than the 74-foot tower height"
        .reconstructedStep],
    paperClaim .agreement .agreementCalculation .evidence
      [journalPage 340 "final observed estimator -5.13 and RMS 0.51 in 10^-15 units, with predicted -4.92",
       journalPage 341 "the independently printed ratio is 1.05 plus or minus 0.10; it is not an exact quotient identity"],
    paperClaim .reportedValues .reportedTwoWayShiftValues .intermediate
      [journalPage 340
        "temperature-corrected shift is -(5.13 plus or minus 0.51) times 10^-15 and the prediction is -4.92 times 10^-15",
       journalPage 341
        "experimental-to-theoretical ratio is 1.05 plus or minus 0.10"],
    paperClaim .controlledResult .controlledRedshiftAgreement .mainConclusion
      [journalPage 340
        "controlled measured and predicted redshift agreement retaining the reversal average/difference arithmetic"],
    paperClaim .reversalArithmetic .reversalArithmeticFormulaPackage
      .intermediate
      [journalPage 339
        "retain the literal rising/falling half-sum and difference formula package"
        .reconstructedStep],
    paperClaim .interpretation .redshiftInterpretationBridge .intermediate
      [journalPage 337 "interpret the controlled frequency change as the gravitational effect"
        .reconstructedStep],
    paperClaim .scope .precisionScope .intermediate
      [journalPage 341
        "continued counting can reduce uncertainty, but much higher precision needs a larger baseline or narrower gamma ray"],
    paperClaim .qualifiedResult .qualifiedRedshiftResult .mainConclusion
      [journalPage 340 "finite-uncertainty gravitational frequency-shift result"],
    paperClaim .accessibleEvidence .evidenceAccessible .evidence
      [journalPage 340 "retain the reported experiment as accessible evidence"],
    paperClaim .obtainedEvidence .evidenceObtained .evidence
      [journalPage 340 "retain the reported experiment as obtained evidence"],
    paperClaim .supportBridge .supportBridge .intermediate
      [journalPage 340 "interpret agreement as support for the selected redshift model"
        .reconstructedStep],
    paperClaim .modelSupport .redshiftModelSupport .evidence
      [journalPage 340
        "the controlled result supports the terrestrial redshift model, not an exact full theory"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateApparatus, premises := [], conclusion := .apparatus,
      inference := .introduce, justification := .importedResult },
    { id := .stateCalibration, premises := [], conclusion := .calibration,
      inference := .introduce, justification := .importedResult },
    { id := .stateControls, premises := [], conclusion := .controls,
      inference := .evidentialSupport, justification := .importedResult },
    { id := .recordReversal, premises := [], conclusion := .reversal,
      inference := .evidentialSupport, justification := .importedResult },
    { id := .supplyOffsetDiagnosisCalculation,
      premises := [],
      conclusion := .offsetDiagnosisCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveOffsetDiagnosis,
      premises := [.controls, .reversal, .offsetDiagnosisCalculation],
      conclusion := .offsetDiagnosis, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateOffsetAssumption, premises := [],
      conclusion := .offsetAssumption, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyIsolationCalculation,
      premises := [],
      conclusion := .isolation, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyObservedCalculation, premises := [],
      conclusion := .observedCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveObservedShift,
      premises := [.calibration, .controls, .reversal, .observedCalculation],
      conclusion := .observedShift, inference := .computation,
      justification := .paperDerivation },
    { id := .supplyPrediction, premises := [],
      conclusion := .predictedShift, inference := .computation,
      justification := .importedResult },
    { id := .supplyAgreementCalculation,
      premises := [], conclusion := .agreement,
      inference := .evidentialSupport, justification := .importedResult },
    { id := .deriveReportedValues,
      premises := [.observedShift, .predictedShift, .agreement],
      conclusion := .reportedValues, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveControlledResult,
      premises := [.apparatus, .calibration, .controls, .reversal,
        .offsetDiagnosis, .offsetAssumption, .isolation, .observedShift,
        .predictedShift, .agreement, .reportedValues],
      conclusion := .controlledResult,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .retainReversalArithmeticFormulaPackage,
      premises := [.controlledResult], conclusion := .reversalArithmetic,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .stateInterpretation, premises := [],
      conclusion := .interpretation, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .retainPrecisionScope, premises := [],
      conclusion := .scope, inference := .obstruction,
      justification := .authorExpectation },
    { id := .deriveQualifiedResult,
      premises := [.controlledResult, .interpretation, .scope],
      conclusion := .qualifiedResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateAccessibleEvidence, premises := [],
      conclusion := .accessibleEvidence, inference := .evidentialSupport,
      justification := .importedResult },
    { id := .stateObtainedEvidence, premises := [],
      conclusion := .obtainedEvidence, inference := .evidentialSupport,
      justification := .importedResult },
    { id := .stateSupportBridge, premises := [],
      conclusion := .supportBridge, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveModelSupport,
      premises := [.qualifiedResult, .accessibleEvidence, .obtainedEvidence,
        .supportBridge],
      conclusion := .modelSupport, inference := .evidentialSupport,
      justification := .interpretiveInference }
  ]

def stepSources : StepId -> List SourceRef
  | .stateApparatus => [journalPage 337 "prepare source and absorber",
      journalPage 338 "construct the tower apparatus"]
  | .stateCalibration => [journalPage 339 "perform Doppler calibration",
      temperaturePaper 275 "compute gain from opposite-rate differences and keep common offsets in the rate sum" .reconstructedStep]
  | .stateControls => [journalPage 339
      "perform systematic controls with a distinct short baseline",
      temperaturePaper 274 "derive the thermal correction from lattice heat capacity, with a consistent mass/energy convention" .reconstructedStep,
      josephsonCompanion "first-order mass-energy explanation and the harmonic-energy-sharing qualification"]
  | .recordReversal => [journalPage 340
      "record distinct rising and falling source orientations"]
  | .supplyOffsetDiagnosisCalculation =>
      [journalPage 339
        "calculate the reversal average and compare it with the short-baseline offset"
        .reconstructedStep]
  | .deriveOffsetDiagnosis =>
      [journalPage 339 "retain agreement of the offset diagnostics",
       journalPage 339
        "retain the partial-absorber-area qualification"
        .reconstructedStep]
  | .stateOffsetAssumption =>
      [journalPage 340 "state inversion stability assumption"]
  | .supplyIsolationCalculation =>
      [journalPage 339 "form reversal difference" .reconstructedStep,
       journalPage 340 "derive twice the one-way gravity shift plus reconstruction residuals; inversion stability removes only intrinsic offset drift" .reconstructedStep]
  | .supplyObservedCalculation =>
      [journalPage 339
        "supply the calibrated, temperature-corrected extraction calculation"
        .reconstructedStep]
  | .deriveObservedShift =>
      [journalPage 340 "calculate measured two-way shift" .reconstructedStep]
  | .supplyPrediction =>
      [journalPage 338 "retain the 74-foot physical tower baseline",
       journalPage 339
        "retain the 148-foot reversal-effective height difference",
       journalPage 339
        "keep the six-inch offset-control baseline distinct from the prediction baseline",
       journalPage 340
        "calculate Einstein shift for this two-way height difference"
        .reconstructedStep]
  | .supplyAgreementCalculation =>
      [journalPage 340 "supply the final observed shift and RMS statistical uncertainty, not an assumed agreement proposition",
       journalPage 341 "retain the separately printed ratio as report data"]
  | .deriveReportedValues =>
      [journalPage 340 "retain measured shift, uncertainty, and prediction",
       journalPage 341 "retain reported ratio and uncertainty"]
  | .deriveControlledResult =>
      [journalPage 340 "combine controls and calculations" .reconstructedStep,
       journalPage 341 "compare the computed estimator and imported prediction numerically; do not replace RMS by a hard residual bound or the printed ratio by an exact quotient" .reconstructedStep]
  | .retainReversalArithmeticFormulaPackage =>
      [journalPage 339
        "retain the literal reversal average/difference arithmetic package"
        .reconstructedStep]
  | .stateInterpretation =>
      [journalPage 337 "interpret frequency change" .reconstructedStep]
  | .retainPrecisionScope => [journalPage 341 "retain precision limitation"]
  | .deriveQualifiedResult =>
      [journalPage 340 "derive qualified redshift result" .reconstructedStep]
  | .stateAccessibleEvidence =>
      [journalPage 340 "retain experiment accessibility"]
  | .stateObtainedEvidence =>
      [journalPage 340 "retain obtained experiment record"]
  | .stateSupportBridge =>
      [journalPage 340 "interpret agreement as model support" .reconstructedStep]
  | .deriveModelSupport =>
      [journalPage 340 "derive scoped evidence support" .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def apparatusRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .apparatus, kind := .apparatusConstruction, dependsOn := [],
    steps := [.stateApparatus], outputs := [.apparatus] }

def calibrationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .calibration, kind := .dopplerCalibration, dependsOn := [],
    steps := [.stateCalibration], outputs := [.calibration] }

def controlsRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .controls, kind := .systematicControl, dependsOn := [],
    steps := [.stateControls], outputs := [.controls] }

def reversalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .reversal, kind := .invertedObservation, dependsOn := [],
    steps := [.recordReversal], outputs := [.reversal] }

def offsetDiagnosisRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .offsetDiagnosis, kind := .qualifiedOffsetControl,
    dependsOn := [.controls, .reversal],
    steps := [.supplyOffsetDiagnosisCalculation, .deriveOffsetDiagnosis],
    outputs := [.offsetDiagnosis] }

def controlledAgreementRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .controlledAgreement, kind := .redshiftExtraction,
    dependsOn := [.apparatus, .calibration, .controls, .reversal,
      .offsetDiagnosis],
    steps := [.stateOffsetAssumption, .supplyIsolationCalculation,
      .supplyObservedCalculation, .deriveObservedShift, .supplyPrediction,
      .supplyAgreementCalculation, .deriveReportedValues,
      .deriveControlledResult, .retainReversalArithmeticFormulaPackage],
    outputs := [.reversalArithmetic, .controlledResult, .reportedValues] }

def qualifiedInterpretationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .qualifiedInterpretation, kind := .qualifiedInterpretation,
    dependsOn := [.controlledAgreement],
    steps := [.stateInterpretation, .retainPrecisionScope,
      .deriveQualifiedResult], outputs := [.scope, .qualifiedResult] }

def evidenceSupportRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .evidenceSupport, kind := .epistemicSupport,
    dependsOn := [.qualifiedInterpretation],
    steps := [.stateAccessibleEvidence, .stateObtainedEvidence,
      .stateSupportBridge, .deriveModelSupport],
    outputs := [.modelSupport] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [apparatusRoute, calibrationRoute, controlsRoute, reversalRoute,
    offsetDiagnosisRoute, controlledAgreementRoute, qualifiedInterpretationRoute,
    evidenceSupportRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Pound and Rebka's 1960 gravitational-redshift experiment"
    sources := [originalPaper "complete original article, pp. 337-341"
      .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .qualifiedResult }

def routedArgument : RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by rfl
theorem argument_auditable : argument.auditable = true := by rfl
theorem routes_wellFormed : routedArgument.wellFormed = true := by rfl

theorem controlled_agreement_route_exposes_reversal_arithmetic_formula_package :
    controlledAgreementRoute.steps =
        [.stateOffsetAssumption, .supplyIsolationCalculation,
          .supplyObservedCalculation, .deriveObservedShift,
          .supplyPrediction, .supplyAgreementCalculation,
          .deriveReportedValues, .deriveControlledResult,
          .retainReversalArithmeticFormulaPackage] /\
      controlledAgreementRoute.outputs =
        [.reversalArithmetic, .controlledResult, .reportedValues] /\
      argument.stepRule? .retainReversalArithmeticFormulaPackage =
        some ([.controlledResult], .reversalArithmetic) /\
      argument.ClaimReliesOnStep
        .reversalArithmetic .deriveControlledResult := by
  decide

theorem routes_have_exact_predecessor_graph :
    apparatusRoute.dependsOn = [] /\
      calibrationRoute.dependsOn = [] /\
      controlsRoute.dependsOn = [] /\
      reversalRoute.dependsOn = [] /\
      offsetDiagnosisRoute.dependsOn = [.controls, .reversal] /\
      controlledAgreementRoute.dependsOn =
        [.apparatus, .calibration, .controls, .reversal,
          .offsetDiagnosis] /\
      qualifiedInterpretationRoute.dependsOn = [.controlledAgreement] /\
      evidenceSupportRoute.dependsOn = [.qualifiedInterpretation] := by
  decide

theorem early_source_inputs_and_contracts_are_independent_hypotheses :
    argument.stepRule? .stateApparatus = some ([], .apparatus) /\
      argument.stepRule? .stateCalibration = some ([], .calibration) /\
      argument.stepRule? .stateControls = some ([], .controls) /\
      argument.stepRule? .recordReversal = some ([], .reversal) /\
      argument.stepRule? .supplyOffsetDiagnosisCalculation =
        some ([], .offsetDiagnosisCalculation) /\
      argument.stepRule? .stateOffsetAssumption =
        some ([], .offsetAssumption) /\
      argument.stepRule? .supplyIsolationCalculation =
        some ([], .isolation) /\
      argument.stepRule? .supplyObservedCalculation =
        some ([], .observedCalculation) := by
  decide

theorem late_source_inputs_and_contracts_are_independent_hypotheses :
    argument.stepRule? .supplyPrediction =
        some ([], .predictedShift) /\
      argument.stepRule? .supplyAgreementCalculation =
        some ([], .agreement) /\
      argument.stepRule? .stateInterpretation =
        some ([], .interpretation) /\
      argument.stepRule? .retainPrecisionScope = some ([], .scope) /\
      argument.stepRule? .stateAccessibleEvidence =
        some ([], .accessibleEvidence) /\
      argument.stepRule? .stateObtainedEvidence =
        some ([], .obtainedEvidence) /\
      argument.stepRule? .stateSupportBridge =
        some ([], .supportBridge) := by
  decide

theorem result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveOffsetDiagnosis =
        some ([.controls, .reversal, .offsetDiagnosisCalculation],
          .offsetDiagnosis) /\
      argument.stepRule? .deriveObservedShift =
        some ([.calibration, .controls, .reversal, .observedCalculation],
          .observedShift) /\
      argument.stepRule? .deriveReportedValues =
        some ([.observedShift, .predictedShift, .agreement],
          .reportedValues) /\
      argument.stepRule? .deriveControlledResult =
        some ([.apparatus, .calibration, .controls, .reversal,
          .offsetDiagnosis, .offsetAssumption, .isolation, .observedShift,
          .predictedShift, .agreement, .reportedValues], .controlledResult) /\
      argument.stepRule? .retainReversalArithmeticFormulaPackage =
        some ([.controlledResult], .reversalArithmetic) /\
      argument.stepRule? .deriveQualifiedResult =
        some ([.controlledResult, .interpretation, .scope],
          .qualifiedResult) /\
      argument.stepRule? .deriveModelSupport =
        some ([.qualifiedResult, .accessibleEvidence, .obtainedEvidence,
          .supportBridge], .modelSupport) := by
  decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep .offsetDiagnosis .stateControls /\
      argument.ClaimReliesOnStep .offsetDiagnosis .recordReversal /\
      argument.ClaimReliesOnStep .controlledResult .deriveOffsetDiagnosis /\
      argument.ClaimReliesOnStep .controlledResult .deriveObservedShift /\
      argument.ClaimReliesOnStep
        .reversalArithmetic .deriveControlledResult /\
      argument.ClaimReliesOnStep .qualifiedResult .deriveControlledResult /\
      argument.ClaimReliesOnStep .modelSupport .deriveQualifiedResult := by
  decide

theorem prediction_retains_imported_result_status :
    argument.ClaimReliesOnJustification .predictedShift .importedResult := by
  decide

theorem interpretation_retains_explicit_bridge_status :
    argument.ClaimReliesOnJustification
      .qualifiedResult .interpretiveInference := by
  decide

theorem precision_scope_retains_author_expectation :
    argument.ClaimReliesOnJustification .scope .authorExpectation := by
  decide

theorem controlled_result_depends_on_qualified_offset_diagnosis :
    argument.ClaimReliesOnStep
      .controlledResult .deriveOffsetDiagnosis := by
  decide

theorem observed_shift_consumes_calibration_controls_and_reversal :
    argument.stepRule? .deriveObservedShift =
        some ([.calibration, .controls, .reversal, .observedCalculation],
          .observedShift) /\
      argument.ClaimReliesOnStep .observedShift .stateCalibration /\
        argument.ClaimReliesOnStep .observedShift .stateControls /\
          argument.ClaimReliesOnStep .observedShift .recordReversal /\
            argument.ClaimReliesOnStep
              .observedShift .supplyObservedCalculation := by
  decide

theorem controlled_agreement_route_exposes_reported_two_way_shift_values :
    controlledAgreementRoute.outputs =
        [.reversalArithmetic, .controlledResult, .reportedValues] /\
      argument.stepRule? .deriveReportedValues =
        some ([.observedShift, .predictedShift, .agreement],
          .reportedValues) /\
      argument.ClaimReliesOnStep .controlledResult .deriveReportedValues := by
  decide

end PhysicsLogic.Papers.PoundRebka1960
