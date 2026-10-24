import PhysicsLogic.Logic.Route

/-!
# Nordtvedt 1968 Source Map

This auxiliary module records the provenance and logical dependency order of
Nordtvedt's original massive-body equivalence calculation.  Physical
semantics are defined in `PhysicsLogic.Papers.Nordtvedt1968`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Nordtvedt1968

open PhysicsLogic.Logic

inductive Atom where
  | paperScope
  | testElementGeodesicPrinciple
  | massiveBodyQuestionAssessment
  | massiveBodyQuestionOpen
  | operationalRatioSetup
  | generalMetricCalculation
  | metricProbeResult
  | bransDickeCoefficientCalculation
  | equationFortyCoefficientFormula
  | equationFortyFailureBridge
  | bransDickeCoefficientFailure
  | stationaryTwoBodySetup
  | stationaryTwoBodyCalculation
  | stationaryTheoryComparison
  | bransDickeResponseSetup
  | bransDickeFreeFallScope
  | bransDickeBodyResponseCalculation
  | equationThreeResponseFormula
  | bransDickeResponseDifferenceBridge
  | bransDickeExtendedFreeFallViolation
  | gasSphereSetup
  | gasSphereCalculation
  | gasSphereTheoryComparison
  | testElementUnitRatioBridge
  | testTwoBodyFreeFallBridge
  | testSphereFreeFallBridge
  | selectedFreeFallBridge
  | selectedTestMassiveFreeFallAgreement
  | nonstationarySetup
  | nonstationaryCalculation
  | oscillatoryZeroAverage
  | coordinateInterpretationAssessment
  | coordinateInterpretationOpen
deriving DecidableEq, Repr

inductive ClaimId where
  | scope
  | testGeodesic
  | massiveQuestionAssessment
  | massiveQuestion
  | operationalSetup
  | metricCalculation
  | metricProbe
  | bransDickeCalculation
  | equationFortyFormula
  | equationFortyBridge
  | bransDickeFailure
  | twoBodySetup
  | twoBodyCalculation
  | stationaryComparison
  | bransDickeResponseSetup
  | bransDickeFreeFallScope
  | bransDickeResponseCalculation
  | equationThreeFormula
  | bransDickeResponseBridge
  | bransDickeEquivalenceViolation
  | sphereSetup
  | sphereCalculation
  | sphereComparison
  | testUnitRatioBridge
  | testTwoBodyBridge
  | testSphereBridge
  | selectedFreeFallBridge
  | selectedFreeFallAgreement
  | nonstationarySetup
  | nonstationaryCalculation
  | oscillatoryResult
  | coordinateAssessment
  | coordinateScope
deriving DecidableEq, Repr

inductive StepId where
  | stateScope
  | stateTestGeodesic
  | stateMassiveQuestionAssessment
  | deriveMassiveQuestion
  | stateOperationalSetup
  | supplyMetricCalculation
  | deriveMetricProbe
  | supplyBransDickeCalculation
  | stateEquationFortyFormula
  | stateEquationFortyFailureBridge
  | deriveBransDickeFailure
  | stateTwoBodySetup
  | supplyTwoBodyCalculation
  | deriveStationaryComparison
  | stateBransDickeResponseSetup
  | stateBransDickeFreeFallScope
  | supplyBransDickeResponseCalculation
  | stateEquationThreeFormula
  | stateBransDickeResponseBridge
  | deriveBransDickeEquivalenceViolation
  | stateSphereSetup
  | supplySphereCalculation
  | deriveSphereComparison
  | stateTestUnitRatioBridge
  | stateTestTwoBodyFreeFallBridge
  | stateTestSphereFreeFallBridge
  | stateSelectedFreeFallBridge
  | deriveSelectedFreeFallAgreement
  | stateNonstationarySetup
  | supplyNonstationaryCalculation
  | deriveOscillatoryResult
  | stateCoordinateAssessment
  | retainCoordinateScope
deriving DecidableEq, Repr

inductive RouteId where
  | scope
  | metricProbe
  | bransDickeAppendix
  | stationaryTwoBody
  | bransDickeMassiveBodyViolation
  | equilibriumSphere
  | nonstationarySystems
deriving DecidableEq, Repr

inductive RouteKind where
  | testElementVersusMassiveBody
  | operationalMetricExpansion
  | scalarTensorCoefficientEvaluation
  | stationaryBoundSystemCancellation
  | scalarTensorMassiveBodyViolation
  | virialMassiveSphereReduction
  | oscillatoryAccelerationAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "K. Nordtvedt, Jr., Equivalence Principle for Massive Bodies. II. Theory, Physical Review 169, 1017-1025 (1968)"
    locator := locator
    relation := relation }

def journalPage
    (number : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("journal p. " ++ toString number ++ ": " ++ description)
    relation

def pageRange
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper
    ("journal " ++ locator ++ ": " ++ description)
    relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .scope .paperScope .setupPremise
      [journalPage 1017
        "restrict to weak-field geometrical theories and distinguish test elements from massive self-gravitating bodies"],
    paperClaim .testGeodesic .testElementGeodesicPrinciple .setupPremise
      [journalPage 1017
        "assume mass elements follow geodesics of the geometry produced by all other matter"],
    paperClaim .massiveQuestionAssessment
      .massiveBodyQuestionAssessment .setupPremise
      [journalPage 1017
        "leave massive-body universality unestablished by the test-particle geodesic premise"],
    paperClaim .massiveQuestion .massiveBodyQuestionOpen .mainConclusion
      [journalPage 1017
        "test-particle equivalence is immediate, while massive-body equality remains to be calculated"],
    paperClaim .operationalSetup .operationalRatioSetup .setupPremise
      [journalPage 1020
        "calibrate coordinate time at infinity, radius by light travel time, and source mass with a small test particle"],
    paperClaim .metricCalculation .generalMetricCalculation .intermediate
      [pageRange "pp. 1017-1020, eqs. (4)-(20)"
        "general one- and many-source metric expansion and mass-element equation of motion"
        .reconstructedStep],
    paperClaim .metricProbe .metricProbeResult .mainConclusion
      [pageRange "pp. 1017-1020"
        "astronomical massive-body acceleration probes metric combinations not fixed by earlier tests"],
    paperClaim .bransDickeCalculation .bransDickeCoefficientCalculation
      .intermediate
      [pageRange "pp. 1024-1025, Appendix, eqs. (A1)-(A23)"
        "calculate the Brans-Dicke metric coefficients"
        .reconstructedStep],
    paperClaim .equationFortyFormula
      .equationFortyCoefficientFormula .intermediate
      [journalPage 1022
        "retain equations (39a) and (40): the first stationary coefficient combination equals the nonzero Brans-Dicke reciprocal"],
    paperClaim .equationFortyBridge
      .equationFortyFailureBridge .intermediate
      [journalPage 1022
        "identify nonvanishing of the printed equation-(40) combination with failure of the first stationary cancellation condition"
        .reconstructedStep],
    paperClaim .bransDickeFailure .bransDickeCoefficientFailure
      .mainConclusion
      [journalPage 1025
        "the Brans-Dicke coefficients fail the first stationary cancellation condition"],
    paperClaim .twoBodySetup .stationaryTwoBodySetup .setupPremise
      [journalPage 1020
        "two masses in a circular internal orbit placed in a distant external field"],
    paperClaim .twoBodyCalculation .stationaryTwoBodyCalculation .intermediate
      [pageRange "pp. 1020-1022, eqs. (21)-(40)"
        "sum mass-element accelerations and average over the circular orbit"
        .reconstructedStep],
    paperClaim .stationaryComparison .stationaryTheoryComparison
      .mainConclusion
      [journalPage 1022
        "Einstein coefficients cancel to unity while Brans-Dicke predicts anomalous inverse-square acceleration"],
    paperClaim .bransDickeResponseSetup .bransDickeResponseSetup
      .setupPremise
      [journalPage 1017
        "compare a geodesic test particle with a stationary self-gravitating body in one external field"],
    paperClaim .bransDickeFreeFallScope .bransDickeFreeFallScope
      .setupPremise
      [journalPage 1017
        "select distinct test and self-gravitating bodies in one actual external-field trial"],
    paperClaim .bransDickeResponseCalculation
      .bransDickeBodyResponseCalculation .intermediate
      [pageRange "pp. 1017, 1022, eqs. (3), (40)"
        "calculate distinct test-particle and massive-body responses"
        .reconstructedStep],
    paperClaim .equationThreeFormula
      .equationThreeResponseFormula .intermediate
      [pageRange "pp. 1017, 1022, eqs. (3), (40)"
        "retain the componentwise acceleration equals mass-ratio times external-field formula for the unit test response and nonunit Brans-Dicke massive-body response"],
    paperClaim .bransDickeResponseBridge
      .bransDickeResponseDifferenceBridge .intermediate
      [pageRange "pp. 1017, 1022, eqs. (3), (40)"
        "identify acceleration with the mass ratio and map distinct responses to distinct free-fall results"
        .reconstructedStep],
    paperClaim .bransDickeEquivalenceViolation
      .bransDickeExtendedFreeFallViolation .mainConclusion
      [journalPage 1017
        "Brans-Dicke theory does not fulfill the equivalence principle for massive bodies because its mass ratio differs from unity",
       pageRange "pp. 1017, 1022, eqs. (3), (40)"
        "map the witnessed test-particle/massive-body mismatch to failure of the universal and nonvacuous combined free-fall clauses; a separate generic theorem excludes any supplied strong-equivalence completion"
        .reconstructedStep],
    paperClaim .sphereSetup .gasSphereSetup .setupPremise
      [pageRange "pp. 1022-1023"
        "stationary gaseous sphere supported by kinetic pressure in an external field"],
    paperClaim .sphereCalculation .gasSphereCalculation .intermediate
      [pageRange "pp. 1022-1023, eqs. (41)-(47)"
        "directional average and virial-theorem reduction"
        .reconstructedStep],
    paperClaim .sphereComparison .gasSphereTheoryComparison
      .mainConclusion
      [journalPage 1023
        "the sphere mass ratio tests a new metric combination and separates Einstein from Brans-Dicke"],
    paperClaim .testUnitRatioBridge .testElementUnitRatioBridge
      .intermediate
      [pageRange "pp. 1017, 1020"
        "turn the selected test-particle geodesic into the unit-ratio calibration"],
    paperClaim .testTwoBodyBridge .testTwoBodyFreeFallBridge
      .intermediate
      [pageRange "pp. 1017, 1020-1022"
        "interpret the stationary two-body unit ratio as agreement with the selected test-body fall"],
    paperClaim .testSphereBridge .testSphereFreeFallBridge
      .intermediate
      [pageRange "pp. 1017, 1022-1023"
        "interpret the stationary sphere unit ratio as agreement with the selected test-body fall"],
    paperClaim .selectedFreeFallBridge .selectedFreeFallBridge
      .intermediate
      [pageRange "pp. 1017, 1020, 1022-1023"
        "assemble the selected unit-ratio comparisons into the two cross-scope free-fall equalities"],
    paperClaim .selectedFreeFallAgreement
      .selectedTestMassiveFreeFallAgreement .mainConclusion
      [pageRange "pp. 1017, 1020, 1022-1023"
        "compare the stationary Einstein unit-ratio results with the small-test-particle free-fall calibration"],
    paperClaim .nonstationarySetup .nonstationarySetup .setupPremise
      [pageRange "pp. 1023-1024"
        "inclined circular orbit, elliptical orbit, and radially pulsating gaseous sphere"],
    paperClaim .nonstationaryCalculation .nonstationaryCalculation
      .intermediate
      [pageRange "pp. 1023-1024, eqs. (48)-(58)"
        "calculate all three oscillatory anomalous accelerations and their period averages"
        .reconstructedStep],
    paperClaim .oscillatoryResult .oscillatoryZeroAverage .mainConclusion
      [journalPage 1024
        "instantaneous oscillatory terms remain although their period averages vanish"],
    paperClaim .coordinateAssessment .coordinateInterpretationAssessment
      .intermediate
      [journalPage 1024
        "leave coordinate independence and measurability of the oscillatory effects open"],
    paperClaim .coordinateScope .coordinateInterpretationOpen
      .mainConclusion
      [journalPage 1024
        "defer whether the oscillatory effects are measurable or coordinate dependent"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateScope, premises := [], conclusion := .scope,
      inference := .introduce, justification := .controlledApproximation },
    { id := .stateTestGeodesic, premises := [],
      conclusion := .testGeodesic, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateMassiveQuestionAssessment, premises := [],
      conclusion := .massiveQuestionAssessment, inference := .introduce,
      justification := .openObligation },
    { id := .deriveMassiveQuestion,
      premises := [.scope, .testGeodesic, .massiveQuestionAssessment],
      conclusion := .massiveQuestion, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateOperationalSetup, premises := [],
      conclusion := .operationalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyMetricCalculation, premises := [],
      conclusion := .metricCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveMetricProbe,
      premises := [.scope, .operationalSetup, .metricCalculation],
      conclusion := .metricProbe, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .supplyBransDickeCalculation, premises := [],
      conclusion := .bransDickeCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .stateEquationFortyFormula, premises := [],
      conclusion := .equationFortyFormula, inference := .computation,
      justification := .paperDerivation },
    { id := .stateEquationFortyFailureBridge, premises := [],
      conclusion := .equationFortyBridge,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveBransDickeFailure,
      premises := [.metricProbe, .bransDickeCalculation,
        .equationFortyFormula, .equationFortyBridge],
      conclusion := .bransDickeFailure, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateTwoBodySetup, premises := [],
      conclusion := .twoBodySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyTwoBodyCalculation, premises := [],
      conclusion := .twoBodyCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveStationaryComparison,
      premises := [.metricProbe, .bransDickeFailure,
        .twoBodySetup, .twoBodyCalculation],
      conclusion := .stationaryComparison,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateBransDickeResponseSetup, premises := [],
      conclusion := .bransDickeResponseSetup,
      inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateBransDickeFreeFallScope, premises := [],
      conclusion := .bransDickeFreeFallScope,
      inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyBransDickeResponseCalculation, premises := [],
      conclusion := .bransDickeResponseCalculation,
      inference := .computation,
      justification := .paperDerivation },
    { id := .stateEquationThreeFormula, premises := [],
      conclusion := .equationThreeFormula,
      inference := .computation,
      justification := .paperDerivation },
    { id := .stateBransDickeResponseBridge, premises := [],
      conclusion := .bransDickeResponseBridge,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveBransDickeEquivalenceViolation,
      premises := [.metricProbe, .bransDickeFailure,
        .twoBodyCalculation, .bransDickeResponseSetup,
        .bransDickeFreeFallScope, .bransDickeResponseCalculation,
        .equationThreeFormula, .bransDickeResponseBridge],
      conclusion := .bransDickeEquivalenceViolation,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .stateSphereSetup, premises := [],
      conclusion := .sphereSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplySphereCalculation, premises := [],
      conclusion := .sphereCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveSphereComparison,
      premises := [.metricProbe, .bransDickeFailure,
        .twoBodySetup, .twoBodyCalculation, .sphereSetup,
        .sphereCalculation],
      conclusion := .sphereComparison,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateTestUnitRatioBridge, premises := [],
      conclusion := .testUnitRatioBridge,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .stateTestTwoBodyFreeFallBridge, premises := [],
      conclusion := .testTwoBodyBridge,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .stateTestSphereFreeFallBridge, premises := [],
      conclusion := .testSphereBridge,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .stateSelectedFreeFallBridge, premises := [],
      conclusion := .selectedFreeFallBridge,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveSelectedFreeFallAgreement,
      premises := [.scope, .testGeodesic, .stationaryComparison,
        .sphereComparison, .testUnitRatioBridge, .testTwoBodyBridge,
        .testSphereBridge, .selectedFreeFallBridge],
      conclusion := .selectedFreeFallAgreement,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .stateNonstationarySetup, premises := [],
      conclusion := .nonstationarySetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyNonstationaryCalculation, premises := [],
      conclusion := .nonstationaryCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveOscillatoryResult,
      premises := [.scope, .nonstationarySetup,
        .nonstationaryCalculation],
      conclusion := .oscillatoryResult,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateCoordinateAssessment, premises := [],
      conclusion := .coordinateAssessment, inference := .obstruction,
      justification := .openObligation },
    { id := .retainCoordinateScope,
      premises := [.oscillatoryResult, .coordinateAssessment],
      conclusion := .coordinateScope, inference := .obstruction,
      justification := .openObligation }
  ]

def stepSources : StepId -> List SourceRef
  | .stateScope =>
      [journalPage 1017 "state the theory and approximation scope"]
  | .stateTestGeodesic =>
      [journalPage 1019 "treat sufficiently small mass elements as geodesic"]
  | .stateMassiveQuestionAssessment =>
      [journalPage 1017 "leave massive-body universality open"]
  | .deriveMassiveQuestion =>
      [journalPage 1017 "separate test-particle and massive-body equivalence"]
  | .stateOperationalSetup =>
      [journalPage 1020 "define the operational mass-ratio procedure"]
  | .supplyMetricCalculation =>
      [pageRange "pp. 1017-1020" "derive the general metric equation of motion"
        .reconstructedStep]
  | .deriveMetricProbe =>
      [journalPage 1023 "identify previously unmeasured metric combinations"]
  | .supplyBransDickeCalculation =>
      [pageRange "pp. 1024-1025, Appendix"
        "evaluate Brans-Dicke coefficients" .reconstructedStep]
  | .stateEquationFortyFormula =>
      [journalPage 1022
        "retain the value-level equations-(39a)/(40) coefficient relation"]
  | .stateEquationFortyFailureBridge =>
      [journalPage 1022
        "map the nonzero equation-(40) value to failed cancellation A"
        .reconstructedStep]
  | .deriveBransDickeFailure =>
      [journalPage 1025 "evaluate the first cancellation combination"]
  | .stateTwoBodySetup =>
      [journalPage 1020 "select the circular bound system"]
  | .supplyTwoBodyCalculation =>
      [pageRange "pp. 1020-1022" "derive and average the two-body acceleration"
        .reconstructedStep]
  | .deriveStationaryComparison =>
      [journalPage 1022 "compare Einstein and Brans-Dicke stationary results"]
  | .stateBransDickeResponseSetup =>
      [journalPage 1017
        "place the test particle and stationary massive body in the selected external field"]
  | .stateBransDickeFreeFallScope =>
      [journalPage 1017
        "select the actual test-body/massive-body comparison trial"]
  | .supplyBransDickeResponseCalculation =>
      [pageRange "pp. 1017, 1022, eqs. (3), (40)"
        "calculate the distinct test and massive-body responses"
        .reconstructedStep]
  | .stateEquationThreeFormula =>
      [pageRange "pp. 1017, 1022, eqs. (3), (40)"
        "retain the value-level response-to-acceleration equation"]
  | .stateBransDickeResponseBridge =>
      [pageRange "pp. 1017, 1022, eqs. (3), (40)"
        "map the distinct ratios to unequal free-fall results"
        .reconstructedStep]
  | .deriveBransDickeEquivalenceViolation =>
      [journalPage 1017
        "conclude that Brans-Dicke theory does not fulfill massive-body equivalence"]
  | .stateSphereSetup =>
      [journalPage 1022 "select the equilibrium gas sphere"]
  | .supplySphereCalculation =>
      [pageRange "pp. 1022-1023" "apply directional and virial averages"
        .reconstructedStep]
  | .deriveSphereComparison =>
      [journalPage 1023 "interpret the sphere ratio as a theory test"]
  | .stateTestUnitRatioBridge =>
      [pageRange "pp. 1017, 1020"
        "interpret the test geodesic as the unit reference ratio"]
  | .stateTestTwoBodyFreeFallBridge =>
      [pageRange "pp. 1017, 1020-1022"
        "interpret the two-body unit ratio as test-body agreement"]
  | .stateTestSphereFreeFallBridge =>
      [pageRange "pp. 1017, 1022-1023"
        "interpret the sphere unit ratio as test-body agreement"]
  | .stateSelectedFreeFallBridge =>
      [pageRange "pp. 1017, 1020, 1022-1023"
        "assemble the selected cross-scope free-fall equalities"]
  | .deriveSelectedFreeFallAgreement =>
      [pageRange "pp. 1017, 1020, 1022-1023"
        "interpret the test-particle calibration and stationary unit mass ratios as cross-scope free-fall agreement"]
  | .stateNonstationarySetup =>
      [pageRange "pp. 1023-1024"
        "select inclined circular, elliptical, and pulsating systems"]
  | .supplyNonstationaryCalculation =>
      [pageRange "pp. 1023-1024" "calculate oscillatory terms"
        .reconstructedStep]
  | .deriveOscillatoryResult =>
      [journalPage 1024 "retain instantaneous terms with vanishing averages"]
  | .stateCoordinateAssessment =>
      [journalPage 1024 "leave measurability and coordinate dependence open"]
  | .retainCoordinateScope =>
      [journalPage 1024 "defer coordinate-independence and measurability"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def scopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scope, kind := .testElementVersusMassiveBody,
    dependsOn := [],
    steps := [.stateScope, .stateTestGeodesic,
      .stateMassiveQuestionAssessment, .deriveMassiveQuestion],
    outputs := [.scope, .testGeodesic, .massiveQuestionAssessment,
      .massiveQuestion] }

def metricProbeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .metricProbe, kind := .operationalMetricExpansion,
    dependsOn := [.scope],
    steps := [.stateOperationalSetup, .supplyMetricCalculation,
      .deriveMetricProbe],
    outputs := [.operationalSetup, .metricCalculation, .metricProbe] }

def bransDickeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .bransDickeAppendix,
    kind := .scalarTensorCoefficientEvaluation,
    dependsOn := [.metricProbe],
    steps := [.supplyBransDickeCalculation, .stateEquationFortyFormula,
      .stateEquationFortyFailureBridge, .deriveBransDickeFailure],
    outputs := [.bransDickeCalculation, .equationFortyFormula,
      .equationFortyBridge, .bransDickeFailure] }

def stationaryRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .stationaryTwoBody,
    kind := .stationaryBoundSystemCancellation,
    dependsOn := [.scope, .metricProbe, .bransDickeAppendix],
    steps := [.stateTwoBodySetup, .supplyTwoBodyCalculation,
      .deriveStationaryComparison],
    outputs := [.twoBodySetup, .twoBodyCalculation, .stationaryComparison] }

def bransDickeMassiveBodyViolationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .bransDickeMassiveBodyViolation,
    kind := .scalarTensorMassiveBodyViolation,
    dependsOn := [.scope, .stationaryTwoBody],
    steps := [.stateBransDickeResponseSetup,
      .stateBransDickeFreeFallScope,
      .supplyBransDickeResponseCalculation,
      .stateEquationThreeFormula,
      .stateBransDickeResponseBridge,
      .deriveBransDickeEquivalenceViolation],
    outputs := [.bransDickeResponseSetup,
      .bransDickeFreeFallScope, .bransDickeResponseCalculation,
      .equationThreeFormula, .bransDickeResponseBridge,
      .bransDickeEquivalenceViolation] }

def sphereRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .equilibriumSphere, kind := .virialMassiveSphereReduction,
    dependsOn := [.metricProbe, .bransDickeAppendix, .stationaryTwoBody],
    steps := [.stateSphereSetup, .supplySphereCalculation,
      .deriveSphereComparison, .stateTestUnitRatioBridge,
      .stateTestTwoBodyFreeFallBridge, .stateTestSphereFreeFallBridge,
      .stateSelectedFreeFallBridge, .deriveSelectedFreeFallAgreement],
    outputs := [.sphereSetup, .sphereCalculation, .sphereComparison,
      .testUnitRatioBridge, .testTwoBodyBridge, .testSphereBridge,
      .selectedFreeFallBridge,
      .selectedFreeFallAgreement] }

def nonstationaryRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .nonstationarySystems,
    kind := .oscillatoryAccelerationAssessment,
    dependsOn := [.scope],
    steps := [.stateNonstationarySetup, .supplyNonstationaryCalculation,
      .deriveOscillatoryResult, .stateCoordinateAssessment,
      .retainCoordinateScope],
    outputs := [.nonstationarySetup, .nonstationaryCalculation,
      .oscillatoryResult, .coordinateAssessment, .coordinateScope] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [scopeRoute, metricProbeRoute, bransDickeRoute,
    stationaryRoute, bransDickeMassiveBodyViolationRoute,
    sphereRoute, nonstationaryRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Nordtvedt massive-body equivalence calculation (1968)"
    sources :=
      [originalPaper "complete original article, journal pp. 1017-1025"
        .directStatement]
    claims := claims
    steps := steps
    mainConclusion := .bransDickeEquivalenceViolation }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  decide

theorem argument_auditable : argument.auditable = true := by
  decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  decide

theorem routes_have_exact_predecessor_graph :
    scopeRoute.dependsOn = [] ∧
      metricProbeRoute.dependsOn = [.scope] ∧
      bransDickeRoute.dependsOn = [.metricProbe] ∧
      stationaryRoute.dependsOn =
        [.scope, .metricProbe, .bransDickeAppendix] ∧
      bransDickeMassiveBodyViolationRoute.dependsOn =
        [.scope, .stationaryTwoBody] ∧
      sphereRoute.dependsOn =
        [.metricProbe, .bransDickeAppendix, .stationaryTwoBody] ∧
      nonstationaryRoute.dependsOn = [.scope] := by
  native_decide

theorem early_source_contracts_are_premise_free :
    argument.stepRule? .stateTestGeodesic =
        some ([], .testGeodesic) /\
      argument.stepRule? .stateMassiveQuestionAssessment =
        some ([], .massiveQuestionAssessment) /\
      argument.stepRule? .stateOperationalSetup =
        some ([], .operationalSetup) /\
      argument.stepRule? .supplyMetricCalculation =
        some ([], .metricCalculation) /\
      argument.stepRule? .supplyBransDickeCalculation =
        some ([], .bransDickeCalculation) /\
      argument.stepRule? .stateEquationFortyFormula =
        some ([], .equationFortyFormula) /\
      argument.stepRule? .stateEquationFortyFailureBridge =
        some ([], .equationFortyBridge) /\
      argument.stepRule? .stateTwoBodySetup =
        some ([], .twoBodySetup) /\
      argument.stepRule? .supplyTwoBodyCalculation =
        some ([], .twoBodyCalculation) := by
  decide

theorem response_and_sphere_bridges_are_premise_free :
    argument.stepRule? .stateBransDickeResponseSetup =
        some ([], .bransDickeResponseSetup) /\
      argument.stepRule? .stateBransDickeFreeFallScope =
        some ([], .bransDickeFreeFallScope) /\
      argument.stepRule? .supplyBransDickeResponseCalculation =
        some ([], .bransDickeResponseCalculation) /\
      argument.stepRule? .stateEquationThreeFormula =
        some ([], .equationThreeFormula) /\
      argument.stepRule? .stateBransDickeResponseBridge =
        some ([], .bransDickeResponseBridge) /\
      argument.stepRule? .stateSphereSetup =
        some ([], .sphereSetup) /\
      argument.stepRule? .supplySphereCalculation =
        some ([], .sphereCalculation) /\
      argument.stepRule? .stateTestUnitRatioBridge =
        some ([], .testUnitRatioBridge) /\
      argument.stepRule? .stateTestTwoBodyFreeFallBridge =
        some ([], .testTwoBodyBridge) /\
      argument.stepRule? .stateTestSphereFreeFallBridge =
        some ([], .testSphereBridge) /\
      argument.stepRule? .stateSelectedFreeFallBridge =
        some ([], .selectedFreeFallBridge) := by
  decide

theorem nonstationary_source_contracts_are_premise_free :
    argument.stepRule? .stateNonstationarySetup =
        some ([], .nonstationarySetup) /\
      argument.stepRule? .supplyNonstationaryCalculation =
        some ([], .nonstationaryCalculation) /\
      argument.stepRule? .stateCoordinateAssessment =
        some ([], .coordinateAssessment) := by
  decide

theorem result_steps_apply_exact_physical_predecessors :
    argument.stepRule? .deriveMassiveQuestion =
        some ([.scope, .testGeodesic, .massiveQuestionAssessment],
          .massiveQuestion) /\
      argument.stepRule? .deriveMetricProbe =
        some ([.scope, .operationalSetup, .metricCalculation],
          .metricProbe) /\
      argument.stepRule? .deriveBransDickeFailure =
        some ([.metricProbe, .bransDickeCalculation,
          .equationFortyFormula, .equationFortyBridge],
          .bransDickeFailure) /\
      argument.stepRule? .deriveStationaryComparison =
        some ([.metricProbe, .bransDickeFailure, .twoBodySetup,
          .twoBodyCalculation], .stationaryComparison) /\
      argument.stepRule? .deriveBransDickeEquivalenceViolation =
        some ([.metricProbe, .bransDickeFailure, .twoBodyCalculation,
          .bransDickeResponseSetup, .bransDickeFreeFallScope,
          .bransDickeResponseCalculation, .equationThreeFormula,
          .bransDickeResponseBridge],
          .bransDickeEquivalenceViolation) /\
      argument.stepRule? .deriveSphereComparison =
        some ([.metricProbe, .bransDickeFailure, .twoBodySetup,
          .twoBodyCalculation, .sphereSetup, .sphereCalculation],
          .sphereComparison) /\
      argument.stepRule? .deriveSelectedFreeFallAgreement =
        some ([.scope, .testGeodesic, .stationaryComparison,
          .sphereComparison, .testUnitRatioBridge, .testTwoBodyBridge,
          .testSphereBridge, .selectedFreeFallBridge],
          .selectedFreeFallAgreement) /\
      argument.stepRule? .deriveOscillatoryResult =
        some ([.scope, .nonstationarySetup, .nonstationaryCalculation],
          .oscillatoryResult) /\
      argument.stepRule? .retainCoordinateScope =
        some ([.oscillatoryResult, .coordinateAssessment],
          .coordinateScope) := by
  native_decide

theorem nonstationary_route_uses_scope_without_stationary_result :
    nonstationaryRoute.dependsOn = [.scope] := by
  rfl

theorem test_element_scope_retains_physical_principle_status :
    argument.ClaimReliesOnJustification
      .testGeodesic .physicalPrinciple := by
  decide

theorem stationary_comparison_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .stationaryComparison .controlledApproximation := by
  decide

theorem sphere_comparison_retains_virial_approximation :
    argument.ClaimReliesOnJustification
      .sphereComparison .controlledApproximation := by
  decide

theorem coordinate_interpretation_retains_open_obligation :
    argument.ClaimReliesOnJustification
      .coordinateScope .openObligation := by
  decide

end PhysicsLogic.Papers.Nordtvedt1968
