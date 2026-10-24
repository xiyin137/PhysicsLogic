import PhysicsLogic.Logic.Route

/-!
# Minkowski 1908 Space and Time Source Map

This auxiliary module records the provenance and order of the original
lecture. Physical semantics are defined in `PhysicsLogic.Papers.Minkowski1908`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Minkowski1908

open PhysicsLogic.Logic

inductive Atom where
  | finiteCSetup
  | finiteCGroupCalculation
  | finiteCInvariance
  | finiteCQuadraticFormulaPackage
  | michelsonEvidenceSetup
  | michelsonEvidenceCalculation
  | preferredDirectionNotDetected
  | worldPostulate
  | worldLineKinematicSetup
  | contractionCalculation
  | worldLineKinematics
  | causalGeometrySetup
  | causalProperTimeCalculation
  | causalProperTimeGeometry
  | dynamicsSetup
  | fourDynamicsCalculation
  | fourDimensionalDynamics
  | pointChargeSetup
  | pointChargeCalculation
  | pointChargeElectrodynamics
  | gravityProposal
  | inertialSource
  | gravityCalculation
  | universalGravityNotEstablished
  | qualifiedGravityProposal
  | universalWorldPostulateExpectation
  | futureConfirmationExpectation
  | universalWorldPostulateNotDerived
  | closingInterpretation
  | completePaperConclusions
deriving DecidableEq, Repr

inductive ClaimId where
  | finiteCSetup
  | finiteCGroupCalculation
  | finiteCInvariance
  | finiteCFormula
  | michelsonEvidenceSetup
  | michelsonEvidenceCalculation
  | preferredDirectionNotDetected
  | worldPostulate
  | worldLineKinematicSetup
  | contractionCalculation
  | worldLineKinematics
  | causalGeometrySetup
  | causalProperTimeCalculation
  | causalProperTimeGeometry
  | dynamicsSetup
  | fourDynamicsCalculation
  | fourDimensionalDynamics
  | pointChargeSetup
  | pointChargeCalculation
  | pointChargeElectrodynamics
  | gravityProposal
  | inertialSource
  | gravityCalculation
  | universalGravityNotEstablished
  | qualifiedGravityProposal
  | universalWorldPostulateExpectation
  | futureConfirmationExpectation
  | universalWorldPostulateNotDerived
  | closingInterpretation
  | completePaperConclusions
deriving DecidableEq, Repr

inductive StepId where
  | stateFiniteCSetup
  | calculateFiniteCGroup
  | deriveFiniteCInvariance
  | retainFiniteCQuadraticFormulaPackage
  | stateMichelsonSetup
  | calculateMichelsonEvidence
  | inferPreferredDirectionNotDetected
  | stateWorldPostulate
  | stateWorldLineSetup
  | calculateContraction
  | deriveWorldLineKinematics
  | stateCausalSetup
  | calculateCausalProperTimeGeometry
  | deriveCausalProperTimeGeometry
  | stateDynamicsSetup
  | calculateFourDynamics
  | deriveFourDynamics
  | statePointChargeSetup
  | calculatePointChargeElectrodynamics
  | derivePointChargeElectrodynamics
  | stateGravityProposal
  | stateInertialSource
  | calculateGravityApproximation
  | retainUniversalGravityLimitation
  | deriveQualifiedGravityProposal
  | stateUniversalExpectation
  | stateFutureConfirmationExpectation
  | retainWorldPostulateDerivationLimitation
  | composeClosingInterpretation
  | assembleCompletePaper
deriving DecidableEq, Repr

inductive RouteId where
  | finiteCInvariance
  | michelsonEvidence
  | worldLineKinematics
  | causalProperTimeGeometry
  | fourDimensionalDynamics
  | pointChargeElectrodynamics
  | qualifiedGravityProposal
  | closingInterpretation
  | completePaper
deriving DecidableEq, Repr

inductive RouteKind where
  | hyperboloidTransformationGroup
  | experimentalMotivation
  | worldPostulateAndContraction
  | lightConeAndProperTimeGeometry
  | fourForceMechanics
  | retardedPointChargeGeometry
  | qualifiedChargeMassAnalogy
  | authorExpectation
  | completeAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator : String) (relation : SourceRelation) : SourceRef :=
  { work :=
      "H. Minkowski, Raum und Zeit, lecture delivered 21 September 1908, Teubner separate print from Jahresbericht der Deutschen Mathematiker-Vereinigung 18 (1909)"
    locator := locator
    relation := relation }

def printPages
    (pages description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("separate-print pp. " ++ pages ++ ": " ++ description) relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (source : SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := [source] }

def paperStep
    (id : StepId) (premises : List ClaimId) (conclusion : ClaimId)
    (inference : InferenceKind) (justification : JustificationStatus)
    (source : SourceRef) : ArgumentStep StepId ClaimId :=
  { id := id, premises := premises, conclusion := conclusion,
    inference := inference, justification := justification,
    sources := [source] }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .finiteCSetup .finiteCSetup .setupPremise
      (printPages "1-5, section I"
        "distinct changeable reference systems, worldpoints, worldlines, finite-c transformation group, and light speed"),
    paperClaim .finiteCGroupCalculation .finiteCGroupCalculation .intermediate
      (printPages "3-5, section I"
        "positive c, upper-sheet quadratic equation, reconstructed gamma^2(1-beta^2)=1, x'=gamma(x-beta c t), t'=gamma(t-beta x/c), invariant future light ray, and c-to-infinity group limit"
        .reconstructedStep),
    paperClaim .finiteCInvariance .finiteCInvariance .mainConclusion
      (printPages "4-5, section I"
        "retained quadratic-form package, law invariance, frame underdetermination, and multiple projections"),
    paperClaim .finiteCFormula .finiteCQuadraticFormulaPackage .intermediate
      (printPages "3-5, section I"
        "retain the printed positive-c upper-hyperboloid and preserved quadratic-form package"),
    paperClaim .michelsonEvidenceSetup .michelsonEvidenceSetup .setupPremise
      (printPages "6-7, section II"
        "rigid-body preferred-direction test and Michelson null result"),
    paperClaim .michelsonEvidenceCalculation .michelsonEvidenceCalculation
      .intermediate
      (printPages "6-7, section II"
        "experimental preferred-direction inference" .reconstructedStep),
    paperClaim .preferredDirectionNotDetected .preferredDirectionNotDetected
      .evidence
      (printPages "6-7, section II"
        "no orientation-dependent preferred time direction was detected"),
    paperClaim .worldPostulate .worldPostulate .setupPremise
      (printPages "7-8, section II"
        "four-dimensional world postulate and equal status of inertial times"),
    paperClaim .worldLineKinematicSetup .worldLineKinematicSetup .setupPremise
      (printPages "5-8, section II"
        "timelike material worldline, local rest frame, and equal rest rods"),
    paperClaim .contractionCalculation .contractionCalculation .intermediate
      (printPages "6-7, section II"
        "world-strip length contraction calculation with reciprocal L'=L/gamma for both equal rest rods"
        .reconstructedStep),
    paperClaim .worldLineKinematics .worldLineKinematics .mainConclusion
      (printPages "5-8, section II"
        "speed bound, reciprocal contraction, and frame-relative projection"),
    paperClaim .causalGeometrySetup .causalGeometrySetup .setupPremise
      (printPages "8-10, section III"
        "past and future cones, selected light exchange, timelike and spacelike vectors"),
    paperClaim .causalProperTimeCalculation .causalProperTimeCalculation
      .intermediate
      (printPages "8-10, section III"
        "timelike/null/spacelike signs, d tau^2=dt^2-dx^2/c^2, c^2 u_t^2-u_x^2=c^2, c^2 u_t a_t-u_x a_x=0, and reversed spacelike frame order"
        .reconstructedStep),
    paperClaim .causalProperTimeGeometry .causalProperTimeGeometry
      .mainConclusion
      (printPages "8-10, section III"
        "an actual light exchange remains causally reachable, an actual outside-cone pair witnesses spacelike signal exclusion, and the invariant-order, proper-time, and orthogonal-acceleration conclusions follow"),
    paperClaim .dynamicsSetup .dynamicsSetup .setupPremise
      (printPages "10-11, section IV"
        "constant point mass and motive-force vector"),
    paperClaim .fourDynamicsCalculation .fourDynamicsCalculation .intermediate
      (printPages "10-11, section IV"
        "four-momentum p=m u, four-force f=m a orthogonal to u, temporal energy E=c^2 p_t, and Newtonian-limit calculation"
        .reconstructedStep),
    paperClaim .fourDimensionalDynamics .fourDimensionalDynamics
      .mainConclusion
      (printPages "10-11, section IV"
        "four-dimensional equation of motion and energy conservation"),
    paperClaim .pointChargeSetup .pointChargeSetup .setupPremise
      (printPages "11-13, section V"
        "source and test point-charge worldlines"),
    paperClaim .pointChargeCalculation .pointChargeCalculation .intermediate
      (printPages "11-13, section V"
        "unique past-cone null intersection, selected scalar potential phi=e/r, frame-relative field, and point-charge four-force calculation"
        .reconstructedStep),
    paperClaim .pointChargeElectrodynamics .pointChargeElectrodynamics
      .mainConclusion
      (printPages "11-13, section V"
        "Lienard-Wiechert geometry, frame-relative electric-magnetic split, and point-charge force"),
    paperClaim .gravityProposal .gravityProposal .setupPremise
      (printPages "13-14, section V"
        "propose replacing charge product by mass product in the four-force"),
    paperClaim .inertialSource .inertialSource .setupPremise
      (printPages "13-14, section V" "source mass has zero acceleration"),
    paperClaim .gravityCalculation .gravityCalculation .intermediate
      (printPages "13-14, section V"
        "replace the charge product e_1 e_2 by m_1 m_2, check one order-1/c-squared correction and proper-time Kepler approximation without universal gravity"
        .reconstructedStep),
    paperClaim .universalGravityNotEstablished .universalGravityNotEstablished
      .setupPremise
      (printPages "13-14, section V"
        "the attraction law is proposed and checked only in a special approximation"),
    paperClaim .qualifiedGravityProposal .qualifiedGravityProposal
      .mainConclusion
      (printPages "13-14, section V"
        "qualified Keplerian and observational adequacy of the proposal"),
    paperClaim .universalWorldPostulateExpectation
      .universalWorldPostulateExpectation .setupPremise
      (printPages "14, section V"
        "author expects the world postulate to hold without exception"),
    paperClaim .futureConfirmationExpectation .futureConfirmationExpectation
      .setupPremise
      (printPages "14, section V"
        "author expects future mathematical consequences to yield experimental confirmations"),
    paperClaim .universalWorldPostulateNotDerived
      .universalWorldPostulateNotDerived .setupPremise
      (printPages "14, section V"
        "universal validity is an expectation rather than a derivation"
        .reconstructedStep),
    paperClaim .closingInterpretation .closingInterpretation .intermediate
      (printPages "14, section V"
        "qualified closing interpretation" .reconstructedStep),
    paperClaim .completePaperConclusions .completePaperConclusions
      .mainConclusion
      (printPages "1-14, sections I-V"
        "complete ordered argument" .reconstructedStep)
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    paperStep .stateFiniteCSetup [] .finiteCSetup .introduce
      .physicalPrinciple
      (printPages "1-5, section I" "state finite-c group setup"),
    paperStep .calculateFiniteCGroup [] .finiteCGroupCalculation
      .computation .deferredCalculation
      (printPages "3-5, section I" "calculate group invariants and limit"),
    paperStep .deriveFiniteCInvariance
      [.finiteCSetup, .finiteCGroupCalculation]
      .finiteCInvariance .logicalComposition .paperDerivation
      (printPages "4-5, section I" "establish finite-c inertial reexpression"),
    paperStep .retainFiniteCQuadraticFormulaPackage
      [.finiteCInvariance]
      .finiteCFormula .logicalComposition .paperDerivation
      (printPages "3-5, section I"
        "retain the printed finite-c quadratic formula package"
        .reconstructedStep),
    paperStep .stateMichelsonSetup [] .michelsonEvidenceSetup .introduce
      .importedResult
      (printPages "6-7, section II" "state Michelson evidence setup"),
    paperStep .calculateMichelsonEvidence []
      .michelsonEvidenceCalculation .computation .deferredCalculation
      (printPages "6-7, section II" "connect orientation test to null result"),
    paperStep .inferPreferredDirectionNotDetected
      [.michelsonEvidenceSetup, .michelsonEvidenceCalculation]
      .preferredDirectionNotDetected .evidentialSupport .interpretiveInference
      (printPages "6-7, section II" "infer empirical non-detection"),
    paperStep .stateWorldPostulate [] .worldPostulate .introduce
      .physicalPrinciple
      (printPages "7-8, section II" "state the world postulate"),
    paperStep .stateWorldLineSetup [] .worldLineKinematicSetup .introduce
      .physicalPrinciple
      (printPages "5-8, section II" "state material-worldline setup"),
    paperStep .calculateContraction [] .contractionCalculation .introduce
      .deferredCalculation
      (printPages "6-7, section II" "calculate reciprocal contraction"),
    paperStep .deriveWorldLineKinematics
      [.finiteCInvariance, .worldPostulate, .worldLineKinematicSetup,
        .contractionCalculation]
      .worldLineKinematics .logicalComposition .paperDerivation
      (printPages "5-8, section II" "establish frame-relative kinematics"),
    paperStep .stateCausalSetup [] .causalGeometrySetup .introduce .definition
      (printPages "8-10, section III" "define causal geometry setup"),
    paperStep .calculateCausalProperTimeGeometry []
      .causalProperTimeCalculation .introduce .deferredCalculation
      (printPages "8-10, section III" "calculate proper-time geometry"),
    paperStep .deriveCausalProperTimeGeometry
      [.worldLineKinematics, .causalGeometrySetup,
        .causalProperTimeCalculation]
      .causalProperTimeGeometry .logicalComposition .paperDerivation
      (printPages "8-10, section III"
        "establish light-cone signal exclusion and the causal proper-time result"),
    paperStep .stateDynamicsSetup [] .dynamicsSetup .introduce
      .physicalPrinciple
      (printPages "10-11, section IV" "state point-mechanics setup"),
    paperStep .calculateFourDynamics [] .fourDynamicsCalculation .introduce
      .deferredCalculation
      (printPages "10-11, section IV" "calculate four-dimensional dynamics"),
    paperStep .deriveFourDynamics
      [.causalProperTimeGeometry, .dynamicsSetup, .fourDynamicsCalculation]
      .fourDimensionalDynamics .logicalComposition .paperDerivation
      (printPages "10-11, section IV" "establish four-force mechanics"),
    paperStep .statePointChargeSetup [] .pointChargeSetup .introduce
      .physicalPrinciple
      (printPages "11-13, section V" "state point-charge worldlines"),
    paperStep .calculatePointChargeElectrodynamics [] .pointChargeCalculation
      .introduce .importedResult
      (printPages "11-13, section V" "supply point-charge calculation"),
    paperStep .derivePointChargeElectrodynamics
      [.causalProperTimeGeometry, .pointChargeSetup, .pointChargeCalculation]
      .pointChargeElectrodynamics .logicalComposition .paperDerivation
      (printPages "11-13, section V" "establish point-charge result"),
    paperStep .stateGravityProposal [] .gravityProposal .introduce
      .authorExpectation
      (printPages "13-14, section V" "state charge-mass analogy proposal"),
    paperStep .stateInertialSource [] .inertialSource .introduce
      .controlledApproximation
      (printPages "13-14, section V" "specialize to inertial source"),
    paperStep .calculateGravityApproximation [] .gravityCalculation .introduce
      .controlledApproximation
      (printPages "13-14, section V" "calculate proper-time Kepler limit"),
    paperStep .retainUniversalGravityLimitation []
      .universalGravityNotEstablished .introduce .openObligation
      (printPages "13-14, section V" "retain proposal's limited status"),
    paperStep .deriveQualifiedGravityProposal
      [.pointChargeElectrodynamics, .gravityProposal, .inertialSource,
        .gravityCalculation, .universalGravityNotEstablished]
      .qualifiedGravityProposal .approximation .paperDerivation
      (printPages "13-14, section V" "derive only qualified support"),
    paperStep .stateUniversalExpectation [] .universalWorldPostulateExpectation
      .introduce .authorExpectation
      (printPages "14, section V" "state expectation of universal validity"),
    paperStep .stateFutureConfirmationExpectation []
      .futureConfirmationExpectation .introduce .authorExpectation
      (printPages "14, section V" "state expectation of future confirmation"),
    paperStep .retainWorldPostulateDerivationLimitation []
      .universalWorldPostulateNotDerived .introduce .openObligation
      (printPages "14, section V" "retain absence of universal derivation"
        .reconstructedStep),
    paperStep .composeClosingInterpretation
      [.universalWorldPostulateExpectation, .futureConfirmationExpectation,
        .universalWorldPostulateNotDerived]
      .closingInterpretation .logicalComposition .interpretiveInference
      (printPages "14, section V" "compose qualified closing interpretation"),
    paperStep .assembleCompletePaper
      [.finiteCInvariance, .preferredDirectionNotDetected,
        .worldLineKinematics, .causalProperTimeGeometry,
        .fourDimensionalDynamics, .pointChargeElectrodynamics,
        .qualifiedGravityProposal, .closingInterpretation]
      .completePaperConclusions .logicalComposition .logicalRule
      (printPages "1-14" "assemble all routes" .reconstructedStep)
  ]

def finiteCRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .finiteCInvariance, kind := .hyperboloidTransformationGroup,
    dependsOn := [],
    steps := [.stateFiniteCSetup, .calculateFiniteCGroup,
      .deriveFiniteCInvariance, .retainFiniteCQuadraticFormulaPackage],
    outputs := [.finiteCFormula, .finiteCInvariance] }

def michelsonRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .michelsonEvidence, kind := .experimentalMotivation,
    dependsOn := [],
    steps := [.stateMichelsonSetup, .calculateMichelsonEvidence,
      .inferPreferredDirectionNotDetected],
    outputs := [.preferredDirectionNotDetected] }

def worldLineRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .worldLineKinematics, kind := .worldPostulateAndContraction,
    dependsOn := [.finiteCInvariance],
    steps := [.stateWorldPostulate, .stateWorldLineSetup,
      .calculateContraction, .deriveWorldLineKinematics],
    outputs := [.worldLineKinematics] }

def causalRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .causalProperTimeGeometry, kind := .lightConeAndProperTimeGeometry,
    dependsOn := [.worldLineKinematics],
    steps := [.stateCausalSetup, .calculateCausalProperTimeGeometry,
      .deriveCausalProperTimeGeometry],
    outputs := [.causalProperTimeGeometry] }

def dynamicsRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .fourDimensionalDynamics, kind := .fourForceMechanics,
    dependsOn := [.causalProperTimeGeometry],
    steps := [.stateDynamicsSetup, .calculateFourDynamics,
      .deriveFourDynamics],
    outputs := [.fourDimensionalDynamics] }

def pointChargeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .pointChargeElectrodynamics, kind := .retardedPointChargeGeometry,
    dependsOn := [.causalProperTimeGeometry],
    steps := [.statePointChargeSetup, .calculatePointChargeElectrodynamics,
      .derivePointChargeElectrodynamics],
    outputs := [.pointChargeElectrodynamics] }

def gravityRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .qualifiedGravityProposal, kind := .qualifiedChargeMassAnalogy,
    dependsOn := [.pointChargeElectrodynamics],
    steps := [.stateGravityProposal, .stateInertialSource,
      .calculateGravityApproximation, .retainUniversalGravityLimitation,
      .deriveQualifiedGravityProposal],
    outputs := [.qualifiedGravityProposal] }

def closingRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .closingInterpretation, kind := .authorExpectation,
    dependsOn := [],
    steps := [.stateUniversalExpectation, .stateFutureConfirmationExpectation,
      .retainWorldPostulateDerivationLimitation,
      .composeClosingInterpretation],
    outputs := [.closingInterpretation] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completePaper, kind := .completeAssessment,
    dependsOn := [.finiteCInvariance, .michelsonEvidence,
      .worldLineKinematics, .causalProperTimeGeometry,
      .fourDimensionalDynamics, .pointChargeElectrodynamics,
      .qualifiedGravityProposal, .closingInterpretation],
    steps := [.assembleCompletePaper],
    outputs := [.completePaperConclusions] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [finiteCRoute, michelsonRoute, worldLineRoute, causalRoute, dynamicsRoute,
    pointChargeRoute, gravityRoute, closingRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Minkowski 1908: Raum und Zeit",
    sources := [printPages "1-14" "original lecture text"],
    claims := claims, steps := rawSteps,
    mainConclusion := .completePaperConclusions }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by decide

theorem argument_auditable : argument.auditable = true := by decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by decide

theorem finite_c_route_exposes_printed_quadratic_formula_package :
    finiteCRoute.steps =
        [.stateFiniteCSetup, .calculateFiniteCGroup,
          .deriveFiniteCInvariance, .retainFiniteCQuadraticFormulaPackage] /\
      finiteCRoute.outputs = [.finiteCFormula, .finiteCInvariance] /\
      argument.stepRule? .retainFiniteCQuadraticFormulaPackage =
        some ([.finiteCInvariance], .finiteCFormula) /\
      argument.ClaimReliesOnStep
        .finiteCFormula .deriveFiniteCInvariance := by
  decide

theorem routes_have_exact_predecessor_graph :
    finiteCRoute.dependsOn = [] /\
      michelsonRoute.dependsOn = [] /\
      worldLineRoute.dependsOn = [.finiteCInvariance] /\
      causalRoute.dependsOn = [.worldLineKinematics] /\
      dynamicsRoute.dependsOn = [.causalProperTimeGeometry] /\
      pointChargeRoute.dependsOn = [.causalProperTimeGeometry] /\
      gravityRoute.dependsOn = [.pointChargeElectrodynamics] /\
      closingRoute.dependsOn = [] /\
      completeRoute.dependsOn =
        [.finiteCInvariance, .michelsonEvidence,
          .worldLineKinematics, .causalProperTimeGeometry,
          .fourDimensionalDynamics, .pointChargeElectrodynamics,
          .qualifiedGravityProposal, .closingInterpretation] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds finiteCRoute = [] /\
      routedArgument.routeDependencyIds michelsonRoute = [] /\
      routedArgument.routeDependencyIds worldLineRoute =
        [.finiteCInvariance] /\
      routedArgument.routeDependencyIds causalRoute =
        [.worldLineKinematics, .finiteCInvariance] /\
      routedArgument.routeDependencyIds dynamicsRoute =
        [.causalProperTimeGeometry, .worldLineKinematics,
          .finiteCInvariance] /\
      routedArgument.routeDependencyIds pointChargeRoute =
        [.causalProperTimeGeometry, .worldLineKinematics,
          .finiteCInvariance] /\
      routedArgument.routeDependencyIds gravityRoute =
        [.pointChargeElectrodynamics, .causalProperTimeGeometry,
          .worldLineKinematics, .finiteCInvariance] /\
      routedArgument.routeDependencyIds closingRoute = [] /\
      routedArgument.routeDependencyIds completeRoute =
        [.finiteCInvariance, .michelsonEvidence,
          .worldLineKinematics, .causalProperTimeGeometry,
          .fourDimensionalDynamics, .pointChargeElectrodynamics,
          .qualifiedGravityProposal, .closingInterpretation] := by
  native_decide

theorem early_local_input_steps_are_premise_free :
    argument.stepRule? .stateFiniteCSetup =
        some ([], .finiteCSetup) /\
      argument.stepRule? .stateMichelsonSetup =
        some ([], .michelsonEvidenceSetup) /\
      argument.stepRule? .stateWorldPostulate =
        some ([], .worldPostulate) /\
      argument.stepRule? .stateWorldLineSetup =
        some ([], .worldLineKinematicSetup) /\
      argument.stepRule? .stateCausalSetup =
        some ([], .causalGeometrySetup) /\
      argument.stepRule? .stateDynamicsSetup =
        some ([], .dynamicsSetup) /\
      argument.stepRule? .statePointChargeSetup =
        some ([], .pointChargeSetup) := by
  native_decide

theorem late_local_input_steps_are_premise_free :
    argument.stepRule? .stateGravityProposal =
        some ([], .gravityProposal) /\
      argument.stepRule? .stateInertialSource =
        some ([], .inertialSource) /\
      argument.stepRule? .retainUniversalGravityLimitation =
        some ([], .universalGravityNotEstablished) /\
      argument.stepRule? .stateUniversalExpectation =
        some ([], .universalWorldPostulateExpectation) /\
      argument.stepRule? .stateFutureConfirmationExpectation =
        some ([], .futureConfirmationExpectation) /\
      argument.stepRule? .retainWorldPostulateDerivationLimitation =
        some ([], .universalWorldPostulateNotDerived) := by
  native_decide

theorem calculation_contract_steps_are_premise_free :
    argument.stepRule? .calculateFiniteCGroup =
        some ([], .finiteCGroupCalculation) /\
      argument.stepRule? .calculateMichelsonEvidence =
        some ([], .michelsonEvidenceCalculation) /\
      argument.stepRule? .calculateContraction =
        some ([], .contractionCalculation) /\
      argument.stepRule? .calculateCausalProperTimeGeometry =
        some ([], .causalProperTimeCalculation) /\
      argument.stepRule? .calculateFourDynamics =
        some ([], .fourDynamicsCalculation) /\
      argument.stepRule? .calculatePointChargeElectrodynamics =
        some ([], .pointChargeCalculation) /\
      argument.stepRule? .calculateGravityApproximation =
        some ([], .gravityCalculation) := by
  native_decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveFiniteCInvariance =
        some ([.finiteCSetup, .finiteCGroupCalculation],
          .finiteCInvariance) /\
      argument.stepRule? .retainFiniteCQuadraticFormulaPackage =
        some ([.finiteCInvariance], .finiteCFormula) /\
      argument.stepRule? .inferPreferredDirectionNotDetected =
        some ([.michelsonEvidenceSetup, .michelsonEvidenceCalculation],
          .preferredDirectionNotDetected) /\
      argument.stepRule? .deriveWorldLineKinematics =
        some ([.finiteCInvariance, .worldPostulate,
          .worldLineKinematicSetup, .contractionCalculation],
          .worldLineKinematics) /\
      argument.stepRule? .deriveCausalProperTimeGeometry =
        some ([.worldLineKinematics, .causalGeometrySetup,
          .causalProperTimeCalculation], .causalProperTimeGeometry) /\
      argument.stepRule? .deriveFourDynamics =
        some ([.causalProperTimeGeometry, .dynamicsSetup,
          .fourDynamicsCalculation], .fourDimensionalDynamics) /\
      argument.stepRule? .derivePointChargeElectrodynamics =
        some ([.causalProperTimeGeometry, .pointChargeSetup,
          .pointChargeCalculation], .pointChargeElectrodynamics) /\
      argument.stepRule? .deriveQualifiedGravityProposal =
        some ([.pointChargeElectrodynamics, .gravityProposal,
          .inertialSource, .gravityCalculation,
          .universalGravityNotEstablished], .qualifiedGravityProposal) /\
      argument.stepRule? .composeClosingInterpretation =
        some ([.universalWorldPostulateExpectation,
          .futureConfirmationExpectation, .universalWorldPostulateNotDerived],
          .closingInterpretation) /\
      argument.stepRule? .assembleCompletePaper =
        some ([.finiteCInvariance, .preferredDirectionNotDetected,
          .worldLineKinematics, .causalProperTimeGeometry,
          .fourDimensionalDynamics, .pointChargeElectrodynamics,
          .qualifiedGravityProposal, .closingInterpretation],
          .completePaperConclusions) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .finiteCFormula .deriveFiniteCInvariance /\
      argument.ClaimReliesOnStep
        .worldLineKinematics .deriveFiniteCInvariance /\
      argument.ClaimReliesOnStep
        .causalProperTimeGeometry .deriveWorldLineKinematics /\
      argument.ClaimReliesOnStep
        .fourDimensionalDynamics .deriveCausalProperTimeGeometry /\
      argument.ClaimReliesOnStep
        .pointChargeElectrodynamics .deriveCausalProperTimeGeometry /\
      argument.ClaimReliesOnStep
        .qualifiedGravityProposal .derivePointChargeElectrodynamics /\
      argument.ClaimReliesOnStep
        .completePaperConclusions .deriveFiniteCInvariance /\
      argument.ClaimReliesOnStep
        .completePaperConclusions .inferPreferredDirectionNotDetected /\
      argument.ClaimReliesOnStep
        .completePaperConclusions .deriveWorldLineKinematics /\
      argument.ClaimReliesOnStep
        .completePaperConclusions .deriveCausalProperTimeGeometry /\
      argument.ClaimReliesOnStep
        .completePaperConclusions .deriveFourDynamics /\
      argument.ClaimReliesOnStep
        .completePaperConclusions .derivePointChargeElectrodynamics /\
      argument.ClaimReliesOnStep
        .completePaperConclusions .deriveQualifiedGravityProposal /\
      argument.ClaimReliesOnStep
        .completePaperConclusions .composeClosingInterpretation := by
  native_decide

theorem gravity_result_retains_approximation_and_open_status :
    argument.ClaimReliesOnJustification
        .qualifiedGravityProposal .controlledApproximation /\
      argument.ClaimReliesOnJustification
        .qualifiedGravityProposal .openObligation := by
  decide

theorem closing_result_retains_expectation_and_open_status :
    argument.ClaimReliesOnJustification
        .closingInterpretation .authorExpectation /\
      argument.ClaimReliesOnJustification
        .closingInterpretation .openObligation := by
  decide

end PhysicsLogic.Papers.Minkowski1908
