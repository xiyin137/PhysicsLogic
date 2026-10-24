import PhysicsLogic.Logic.Route

/-!
# Wilczek 1982 Source Map

This auxiliary module records primary-source provenance, paper order, and
epistemic status. Proposition-valued physics lives in
`PhysicsLogic.Papers.WilczekFractionalSpin1982`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WilczekFractionalSpin1982

open PhysicsLogic.Logic

inductive Atom where
  | oneAnyonSetup
  | oneAnyonGaugeCalculation
  | shiftedOneAnyonAngularMomentum
  | twoAnyonLocalSetup
  | twoAnyonExchangeSetup
  | twoAnyonPhaseCalculation
  | twoAnyonExchangePhase
  | intermediateStatisticsParameter
  | fractionalClassificationBridge
  | fractionalExchangeStatistics
  | continuousChargeFluxCompositeFamily
  | spinStatisticsLocalSetup
  | spinStatisticsSetup
  | spinStatisticsCalculation
  | generalizedSpinStatistics
  | relativeMotionLocalData
  | relativeMotionAssessment
  | centrifugalBarrier
  | harmonicWellLocalSetup
  | harmonicWellSetup
  | harmonicSpectrumCalculation
  | noncompositeTwoAnyonSpectrum
  | windingPathSetup
  | windingPathCalculation
  | topologicalWindingPhase
  | manyAnyonLocalSetup
  | manyAnyonSetup
  | manyAnyonConfigurationAssessment
  | unresolvedManyAnyonProblem
deriving DecidableEq, Repr

inductive ClaimId where
  | oneSetup
  | oneCalculation
  | oneResult
  | twoLocalSetup
  | twoSetup
  | twoCalculation
  | exchangePhase
  | intermediateParameter
  | classificationBridge
  | fractionalStatistics
  | continuousFamily
  | spinLocalSetup
  | spinSetup
  | spinCalculation
  | spinResult
  | relativeLocalData
  | relativeAssessment
  | relativeResult
  | harmonicLocalSetup
  | harmonicSetup
  | harmonicIntermediateParameter
  | harmonicCalculation
  | harmonicResult
  | windingSetup
  | windingCalculation
  | windingResult
  | manyLocalSetup
  | manySetup
  | manyAssessment
  | manyResult
deriving DecidableEq, Repr

inductive StepId where
  | stateOneAnyonSetup
  | supplyOneAnyonCalculation
  | deriveOneAnyonResult
  | stateTwoAnyonLocalSetup
  | deriveTwoAnyonSetup
  | supplyTwoAnyonCalculation
  | deriveExchangePhase
  | stateIntermediateParameter
  | stateClassificationBridge
  | deriveFractionalStatistics
  | retainContinuousChargeFluxFamily
  | stateSpinLocalSetup
  | deriveSpinSetup
  | supplySpinCalculation
  | deriveSpinResult
  | stateRelativeLocalData
  | supplyRelativeAssessment
  | deriveRelativeResult
  | stateHarmonicLocalSetup
  | deriveHarmonicSetup
  | stateHarmonicIntermediateParameter
  | supplyHarmonicCalculation
  | deriveHarmonicResult
  | deriveWindingSetup
  | supplyWindingCalculation
  | deriveWindingResult
  | stateManyAnyonLocalSetup
  | deriveManyAnyonSetup
  | supplyManyAnyonAssessment
  | retainManyAnyonLimitation
deriving DecidableEq, Repr

inductive RouteId where
  | oneAnyonAngularMomentum
  | twoAnyonExchange
  | generalizedSpinStatistics
  | relativeMotion
  | harmonicWell
  | windingPaths
  | manyAnyonScope
deriving DecidableEq, Repr

inductive RouteKind where
  | singularGaugeAngularMomentum
  | planarExchangeStatistics
  | spinStatisticsInterpretation
  | relativeMotionConsequence
  | oscillatorSpectrum
  | pathTopologyInterpretation
  | unresolvedGeneralization
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "F. Wilczek, Quantum Mechanics of Fractional-Spin Particles, Physical Review Letters 49, 957-959 (1982)"
    locator :=
      "Physical Review Letters p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .oneSetup .oneAnyonSetup .setupPremise
      [originalPaper 957
        "one charged particle bound to a flux tube in an effectively two-dimensional setting, represented initially in a regular gauge"],
    paperClaim .oneCalculation .oneAnyonGaugeCalculation .intermediate
      [originalPaper 957
        "equations (1)-(4) remove the exterior vector potential by a singular gauge transformation and derive the twisted full-rotation boundary condition"
        .reconstructedStep],
    paperClaim .oneResult .shiftedOneAnyonAngularMomentum .mainConclusion
      [originalPaper 957
        "the allowed angular wavefunctions have orbital angular momentum integer plus q Phi over 2 pi"],

    paperClaim .twoLocalSetup .twoAnyonLocalSetup .setupPremise
      [originalPaper 958
        "two identical tightly bound charge-flux composites, weak electrostatic forces with q tending to zero at fixed q Phi, and center-relative coordinates"],
    paperClaim .twoSetup .twoAnyonExchangeSetup .intermediate
      [originalPaper 958
        "combine the one-anyon angular-momentum result with the selected identical-pair setup"
        .reconstructedStep],
    paperClaim .twoCalculation .twoAnyonPhaseCalculation .intermediate
      [originalPaper 958
        "equations (5)-(7) compare full relative winding with exchange and derive their boundary phases and shifted relative angular momenta"
        .reconstructedStep],
    paperClaim .exchangePhase .twoAnyonExchangePhase .intermediate
      [originalPaper 958
        "rotation of the relative coordinate by pi is an interchange, while a 2 pi winding is two exchanges"],
    paperClaim .intermediateParameter .intermediateStatisticsParameter
      .setupPremise
      [originalPaper 958
        "select an anomalous angular momentum away from the Bose and Fermi endpoints"],
    paperClaim .classificationBridge .fractionalClassificationBridge
      .intermediate
      [originalPaper 958
        "Delta zero gives bosons, Delta one-half gives fermions, and intermediate values interpolate continuously between them"],
    paperClaim .fractionalStatistics .fractionalExchangeStatistics
      .mainConclusion
      [originalPaper 957
        "the exchange statistics of the composites can have any phase and is called anyonic"],
    paperClaim .continuousFamily .continuousChargeFluxCompositeFamily
      .mainConclusion
      [originalPaper 957
        "the statistics of physical charge-flux composites interpolates continuously between the usual boson and fermion cases",
       originalPaper 958
        "equation (6) identifies Delta zero and one-half as the endpoints and allows each intervening charge-flux value"],

    paperClaim .spinLocalSetup .spinStatisticsLocalSetup .setupPremise
      [originalPaper 958
        "start from the identical-pair exchange phase and the spin of the charge-flux composite"],
    paperClaim .spinSetup .spinStatisticsSetup .intermediate
      [originalPaper 958
        "combine the checked exchange phase with the selected composite-spin setup"
        .reconstructedStep],
    paperClaim .spinCalculation .spinStatisticsCalculation .intermediate
      [originalPaper 958
        "combine intrinsic spin with anomalous angular momentum and compare the interchange phase with exp(2 pi i s)"
        .reconstructedStep],
    paperClaim .spinResult .generalizedSpinStatistics .mainConclusion
      [originalPaper 958
        "the exchange phase agrees with a generalized spin-statistics connection, including the extra sign for fermionic underlying fields"],

    paperClaim .relativeLocalData .relativeMotionLocalData .setupPremise
      [originalPaper 958
        "select a nonzero anomalous angular momentum for the centrifugal-barrier conclusion"],
    paperClaim .relativeAssessment .relativeMotionAssessment .intermediate
      [originalPaper 958
        "equation (7) restricts relative angular momentum to even integer plus 2 Delta"],
    paperClaim .relativeResult .centrifugalBarrier .mainConclusion
      [originalPaper 958
        "nonzero Delta prevents vanishing relative angular momentum and produces a centrifugal barrier"],

    paperClaim .harmonicLocalSetup .harmonicWellLocalSetup .setupPremise
      [originalPaper 958
        "a two-dimensional harmonic well separates center-of-mass and relative motion"],
    paperClaim .harmonicSetup .harmonicWellSetup .intermediate
      [originalPaper 958
        "combine the checked exchange phase with the selected harmonic-well setup"
        .reconstructedStep],
    paperClaim .harmonicIntermediateParameter
      .intermediateStatisticsParameter .setupPremise
      [originalPaper 958
        "retain the intermediate Delta condition for the harmonic-well spectrum comparison"],
    paperClaim .harmonicCalculation .harmonicSpectrumCalculation
      .intermediate
      [originalPaper 958
        "equations (8)-(9) list the center-of-mass and shifted relative oscillator spectra"
        .reconstructedStep],
    paperClaim .harmonicResult .noncompositeTwoAnyonSpectrum
      .mainConclusion
      [originalPaper 958
        "for intermediate Delta the two-anyon levels are not simply related to the one-anyon levels"],

    paperClaim .windingSetup .windingPathSetup .intermediate
      [originalPaper 958
        "reinterpret the checked two-anyon boundary phase through particle trajectories"
        .reconstructedStep],
    paperClaim .windingCalculation .windingPathCalculation .intermediate
      [originalPaper 958
        "the path amplitude phase is proportional to relative winding and can be assigned either to a topological interaction or to extended states"
        .reconstructedStep],
    paperClaim .windingResult .topologicalWindingPhase .mainConclusion
      [originalPaper 959
        "the relative turning angle controls the amplitude and generally requires states not periodic under a 2 pi turn"],

    paperClaim .manyLocalSetup .manyAnyonLocalSetup .setupPremise
      [originalPaper 959
        "three or more identical anyons require permutation identification with coincidence configurations excluded"],
    paperClaim .manySetup .manyAnyonSetup .intermediate
      [originalPaper 959
        "combine the checked fractional exchange phase with the selected many-anyon setup"
        .reconstructedStep],
    paperClaim .manyAssessment .manyAnyonConfigurationAssessment
      .intermediate
      [originalPaper 959
        "define wavefunctions on the universal cover and lift exchange boundary conditions to points projecting to one physical configuration"],
    paperClaim .manyResult .unresolvedManyAnyonProblem .mainConclusion
      [originalPaper 959
        "the universal cover is awkward to parametrize, the paper reports little progress, and many-anyon statistical mechanics remains an open problem"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateOneAnyonSetup, premises := [],
      conclusion := .oneSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyOneAnyonCalculation, premises := [],
      conclusion := .oneCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveOneAnyonResult,
      premises := [.oneSetup, .oneCalculation],
      conclusion := .oneResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateTwoAnyonLocalSetup, premises := [],
      conclusion := .twoLocalSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .deriveTwoAnyonSetup,
      premises := [.oneResult, .twoLocalSetup],
      conclusion := .twoSetup, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyTwoAnyonCalculation, premises := [],
      conclusion := .twoCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveExchangePhase,
      premises := [.twoSetup, .twoCalculation],
      conclusion := .exchangePhase, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateIntermediateParameter, premises := [],
      conclusion := .intermediateParameter, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .stateClassificationBridge, premises := [],
      conclusion := .classificationBridge,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .deriveFractionalStatistics,
      premises := [.exchangePhase, .intermediateParameter,
        .classificationBridge],
      conclusion := .fractionalStatistics,
      inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainContinuousChargeFluxFamily,
      premises := [.exchangePhase, .intermediateParameter,
        .classificationBridge],
      conclusion := .continuousFamily,
      inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateSpinLocalSetup, premises := [],
      conclusion := .spinLocalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveSpinSetup,
      premises := [.exchangePhase, .spinLocalSetup],
      conclusion := .spinSetup, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplySpinCalculation, premises := [],
      conclusion := .spinCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveSpinResult,
      premises := [.spinSetup, .spinCalculation],
      conclusion := .spinResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateRelativeLocalData, premises := [],
      conclusion := .relativeLocalData, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .supplyRelativeAssessment, premises := [],
      conclusion := .relativeAssessment, inference := .introduce,
      justification := .paperDerivation },
    { id := .deriveRelativeResult,
      premises := [.exchangePhase, .relativeLocalData,
        .relativeAssessment],
      conclusion := .relativeResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateHarmonicLocalSetup, premises := [],
      conclusion := .harmonicLocalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveHarmonicSetup,
      premises := [.exchangePhase, .harmonicLocalSetup],
      conclusion := .harmonicSetup, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .stateHarmonicIntermediateParameter, premises := [],
      conclusion := .harmonicIntermediateParameter,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .supplyHarmonicCalculation, premises := [],
      conclusion := .harmonicCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveHarmonicResult,
      premises := [.harmonicSetup, .harmonicIntermediateParameter,
        .harmonicCalculation],
      conclusion := .harmonicResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .deriveWindingSetup, premises := [.exchangePhase],
      conclusion := .windingSetup, inference := .introduce,
      justification := .paperDerivation },
    { id := .supplyWindingCalculation, premises := [],
      conclusion := .windingCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveWindingResult,
      premises := [.windingSetup, .windingCalculation],
      conclusion := .windingResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .stateManyAnyonLocalSetup, premises := [],
      conclusion := .manyLocalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .deriveManyAnyonSetup,
      premises := [.fractionalStatistics, .manyLocalSetup],
      conclusion := .manySetup, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .supplyManyAnyonAssessment, premises := [],
      conclusion := .manyAssessment, inference := .computation,
      justification := .paperDerivation },
    { id := .retainManyAnyonLimitation,
      premises := [.manySetup, .manyAssessment],
      conclusion := .manyResult, inference := .obstruction,
      justification := .openObligation }
  ]

def stepSources : StepId → List SourceRef
  | .stateOneAnyonSetup =>
      [originalPaper 957
        "select one tightly bound charge-flux composite in the planar regime"]
  | .supplyOneAnyonCalculation =>
      [originalPaper 957
        "perform the singular gauge transformation in equations (1)-(4)"
        .reconstructedStep]
  | .deriveOneAnyonResult =>
      [originalPaper 957
        "read the shifted one-particle angular momentum from the twisted boundary condition"
        .reconstructedStep]
  | .stateTwoAnyonLocalSetup =>
      [originalPaper 958
        "select two identical charge-flux composites and center-relative coordinates"]
  | .deriveTwoAnyonSetup =>
      [originalPaper 958
        "combine the one-anyon result with the selected pair setup"
        .reconstructedStep]
  | .supplyTwoAnyonCalculation =>
      [originalPaper 958
        "derive the exchange and winding boundary phases in equations (5)-(7)"
        .reconstructedStep]
  | .deriveExchangePhase =>
      [originalPaper 958
        "identify a pi rotation of the relative coordinate with one interchange"
        .reconstructedStep]
  | .stateIntermediateParameter =>
      [originalPaper 958
        "select Delta away from the Bose and Fermi endpoints"]
  | .stateClassificationBridge =>
      [originalPaper 958
        "classify Delta zero and one-half as the Bose and Fermi endpoints and retain continuous interpolation between them"]
  | .deriveFractionalStatistics =>
      [originalPaper 957
        "combine the continuously variable exchange phase with the endpoint classification and continuous interpolation"
        .reconstructedStep]
  | .retainContinuousChargeFluxFamily =>
      [originalPaper 958
        "retain a physical charge-flux composite and its equation-(5)-(6) phases at every Delta between the Bose and Fermi endpoints"
        .reconstructedStep]
  | .stateSpinLocalSetup =>
      [originalPaper 958
        "relate the composite spin to the established exchange phase"]
  | .deriveSpinSetup =>
      [originalPaper 958
        "combine the checked exchange phase with the composite-spin setup"
        .reconstructedStep]
  | .supplySpinCalculation =>
      [originalPaper 958
        "combine intrinsic and anomalous angular momentum"
        .reconstructedStep]
  | .deriveSpinResult =>
      [originalPaper 958
        "obtain the generalized spin-statistics relation"
        .reconstructedStep]
  | .stateRelativeLocalData =>
      [originalPaper 958
        "select nonzero Delta for the centrifugal-barrier conclusion"]
  | .supplyRelativeAssessment =>
      [originalPaper 958
        "apply equation (7) to the relative angular-momentum sector"]
  | .deriveRelativeResult =>
      [originalPaper 958
        "infer the centrifugal barrier for nonzero Delta"
        .reconstructedStep]
  | .stateHarmonicLocalSetup =>
      [originalPaper 958
        "place the pair in a two-dimensional harmonic well"]
  | .deriveHarmonicSetup =>
      [originalPaper 958
        "combine the checked exchange phase with the harmonic-well setup"
        .reconstructedStep]
  | .stateHarmonicIntermediateParameter =>
      [originalPaper 958
        "retain intermediate Delta for the pair-spectrum comparison"]
  | .supplyHarmonicCalculation =>
      [originalPaper 958
        "calculate the center and relative spectra in equations (8)-(9)"
        .reconstructedStep]
  | .deriveHarmonicResult =>
      [originalPaper 958
        "compare the intermediate-Delta pair levels with one-particle levels"
        .reconstructedStep]
  | .deriveWindingSetup =>
      [originalPaper 958
        "reinterpret the checked exchange boundary condition through particle paths"
        .reconstructedStep]
  | .supplyWindingCalculation =>
      [originalPaper 958
        "calculate the phase associated with relative winding"
        .reconstructedStep]
  | .deriveWindingResult =>
      [originalPaper 959
        "interpret the turning-angle phase as a topological interaction or extended-state boundary condition"]
  | .stateManyAnyonLocalSetup =>
      [originalPaper 959
        "extend permutation identification to three or more identical anyons"]
  | .deriveManyAnyonSetup =>
      [originalPaper 959
        "combine fractional exchange with the selected many-anyon setup"
        .reconstructedStep]
  | .supplyManyAnyonAssessment =>
      [originalPaper 959
        "formulate the many-particle wavefunction on the universal cover"]
  | .retainManyAnyonLimitation =>
      [originalPaper 959
        "retain the reported lack of progress and open many-anyon statistical-mechanics problem"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Quantum Mechanics of Fractional-Spin Particles"
    sources :=
      [originalPaper 957 "original article, pp. 957-959"]
    claims := claims
    steps := steps
    mainConclusion := .fractionalStatistics }

def oneAnyonRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .oneAnyonAngularMomentum
    kind := .singularGaugeAngularMomentum
    dependsOn := []
    steps :=
      [.stateOneAnyonSetup, .supplyOneAnyonCalculation,
        .deriveOneAnyonResult]
    outputs := [.oneResult] }

def twoAnyonRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .twoAnyonExchange
    kind := .planarExchangeStatistics
    dependsOn := [.oneAnyonAngularMomentum]
    steps :=
      [.stateTwoAnyonLocalSetup, .deriveTwoAnyonSetup,
        .supplyTwoAnyonCalculation, .deriveExchangePhase,
        .stateIntermediateParameter, .stateClassificationBridge,
        .deriveFractionalStatistics, .retainContinuousChargeFluxFamily]
    outputs := [.exchangePhase, .fractionalStatistics, .continuousFamily] }

def spinStatisticsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .generalizedSpinStatistics
    kind := .spinStatisticsInterpretation
    dependsOn := [.twoAnyonExchange]
    steps :=
      [.stateSpinLocalSetup, .deriveSpinSetup,
        .supplySpinCalculation, .deriveSpinResult]
    outputs := [.spinResult] }

def relativeMotionRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .relativeMotion
    kind := .relativeMotionConsequence
    dependsOn := [.twoAnyonExchange]
    steps := [.stateRelativeLocalData, .supplyRelativeAssessment,
      .deriveRelativeResult]
    outputs := [.relativeResult] }

def harmonicWellRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .harmonicWell
    kind := .oscillatorSpectrum
    dependsOn := [.twoAnyonExchange]
    steps :=
      [.stateHarmonicLocalSetup, .deriveHarmonicSetup,
        .stateHarmonicIntermediateParameter, .supplyHarmonicCalculation,
        .deriveHarmonicResult]
    outputs := [.harmonicResult] }

def windingPathsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .windingPaths
    kind := .pathTopologyInterpretation
    dependsOn := [.twoAnyonExchange]
    steps :=
      [.deriveWindingSetup, .supplyWindingCalculation,
        .deriveWindingResult]
    outputs := [.windingResult] }

def manyAnyonScopeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .manyAnyonScope
    kind := .unresolvedGeneralization
    dependsOn := [.twoAnyonExchange]
    steps :=
      [.stateManyAnyonLocalSetup, .deriveManyAnyonSetup,
        .supplyManyAnyonAssessment, .retainManyAnyonLimitation]
    outputs := [.manyResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [
    oneAnyonRoute,
    twoAnyonRoute,
    spinStatisticsRoute,
    relativeMotionRoute,
    harmonicWellRoute,
    windingPathsRoute,
    manyAnyonScopeRoute
  ]

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  native_decide

theorem argument_auditable : argument.auditable = true := by
  native_decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  native_decide

theorem routes_have_exact_predecessor_graph :
    oneAnyonRoute.dependsOn = [] ∧
      twoAnyonRoute.dependsOn = [.oneAnyonAngularMomentum] ∧
      spinStatisticsRoute.dependsOn = [.twoAnyonExchange] ∧
      relativeMotionRoute.dependsOn = [.twoAnyonExchange] ∧
      harmonicWellRoute.dependsOn = [.twoAnyonExchange] ∧
      windingPathsRoute.dependsOn = [.twoAnyonExchange] ∧
      manyAnyonScopeRoute.dependsOn = [.twoAnyonExchange] := by
  native_decide

theorem two_anyon_route_exposes_physical_charge_flux_family :
    twoAnyonRoute.outputs =
      [.exchangePhase, .fractionalStatistics, .continuousFamily] := by
  rfl

theorem early_source_contracts_and_local_data_are_independent_hypotheses :
    argument.stepRule? .stateOneAnyonSetup =
        some ([], .oneSetup) ∧
      argument.stepRule? .supplyOneAnyonCalculation =
        some ([], .oneCalculation) ∧
      argument.stepRule? .stateTwoAnyonLocalSetup =
        some ([], .twoLocalSetup) ∧
      argument.stepRule? .supplyTwoAnyonCalculation =
        some ([], .twoCalculation) ∧
      argument.stepRule? .stateIntermediateParameter =
        some ([], .intermediateParameter) ∧
      argument.stepRule? .stateClassificationBridge =
        some ([], .classificationBridge) ∧
      argument.stepRule? .stateSpinLocalSetup =
        some ([], .spinLocalSetup) ∧
      argument.stepRule? .supplySpinCalculation =
        some ([], .spinCalculation) := by
  native_decide

theorem late_source_contracts_and_local_data_are_independent_hypotheses :
    argument.stepRule? .stateRelativeLocalData =
        some ([], .relativeLocalData) ∧
      argument.stepRule? .supplyRelativeAssessment =
        some ([], .relativeAssessment) ∧
      argument.stepRule? .stateHarmonicLocalSetup =
        some ([], .harmonicLocalSetup) ∧
      argument.stepRule? .stateHarmonicIntermediateParameter =
        some ([], .harmonicIntermediateParameter) ∧
      argument.stepRule? .supplyHarmonicCalculation =
        some ([], .harmonicCalculation) ∧
      argument.stepRule? .supplyWindingCalculation =
        some ([], .windingCalculation) ∧
      argument.stepRule? .stateManyAnyonLocalSetup =
        some ([], .manyLocalSetup) ∧
      argument.stepRule? .supplyManyAnyonAssessment =
        some ([], .manyAssessment) := by
  native_decide

theorem early_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveOneAnyonResult =
        some ([.oneSetup, .oneCalculation], .oneResult) ∧
      argument.stepRule? .deriveTwoAnyonSetup =
        some ([.oneResult, .twoLocalSetup], .twoSetup) ∧
      argument.stepRule? .deriveExchangePhase =
        some ([.twoSetup, .twoCalculation], .exchangePhase) ∧
      argument.stepRule? .deriveFractionalStatistics =
        some ([.exchangePhase, .intermediateParameter,
          .classificationBridge], .fractionalStatistics) ∧
      argument.stepRule? .retainContinuousChargeFluxFamily =
        some ([.exchangePhase, .intermediateParameter,
          .classificationBridge], .continuousFamily) ∧
      argument.stepRule? .deriveSpinSetup =
        some ([.exchangePhase, .spinLocalSetup], .spinSetup) ∧
      argument.stepRule? .deriveSpinResult =
        some ([.spinSetup, .spinCalculation], .spinResult) := by
  native_decide

theorem late_result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveRelativeResult =
        some ([.exchangePhase, .relativeLocalData,
          .relativeAssessment], .relativeResult) ∧
      argument.stepRule? .deriveHarmonicSetup =
        some ([.exchangePhase, .harmonicLocalSetup],
          .harmonicSetup) ∧
      argument.stepRule? .deriveHarmonicResult =
        some ([.harmonicSetup, .harmonicIntermediateParameter,
          .harmonicCalculation], .harmonicResult) ∧
      argument.stepRule? .deriveWindingSetup =
        some ([.exchangePhase], .windingSetup) ∧
      argument.stepRule? .deriveWindingResult =
        some ([.windingSetup, .windingCalculation],
          .windingResult) ∧
      argument.stepRule? .deriveManyAnyonSetup =
        some ([.fractionalStatistics, .manyLocalSetup],
          .manySetup) ∧
      argument.stepRule? .retainManyAnyonLimitation =
        some ([.manySetup, .manyAssessment], .manyResult) := by
  native_decide

theorem source_map_is_well_formed :
    routedArgument.wellFormed = true := by
  native_decide

end PhysicsLogic.Papers.WilczekFractionalSpin1982
