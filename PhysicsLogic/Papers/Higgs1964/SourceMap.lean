import PhysicsLogic.Logic.Route

/-!
# Source Map for Higgs 1964

This auxiliary graph records the order, provenance, dependencies, and
epistemic status of the original Letter. The proposition-valued semantics and
checked deductions live in the paper root and coverage module.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Higgs1964

open PhysicsLogic.Logic

inductive Atom where
  | brokenU1Setup
  | brokenU1VacuumSelection
  | establishedBrokenU1
  | linearizedMassSetup
  | linearizedMassCalculation
  | equationsThreeAndFourGaugeMassFormula
  | establishedLinearizedMass
  | zeroCouplingSetup
  | zeroCouplingBridge
  | establishedZeroCoupling
  | semisimpleSetup
  | semisimpleCalculation
  | establishedSemisimpleSelection
  | outlookSetup
  | outlookExpectation
  | outlookDeferral
  | establishedOutlook
  | scopeSetup
  | classicalScopeAssessment
  | quantumMassConjecture
  | establishedScope
  | completeResult
deriving DecidableEq, Repr

inductive ClaimId where
  | vacuumSetup
  | vacuumSelection
  | vacuumResult
  | linearizedSetup
  | linearizedCalculation
  | linearizedFormula
  | linearizedResult
  | zeroCouplingSetup
  | zeroCouplingBridge
  | zeroCouplingResult
  | semisimpleSetup
  | semisimpleCalculation
  | semisimpleResult
  | outlookSetup
  | outlookExpectation
  | outlookDeferral
  | outlookResult
  | scopeSetup
  | classicalScope
  | quantumConjecture
  | scopeResult
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateBrokenU1Setup
  | selectBrokenU1Vacuum
  | establishBrokenU1Vacuum
  | stateLinearizedSetup
  | calculateLinearizedMass
  | deriveLinearizedMassFormula
  | establishLinearizedMass
  | stateZeroCouplingSetup
  | identifyZeroCouplingModes
  | establishZeroCouplingConversion
  | stateSemisimpleSetup
  | calculateSemisimpleSelection
  | establishSemisimpleSelection
  | stateOutlookSetup
  | statePhenomenologicalExpectations
  | deferDetailedPhenomenology
  | establishOutlook
  | stateScopeSetup
  | assessClassicalScope
  | stateQuantumMassConjecture
  | establishScope
  | combineCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | brokenU1Vacuum
  | linearizedMassGeneration
  | zeroCouplingModeConversion
  | semisimpleMassSelection
  | phenomenologicalOutlook
  | quantizationScope
  | completeAssessment
deriving DecidableEq, Repr

inductive RouteKind where
  | gaugeInvariantBrokenVacuum
  | linearizedClassicalEquations
  | goldstoneLongitudinalLimit
  | semisimpleBrokenGeneratorSelection
  | qualifiedPhenomenologicalExpectation
  | conjecturalQuantizedInterpretation
  | scopedSynthesis
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "Peter W. Higgs, Broken Symmetries and the Masses of Gauge Bosons, Physical Review Letters 13 (1964) 508-509"
    locator := "journal p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .vacuumSetup .brokenU1Setup .setupPremise
      [originalPaper 508
        "define the locally gauge-invariant two-scalar and vector-field Lagrangian, equation (1)"],
    paperClaim .vacuumSelection .brokenU1VacuumSelection .intermediate
      [originalPaper 508
        "assume a stationary potential with positive curvature at a nonzero vacuum value"],
    paperClaim .vacuumResult .establishedBrokenU1 .mainConclusion
      [originalPaper 508 "conclude that the U(1) symmetry is spontaneously broken"],

    paperClaim .linearizedSetup .linearizedMassSetup .setupPremise
      [originalPaper 508
        "treat the field departures from the vacuum as small quantities"],
    paperClaim .linearizedCalculation .linearizedMassCalculation .intermediate
      [originalPaper 508
        "derive equations (2a)-(2c), introduce the transformed vector variable, and obtain the transverse massive-vector equation (4)"
        .reconstructedStep],
    paperClaim .linearizedFormula
      .equationsThreeAndFourGaugeMassFormula .intermediate
      [originalPaper 508
        "equation (3) fixes the inverse e phi_0 gradient coefficient, equation (4) fixes the e^2 phi_0^2 vector coefficient, and the following sentence gives bare mass e phi_0"],
    paperClaim .linearizedResult .establishedLinearizedMass .mainConclusion
      [originalPaper 508
        "identify transverse vector waves of bare mass e times the vacuum value and the massive radial scalar"],

    paperClaim .zeroCouplingSetup .zeroCouplingSetup .setupPremise
      [originalPaper 508 "compare the coupled model with the limit e = 0"],
    paperClaim .zeroCouplingBridge .zeroCouplingBridge .intermediate
      [originalPaper 508
        "identify the massive vector's longitudinal degree of freedom with the Goldstone boson as the coupling tends to zero"],
    paperClaim .zeroCouplingResult .establishedZeroCoupling .mainConclusion
      [originalPaper 508
        "contrast the coupled massive vector with separate massless scalar and vector modes at zero coupling"],

    paperClaim .semisimpleSetup .semisimpleSetup .setupPremise
      [originalPaper 508
        "extend to semisimple groups with scalar representations and adjoint gauge fields"],
    paperClaim .semisimpleCalculation .semisimpleCalculation .intermediate
      [originalPaper 508
        "apply the mechanism to an SU(3) scalar octet and its gauge-field octet, retaining a separate semisimple component-mass pattern rather than reusing the U(1) bare mass"],
    paperClaim .semisimpleResult .establishedSemisimpleSelection .mainConclusion
      [originalPaper 509
        "six scalar components combine with gauge fields while two residual gauge fields remain massless"],

    paperClaim .outlookSetup .outlookSetup .setupPremise
      [originalPaper 509 "consider further symmetry breaking and particle multiplets"],
    paperClaim .outlookExpectation .outlookExpectation .intermediate
      [originalPaper 509
        "expect further breaking to leave only the photon massless and predict incomplete multiplets"],
    paperClaim .outlookDeferral .outlookDeferral .intermediate
      [originalPaper 509
        "defer detailed discussion and expect extension to composite scalar fields"],
    paperClaim .outlookResult .establishedOutlook .mainConclusion
      [originalPaper 509 "state the qualified phenomenological outlook"],

    paperClaim .scopeSetup .scopeSetup .setupPremise
      [originalPaper 509 "qualify the status of the mass conclusions in footnote 4"],
    paperClaim .classicalScope .classicalScopeAssessment .intermediate
      [originalPaper 509
        "state that the model is discussed mainly classically and proves neither a quantized massive-vector propagator nor the quantized theory"],
    paperClaim .quantumConjecture .quantumMassConjecture .intermediate
      [originalPaper 509
        "classify particle-mass conclusions as conjectures based on quantizing the linearized classical equations rather than deriving a quantum mass pole"],
    paperClaim .scopeResult .establishedScope .mainConclusion
      [originalPaper 509
        "note independent lowest-order quantum agreement without upgrading the proof status"],

    paperClaim .completeResult .completeResult .mainConclusion
      [originalPaper 508 "linearized gauge-boson mass mechanism",
       originalPaper 509 "semisimple extension and explicit scope qualification"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateBrokenU1Setup, premises := [],
      conclusion := .vacuumSetup, inference := .introduce,
      justification := .definition },
    { id := .selectBrokenU1Vacuum, premises := [],
      conclusion := .vacuumSelection, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .establishBrokenU1Vacuum,
      premises := [.vacuumSetup, .vacuumSelection],
      conclusion := .vacuumResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateLinearizedSetup, premises := [],
      conclusion := .linearizedSetup, inference := .introduce,
      justification := .controlledApproximation },
    { id := .calculateLinearizedMass,
      premises := [],
      conclusion := .linearizedCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveLinearizedMassFormula,
      premises := [.vacuumResult, .linearizedSetup,
        .linearizedCalculation],
      conclusion := .linearizedFormula, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .establishLinearizedMass,
      premises := [.vacuumResult, .linearizedSetup,
        .linearizedCalculation, .linearizedFormula],
      conclusion := .linearizedResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateZeroCouplingSetup, premises := [],
      conclusion := .zeroCouplingSetup, inference := .deformation,
      justification := .deformationArgument },
    { id := .identifyZeroCouplingModes,
      premises := [],
      conclusion := .zeroCouplingBridge, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .establishZeroCouplingConversion,
      premises := [.linearizedResult, .zeroCouplingSetup,
        .zeroCouplingBridge],
      conclusion := .zeroCouplingResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateSemisimpleSetup, premises := [],
      conclusion := .semisimpleSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateSemisimpleSelection,
      premises := [],
      conclusion := .semisimpleCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .establishSemisimpleSelection,
      premises := [.linearizedResult, .semisimpleSetup,
        .semisimpleCalculation],
      conclusion := .semisimpleResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateOutlookSetup, premises := [],
      conclusion := .outlookSetup, inference := .introduce,
      justification := .logicalRule },
    { id := .statePhenomenologicalExpectations,
      premises := [],
      conclusion := .outlookExpectation, inference := .logicalComposition,
      justification := .authorExpectation },
    { id := .deferDetailedPhenomenology,
      premises := [],
      conclusion := .outlookDeferral, inference := .obstruction,
      justification := .deferredCalculation },
    { id := .establishOutlook,
      premises := [.semisimpleResult, .outlookSetup, .outlookExpectation,
        .outlookDeferral],
      conclusion := .outlookResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .stateScopeSetup, premises := [],
      conclusion := .scopeSetup, inference := .introduce,
      justification := .logicalRule },
    { id := .assessClassicalScope,
      premises := [],
      conclusion := .classicalScope, inference := .obstruction,
      justification := .openObligation },
    { id := .stateQuantumMassConjecture,
      premises := [],
      conclusion := .quantumConjecture, inference := .logicalComposition,
      justification := .conjecture },
    { id := .establishScope,
      premises := [.linearizedResult, .zeroCouplingResult,
        .semisimpleResult, .scopeSetup, .classicalScope,
        .quantumConjecture],
      conclusion := .scopeResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .combineCompleteResult,
      premises := [.vacuumResult, .linearizedResult, .zeroCouplingResult,
        .semisimpleResult, .outlookResult, .scopeResult],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .logicalRule }
  ]

def stepSources : StepId -> List SourceRef
  | .stateBrokenU1Setup => [originalPaper 508 "equation (1)"]
  | .selectBrokenU1Vacuum => [originalPaper 508 "conditions on the potential"]
  | .establishBrokenU1Vacuum => [originalPaper 508 "broken U(1) vacuum"]
  | .stateLinearizedSetup => [originalPaper 508 "small oscillations about the vacuum"]
  | .calculateLinearizedMass => [originalPaper 508 "equations (2)-(4)"]
  | .deriveLinearizedMassFormula =>
      [originalPaper 508
        "retain equations (3)-(4) and the stated bare vector mass"]
  | .establishLinearizedMass => [originalPaper 508 "bare masses of scalar and vector waves"]
  | .stateZeroCouplingSetup => [originalPaper 508 "absence of gauge coupling"]
  | .identifyZeroCouplingModes => [originalPaper 508 "longitudinal mode and Goldstone boson"]
  | .establishZeroCouplingConversion => [originalPaper 508 "coupled and uncoupled spectra"]
  | .stateSemisimpleSetup => [originalPaper 508 "semisimple-group extension"]
  | .calculateSemisimpleSelection => [originalPaper 508 "SU(3) octet example"]
  | .establishSemisimpleSelection => [originalPaper 509 "massive and massless gauge components"]
  | .stateOutlookSetup => [originalPaper 509 "further symmetry breaking"]
  | .statePhenomenologicalExpectations => [originalPaper 509 "expected photon and multiplet pattern"]
  | .deferDetailedPhenomenology => [originalPaper 509 "detailed discussion elsewhere"]
  | .establishOutlook => [originalPaper 509 "phenomenological outlook"]
  | .stateScopeSetup => [originalPaper 509 "footnote 4 scope qualification"]
  | .assessClassicalScope => [originalPaper 509 "nothing proved about quantized theory"]
  | .stateQuantumMassConjecture => [originalPaper 509 "particle-mass conjectures"]
  | .establishScope => [originalPaper 509 "independent lowest-order agreement"]
  | .combineCompleteResult =>
      [originalPaper 508 "main calculation", originalPaper 509 "qualified conclusion"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Broken Symmetries and the Masses of Gauge Bosons (1964)"
    sources := [originalPaper 508 "complete original paper, pp. 508-509"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

def brokenU1Route : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .brokenU1Vacuum, kind := .gaugeInvariantBrokenVacuum,
    dependsOn := [],
    steps := [.stateBrokenU1Setup, .selectBrokenU1Vacuum,
      .establishBrokenU1Vacuum], outputs := [.vacuumResult] }

def linearizedRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .linearizedMassGeneration, kind := .linearizedClassicalEquations,
    dependsOn := [.brokenU1Vacuum],
    steps := [.stateLinearizedSetup, .calculateLinearizedMass,
      .deriveLinearizedMassFormula, .establishLinearizedMass],
    outputs := [.linearizedResult, .linearizedFormula] }

def zeroCouplingRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .zeroCouplingModeConversion, kind := .goldstoneLongitudinalLimit,
    dependsOn := [.linearizedMassGeneration],
    steps := [.stateZeroCouplingSetup, .identifyZeroCouplingModes,
      .establishZeroCouplingConversion], outputs := [.zeroCouplingResult] }

def semisimpleRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .semisimpleMassSelection,
    kind := .semisimpleBrokenGeneratorSelection,
    dependsOn := [.linearizedMassGeneration],
    steps := [.stateSemisimpleSetup, .calculateSemisimpleSelection,
      .establishSemisimpleSelection], outputs := [.semisimpleResult] }

def outlookRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .phenomenologicalOutlook,
    kind := .qualifiedPhenomenologicalExpectation,
    dependsOn := [.semisimpleMassSelection],
    steps := [.stateOutlookSetup, .statePhenomenologicalExpectations,
      .deferDetailedPhenomenology, .establishOutlook],
    outputs := [.outlookResult] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .quantizationScope, kind := .conjecturalQuantizedInterpretation,
    dependsOn := [.linearizedMassGeneration, .zeroCouplingModeConversion,
      .semisimpleMassSelection],
    steps := [.stateScopeSetup, .assessClassicalScope,
      .stateQuantumMassConjecture, .establishScope],
    outputs := [.scopeResult] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeAssessment, kind := .scopedSynthesis,
    dependsOn := [.brokenU1Vacuum, .linearizedMassGeneration,
      .zeroCouplingModeConversion, .semisimpleMassSelection,
      .phenomenologicalOutlook, .quantizationScope],
    steps := [.combineCompleteResult], outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [brokenU1Route, linearizedRoute, zeroCouplingRoute, semisimpleRoute,
    outlookRoute, scopeRoute, completeRoute]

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
    brokenU1Route.dependsOn = [] ∧
      linearizedRoute.dependsOn = [.brokenU1Vacuum] ∧
      zeroCouplingRoute.dependsOn = [.linearizedMassGeneration] ∧
      semisimpleRoute.dependsOn = [.linearizedMassGeneration] ∧
      outlookRoute.dependsOn = [.semisimpleMassSelection] ∧
      scopeRoute.dependsOn =
        [.linearizedMassGeneration, .zeroCouplingModeConversion,
          .semisimpleMassSelection] ∧
      completeRoute.dependsOn =
        [.brokenU1Vacuum, .linearizedMassGeneration,
          .zeroCouplingModeConversion, .semisimpleMassSelection,
          .phenomenologicalOutlook, .quantizationScope] := by
  native_decide

-- These implication-shaped selections, calculations, bridges, expectations,
-- deferrals, and assessments are applied by result steps; declaring them is
-- not a consequence of the antecedents they mention.
theorem calculation_bridge_and_assessment_contracts_are_independent_hypotheses :
    argument.stepRule? .selectBrokenU1Vacuum =
        some ([], .vacuumSelection) ∧
      argument.stepRule? .calculateLinearizedMass =
        some ([], .linearizedCalculation) ∧
      argument.stepRule? .identifyZeroCouplingModes =
        some ([], .zeroCouplingBridge) ∧
      argument.stepRule? .calculateSemisimpleSelection =
        some ([], .semisimpleCalculation) ∧
      argument.stepRule? .statePhenomenologicalExpectations =
        some ([], .outlookExpectation) ∧
      argument.stepRule? .deferDetailedPhenomenology =
        some ([], .outlookDeferral) ∧
      argument.stepRule? .assessClassicalScope =
        some ([], .classicalScope) ∧
      argument.stepRule? .stateQuantumMassConjecture =
        some ([], .quantumConjecture) := by
  decide

theorem initial_setup_is_independent_hypothesis :
    argument.stepRule? .stateBrokenU1Setup =
      some ([], .vacuumSetup) := by
  decide

theorem result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .establishBrokenU1Vacuum =
        some ([.vacuumSetup, .vacuumSelection], .vacuumResult) ∧
      argument.stepRule? .deriveLinearizedMassFormula =
        some ([.vacuumResult, .linearizedSetup, .linearizedCalculation],
          .linearizedFormula) ∧
      argument.stepRule? .establishLinearizedMass =
        some ([.vacuumResult, .linearizedSetup, .linearizedCalculation,
          .linearizedFormula],
          .linearizedResult) ∧
      argument.stepRule? .establishZeroCouplingConversion =
        some ([.linearizedResult, .zeroCouplingSetup,
          .zeroCouplingBridge], .zeroCouplingResult) ∧
      argument.stepRule? .establishSemisimpleSelection =
        some ([.linearizedResult, .semisimpleSetup,
          .semisimpleCalculation], .semisimpleResult) ∧
      argument.stepRule? .establishOutlook =
        some ([.semisimpleResult, .outlookSetup, .outlookExpectation,
          .outlookDeferral], .outlookResult) ∧
      argument.stepRule? .establishScope =
        some ([.linearizedResult, .zeroCouplingResult,
          .semisimpleResult, .scopeSetup, .classicalScope,
          .quantumConjecture], .scopeResult) ∧
      argument.stepRule? .combineCompleteResult =
        some ([.vacuumResult, .linearizedResult, .zeroCouplingResult,
          .semisimpleResult, .outlookResult, .scopeResult],
          .completeResult) := by
  decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .establishBrokenU1Vacuum =
        some ([.vacuumSetup, .vacuumSelection], .vacuumResult) ∧
      argument.stepRule? .deriveLinearizedMassFormula =
        some ([.vacuumResult, .linearizedSetup, .linearizedCalculation],
          .linearizedFormula) ∧
      argument.stepRule? .establishLinearizedMass =
        some ([.vacuumResult, .linearizedSetup, .linearizedCalculation,
          .linearizedFormula],
          .linearizedResult) ∧
      argument.stepRule? .establishZeroCouplingConversion =
        some ([.linearizedResult, .zeroCouplingSetup,
          .zeroCouplingBridge], .zeroCouplingResult) ∧
      argument.stepRule? .establishSemisimpleSelection =
        some ([.linearizedResult, .semisimpleSetup,
          .semisimpleCalculation], .semisimpleResult) ∧
      argument.stepRule? .establishOutlook =
        some ([.semisimpleResult, .outlookSetup, .outlookExpectation,
          .outlookDeferral], .outlookResult) ∧
      argument.stepRule? .establishScope =
        some ([.linearizedResult, .zeroCouplingResult,
          .semisimpleResult, .scopeSetup, .classicalScope,
          .quantumConjecture], .scopeResult) ∧
      argument.stepRule? .combineCompleteResult =
        some ([.vacuumResult, .linearizedResult, .zeroCouplingResult,
          .semisimpleResult, .outlookResult, .scopeResult],
          .completeResult) :=
  result_steps_apply_selected_inputs_and_contracts

theorem downstream_setups_are_local_to_their_routes :
    argument.stepRule? .stateLinearizedSetup =
        some ([], .linearizedSetup) ∧
      argument.stepRule? .stateZeroCouplingSetup =
        some ([], .zeroCouplingSetup) ∧
      argument.stepRule? .stateSemisimpleSetup =
        some ([], .semisimpleSetup) ∧
      argument.stepRule? .stateOutlookSetup =
        some ([], .outlookSetup) ∧
      argument.stepRule? .stateScopeSetup =
        some ([], .scopeSetup) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .linearizedResult .establishBrokenU1Vacuum ∧
      argument.ClaimReliesOnStep
        .zeroCouplingResult .establishLinearizedMass ∧
      argument.ClaimReliesOnStep
        .semisimpleResult .establishLinearizedMass ∧
      argument.ClaimReliesOnStep
        .outlookResult .establishSemisimpleSelection ∧
      argument.ClaimReliesOnStep
        .scopeResult .establishLinearizedMass ∧
      argument.ClaimReliesOnStep
        .scopeResult .establishZeroCouplingConversion ∧
      argument.ClaimReliesOnStep
        .scopeResult .establishSemisimpleSelection ∧
      argument.ClaimReliesOnStep
        .completeResult .establishBrokenU1Vacuum ∧
      argument.ClaimReliesOnStep
        .completeResult .establishLinearizedMass ∧
      argument.ClaimReliesOnStep
        .completeResult .establishZeroCouplingConversion ∧
      argument.ClaimReliesOnStep
        .completeResult .establishSemisimpleSelection ∧
      argument.ClaimReliesOnStep
        .completeResult .establishOutlook ∧
      argument.ClaimReliesOnStep
        .completeResult .establishScope := by
  native_decide

theorem linearized_result_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .linearizedResult .controlledApproximation := by
  decide

theorem linearized_route_exposes_equations_three_and_four :
    argument.stepRule? .deriveLinearizedMassFormula =
        some ([.vacuumResult, .linearizedSetup, .linearizedCalculation],
          .linearizedFormula) ∧
      linearizedRoute.outputs.contains .linearizedFormula = true := by
  decide

theorem zero_coupling_result_retains_deformation_and_interpretation :
    argument.ClaimReliesOnJustification
        .zeroCouplingResult .deformationArgument ∧
      argument.ClaimReliesOnJustification
        .zeroCouplingResult .interpretiveInference := by
  decide

theorem outlook_result_retains_expected_and_deferred_status :
    argument.ClaimReliesOnJustification
        .outlookResult .authorExpectation ∧
      argument.ClaimReliesOnJustification
        .outlookResult .deferredCalculation := by
  decide

theorem scope_result_retains_open_and_conjectural_status :
    argument.ClaimReliesOnJustification .scopeResult .openObligation ∧
      argument.ClaimReliesOnJustification .scopeResult .conjecture := by
  decide

theorem complete_result_retains_all_qualified_inputs :
    argument.ClaimReliesOnJustification
        .completeResult .controlledApproximation ∧
      argument.ClaimReliesOnJustification
          .completeResult .deformationArgument ∧
        argument.ClaimReliesOnJustification
            .completeResult .interpretiveInference ∧
          argument.ClaimReliesOnJustification
              .completeResult .authorExpectation ∧
            argument.ClaimReliesOnJustification
                .completeResult .deferredCalculation ∧
              argument.ClaimReliesOnJustification
                  .completeResult .openObligation ∧
                argument.ClaimReliesOnJustification
                  .completeResult .conjecture := by
  decide

end PhysicsLogic.Papers.Higgs1964
