import PhysicsLogic.Logic.Route

/-!
# Source Map for Englert and Brout 1964

This auxiliary graph records provenance, paper order, route dependencies, and
epistemic status. The proposition-valued semantics and checked deductions
live in the paper root and coverage module.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.EnglertBrout1964

open PhysicsLogic.Logic

inductive Atom where
  | brokenVacuumSetup
  | brokenVacuumAssessment
  | establishedBrokenVacuum
  | abelianMassLocalSetup
  | abelianMassSetup
  | abelianPolarizationCalculation
  | establishedAbelianMass
  | printedAbelianGaugeMassFormulae
  | compactGroupLocalSetup
  | compactGroupSetup
  | compactGroupCalculation
  | establishedCompactSelection
  | printedCompactGaugeMassFormulae
  | chiralLocalSetup
  | chiralSetup
  | chiralWardCalculation
  | establishedChiralMass
  | interpretationLocalSetup
  | interpretationSetup
  | interpretationBridge
  | establishedInterpretation
  | scopeSetup
  | scopeCalculation
  | establishedScope
  | completeResult
deriving DecidableEq, Repr

inductive ClaimId where
  | vacuumSetup
  | vacuumAssessment
  | vacuumResult
  | abelianLocalSetup
  | abelianSetup
  | abelianCalculation
  | abelianResult
  | abelianFormulae
  | compactLocalSetup
  | compactSetup
  | compactCalculation
  | compactResult
  | compactFormulae
  | chiralLocalSetup
  | chiralSetup
  | chiralCalculation
  | chiralResult
  | interpretationLocalSetup
  | interpretationSetup
  | interpretationBridge
  | interpretationResult
  | scopeSetup
  | scopeCalculation
  | scopeResult
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateBrokenVacuumSetup
  | assessBrokenVacuum
  | establishBrokenVacuum
  | stateAbelianLocalSetup
  | assembleAbelianSetup
  | calculateAbelianPolarization
  | establishAbelianMass
  | retainPrintedAbelianFormulae
  | stateCompactLocalSetup
  | assembleCompactSetup
  | calculateCompactSelection
  | establishCompactSelection
  | retainPrintedCompactFormulae
  | stateChiralLocalSetup
  | assembleChiralSetup
  | calculateChiralWardRoute
  | establishChiralMass
  | stateInterpretationLocalSetup
  | assembleInterpretationSetup
  | interpretRotatedVacuum
  | establishInterpretation
  | assembleScopeSetup
  | assessScope
  | establishScope
  | combineCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | brokenVacuum
  | abelianMassGeneration
  | compactGroupSelection
  | chiralPseudovectorMass
  | rotatedVacuumInterpretation
  | scopeAssessment
  | completeAssessment
deriving DecidableEq, Repr

inductive RouteKind where
  | assumedPhenomenologicalVacuum
  | lowestOrderAbelianPolarization
  | compactGeneratorSelection
  | chiralWardPseudovector
  | rotatedVacuumMassInterpretation
  | qualifiedPerturbativeScope
  | scopedSynthesis
deriving DecidableEq, Repr

def originalPaper
    (page : Nat) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "F. Englert and R. Brout, Broken Symmetry and the Mass of Gauge Vector Mesons, Physical Review Letters 13 (1964) 321-323"
    locator := "journal p. " ++ toString page ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .vacuumSetup .brokenVacuumSetup .setupPremise
      [originalPaper 321
        "select boson fields transforming under a compact Lie group and its local Yang-Mills extension"
        .normalizedStatement],
    paperClaim .vacuumAssessment .brokenVacuumAssessment .intermediate
      [originalPaper 321
        "assume an unspecified mechanism producing a vacuum degenerate under the compact group"],
    paperClaim .vacuumResult .establishedBrokenVacuum .mainConclusion
      [originalPaper 321
        "fix a nonzero vacuum expectation value while leaving the breaking mechanism outside the model"],

    paperClaim .abelianLocalSetup .abelianMassLocalSetup .setupPremise
      [originalPaper 321
        "specialize first to a one-parameter Abelian group and the orthogonal zero-mass mode"
        .normalizedStatement],
    paperClaim .abelianSetup .abelianMassSetup .intermediate
      [originalPaper 321
        "apply the one-parameter model after fixing the broken vacuum"
        .reconstructedStep],
    paperClaim .abelianCalculation .abelianPolarizationCalculation .intermediate
      [originalPaper 322
        "calculate the transverse broken-symmetry vacuum polarization in lowest-order perturbation theory, equation (2)"
        .reconstructedStep],
    paperClaim .abelianResult .establishedAbelianMass .mainConclusion
      [originalPaper 322
        "obtain a transverse polarization and gauge-vector mass while maintaining gauge invariance"],
    paperClaim .abelianFormulae .printedAbelianGaugeMassFormulae .intermediate
      [originalPaper 322
        "retain equation (2), Pi_munu(q)=(2 pi)^4 i e^2 [g_munu <phi_1>^2-(q_mu q_nu/q^2)<phi_1>^2], and equation (3), mu^2=e^2<phi_1>^2"],

    paperClaim .compactLocalSetup .compactGroupLocalSetup .setupPremise
      [originalPaper 322
        "generalize the boson fields and Yang-Mills fields to an arbitrary compact Lie group"
        .normalizedStatement],
    paperClaim .compactSetup .compactGroupSetup .intermediate
      [originalPaper 322
        "apply the compact-group generalization in the selected broken vacuum"
        .reconstructedStep],
    paperClaim .compactCalculation .compactGroupCalculation .intermediate
      [originalPaper 322
        "calculate the group-index polarization and its own compact-group mass from the vacuum rotated by a generator, without identifying it with the preceding Abelian mass"
        .reconstructedStep],
    paperClaim .compactResult .establishedCompactSelection .mainConclusion
      [originalPaper 321
        "state that precisely fields coupled to currents rotating the original vacuum acquire mass, distinguishing vacuum-stabilizing directions"],
    paperClaim .compactFormulae .printedCompactGaugeMassFormulae
      .intermediate
      [originalPaper 322
        "retain the compact polarization Pi^a_munu(q)=-i(2 pi)^4 lambda^2 <phi|T_a T_a|phi>[g_munu-q_mu q_nu/q^2] and equation (6), mu_a^2=-<phi|T_a T_a|phi>"],

    paperClaim .chiralLocalSetup .chiralLocalSetup .setupPremise
      [originalPaper 322
        "select the chiral-invariant fermion model with vector and pseudovector gauge fields"],
    paperClaim .chiralSetup .chiralSetup .intermediate
      [originalPaper 322
        "apply the separate self-consistent chiral model"
        .reconstructedStep],
    paperClaim .chiralCalculation .chiralWardCalculation .intermediate
      [originalPaper 323
        "use the Ward identity and longitudinal vertex singularity in the lowest approximation"],
    paperClaim .chiralResult .establishedChiralMass .mainConclusion
      [originalPaper 323
        "obtain a pseudovector mass while the usual spurious vector mass cancels"],

    paperClaim .interpretationLocalSetup .interpretationLocalSetup .setupPremise
      [originalPaper 323
        "compare homogeneous gauge quanta with the broken-vacuum propagation channel"
        .normalizedStatement],
    paperClaim .interpretationSetup .interpretationSetup .intermediate
      [originalPaper 323
        "apply the zero-momentum interpretation to the compact-group result"
        .reconstructedStep],
    paperClaim .interpretationBridge .interpretationBridge .intermediate
      [originalPaper 323
        "interpret the zero-momentum effect through intermediate states that are rotated vacua"],
    paperClaim .interpretationResult .establishedInterpretation .mainConclusion
      [originalPaper 323
        "explain why the broken-vacuum contribution need not vanish at zero momentum"],

    paperClaim .scopeSetup .scopeSetup .setupPremise
      [originalPaper 321 "phenomenological model and perturbative calculation scope"],
    paperClaim .scopeCalculation .scopeCalculation .intermediate
      [originalPaper 322
        "state that the lowest-order transverse polarization and positive gauge-mass pole have no arbitrary-order proof, with higher-order persistence only surmised from similar graphs"],
    paperClaim .scopeResult .establishedScope .mainConclusion
      [originalPaper 323
        "hope that the chiral mechanism is general and useful for strong interactions"],

    paperClaim .completeResult .completeResult .mainConclusion
      [originalPaper 321 "broken-vacuum gauge-vector mass program",
       originalPaper 323 "qualified chiral example and interpretation"]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateBrokenVacuumSetup, premises := [],
      conclusion := .vacuumSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .assessBrokenVacuum, premises := [],
      conclusion := .vacuumAssessment, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .establishBrokenVacuum,
      premises := [.vacuumSetup, .vacuumAssessment],
      conclusion := .vacuumResult, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .stateAbelianLocalSetup, premises := [],
      conclusion := .abelianLocalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .assembleAbelianSetup,
      premises := [.vacuumResult, .abelianLocalSetup],
      conclusion := .abelianSetup, inference := .logicalComposition,
      justification := .logicalRule },
    { id := .calculateAbelianPolarization, premises := [],
      conclusion := .abelianCalculation, inference := .approximation,
      justification := .controlledApproximation },
    { id := .establishAbelianMass,
      premises := [.abelianSetup, .abelianCalculation],
      conclusion := .abelianResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainPrintedAbelianFormulae,
      premises := [.abelianResult],
      conclusion := .abelianFormulae, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .stateCompactLocalSetup, premises := [],
      conclusion := .compactLocalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .assembleCompactSetup,
      premises := [.vacuumResult, .compactLocalSetup],
      conclusion := .compactSetup, inference := .logicalComposition,
      justification := .logicalRule },
    { id := .calculateCompactSelection, premises := [],
      conclusion := .compactCalculation, inference := .approximation,
      justification := .controlledApproximation },
    { id := .establishCompactSelection,
      premises := [.compactSetup, .compactCalculation],
      conclusion := .compactResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainPrintedCompactFormulae,
      premises := [.compactResult],
      conclusion := .compactFormulae, inference := .logicalComposition,
      justification := .logicalRule },

    { id := .stateChiralLocalSetup, premises := [],
      conclusion := .chiralLocalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .assembleChiralSetup,
      premises := [.chiralLocalSetup],
      conclusion := .chiralSetup, inference := .logicalComposition,
      justification := .logicalRule },
    { id := .calculateChiralWardRoute, premises := [],
      conclusion := .chiralCalculation, inference := .approximation,
      justification := .controlledApproximation },
    { id := .establishChiralMass,
      premises := [.chiralSetup, .chiralCalculation],
      conclusion := .chiralResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .stateInterpretationLocalSetup, premises := [],
      conclusion := .interpretationLocalSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .assembleInterpretationSetup,
      premises := [.compactResult, .interpretationLocalSetup],
      conclusion := .interpretationSetup, inference := .logicalComposition,
      justification := .logicalRule },
    { id := .interpretRotatedVacuum, premises := [],
      conclusion := .interpretationBridge, inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .establishInterpretation,
      premises := [.interpretationSetup, .interpretationBridge],
      conclusion := .interpretationResult,
      inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .assembleScopeSetup,
      premises := [.abelianResult, .compactResult, .chiralResult,
        .interpretationResult],
      conclusion := .scopeSetup, inference := .introduce,
      justification := .logicalRule },
    { id := .assessScope, premises := [],
      conclusion := .scopeCalculation, inference := .obstruction,
      justification := .openObligation },
    { id := .establishScope,
      premises := [.scopeSetup, .scopeCalculation],
      conclusion := .scopeResult, inference := .logicalComposition,
      justification := .authorExpectation },

    { id := .combineCompleteResult,
      premises := [.vacuumResult, .abelianResult, .compactResult,
        .chiralResult, .interpretationResult, .scopeResult],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .logicalRule }
  ]

def stepSources : StepId -> List SourceRef
  | .stateBrokenVacuumSetup => [originalPaper 321 "compact local symmetry"]
  | .assessBrokenVacuum => [originalPaper 321 "assumed breaking mechanism"]
  | .establishBrokenVacuum => [originalPaper 321 "nonzero vacuum expectation value"]
  | .stateAbelianLocalSetup => [originalPaper 321 "one-parameter Abelian model"]
  | .assembleAbelianSetup => [originalPaper 321 "broken-vacuum Abelian setup"]
  | .calculateAbelianPolarization => [originalPaper 322 "equation (2)"]
  | .establishAbelianMass => [originalPaper 322 "transverse massive gauge field"]
  | .retainPrintedAbelianFormulae =>
      [originalPaper 322 "equations (2)-(3)"]
  | .stateCompactLocalSetup => [originalPaper 322 "arbitrary compact Lie group"]
  | .assembleCompactSetup => [originalPaper 322 "compact-group setup"]
  | .calculateCompactSelection => [originalPaper 322 "group polarization and mass"]
  | .establishCompactSelection => [originalPaper 321 "currents rotating the vacuum"]
  | .retainPrintedCompactFormulae =>
      [originalPaper 322 "compact polarization and equation (6)"]
  | .stateChiralLocalSetup => [originalPaper 322 "vector and pseudovector model"]
  | .assembleChiralSetup => [originalPaper 322 "self-consistent chiral setup"]
  | .calculateChiralWardRoute => [originalPaper 323 "equations (10)-(11)"]
  | .establishChiralMass => [originalPaper 323 "pseudovector mass estimate"]
  | .stateInterpretationLocalSetup => [originalPaper 323 "homogeneous gauge quantum"]
  | .assembleInterpretationSetup => [originalPaper 323 "zero-momentum setup"]
  | .interpretRotatedVacuum => [originalPaper 323 "rotated-vacuum intermediate states"]
  | .establishInterpretation => [originalPaper 323 "nonvanishing zero-momentum effect"]
  | .assembleScopeSetup => [originalPaper 321 "phenomenological scope"]
  | .assessScope => [originalPaper 322 "no arbitrary-order proof"]
  | .establishScope => [originalPaper 323 "general-mechanism hope"]
  | .combineCompleteResult =>
      [originalPaper 321 "paper program", originalPaper 323 "conclusion"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Broken Symmetry and the Mass of Gauge Vector Mesons (1964)"
    sources := [originalPaper 321 "complete original paper, pp. 321-323"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

def brokenVacuumRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .brokenVacuum, kind := .assumedPhenomenologicalVacuum,
    dependsOn := [],
    steps := [.stateBrokenVacuumSetup, .assessBrokenVacuum,
      .establishBrokenVacuum], outputs := [.vacuumResult] }

def abelianRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .abelianMassGeneration, kind := .lowestOrderAbelianPolarization,
    dependsOn := [.brokenVacuum],
    steps := [.stateAbelianLocalSetup, .assembleAbelianSetup,
      .calculateAbelianPolarization,
      .establishAbelianMass, .retainPrintedAbelianFormulae],
    outputs := [.abelianResult, .abelianFormulae] }

def compactRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .compactGroupSelection, kind := .compactGeneratorSelection,
    dependsOn := [.brokenVacuum],
    steps := [.stateCompactLocalSetup, .assembleCompactSetup,
      .calculateCompactSelection,
      .establishCompactSelection, .retainPrintedCompactFormulae],
    outputs := [.compactResult, .compactFormulae] }

def chiralRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .chiralPseudovectorMass, kind := .chiralWardPseudovector,
    dependsOn := [],
    steps := [.stateChiralLocalSetup, .assembleChiralSetup,
      .calculateChiralWardRoute,
      .establishChiralMass], outputs := [.chiralResult] }

def interpretationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .rotatedVacuumInterpretation,
    kind := .rotatedVacuumMassInterpretation,
    dependsOn := [.compactGroupSelection],
    steps := [.stateInterpretationLocalSetup,
      .assembleInterpretationSetup, .interpretRotatedVacuum,
      .establishInterpretation], outputs := [.interpretationResult] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scopeAssessment, kind := .qualifiedPerturbativeScope,
    dependsOn := [.abelianMassGeneration, .compactGroupSelection,
      .chiralPseudovectorMass, .rotatedVacuumInterpretation],
    steps := [.assembleScopeSetup, .assessScope, .establishScope],
    outputs := [.scopeResult] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeAssessment, kind := .scopedSynthesis,
    dependsOn := [.brokenVacuum, .abelianMassGeneration,
      .compactGroupSelection, .chiralPseudovectorMass,
      .rotatedVacuumInterpretation, .scopeAssessment],
    steps := [.combineCompleteResult], outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [brokenVacuumRoute, abelianRoute, compactRoute, chiralRoute,
    interpretationRoute, scopeRoute, completeRoute]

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
    brokenVacuumRoute.dependsOn = [] ∧
      abelianRoute.dependsOn = [.brokenVacuum] ∧
      compactRoute.dependsOn = [.brokenVacuum] ∧
      chiralRoute.dependsOn = [] ∧
      interpretationRoute.dependsOn = [.compactGroupSelection] ∧
      scopeRoute.dependsOn =
        [.abelianMassGeneration, .compactGroupSelection,
          .chiralPseudovectorMass, .rotatedVacuumInterpretation] ∧
      completeRoute.dependsOn =
        [.brokenVacuum, .abelianMassGeneration,
          .compactGroupSelection, .chiralPseudovectorMass,
          .rotatedVacuumInterpretation, .scopeAssessment] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds brokenVacuumRoute = [] ∧
      routedArgument.routeDependencyIds abelianRoute =
        [.brokenVacuum] ∧
      routedArgument.routeDependencyIds compactRoute =
        [.brokenVacuum] ∧
      routedArgument.routeDependencyIds chiralRoute = [] ∧
      routedArgument.routeDependencyIds interpretationRoute =
        [.compactGroupSelection, .brokenVacuum] ∧
      routedArgument.routeDependencyIds scopeRoute =
        [.abelianMassGeneration, .compactGroupSelection,
          .chiralPseudovectorMass, .rotatedVacuumInterpretation,
          .brokenVacuum] ∧
      routedArgument.routeDependencyIds completeRoute =
        [.brokenVacuum, .abelianMassGeneration,
          .compactGroupSelection, .chiralPseudovectorMass,
          .rotatedVacuumInterpretation, .scopeAssessment] := by
  native_decide

-- These implication-shaped assessments, calculations, and interpretations
-- are applied by result steps; declaring them is not a consequence of the
-- antecedent setup they mention.
theorem calculation_and_bridge_contracts_are_independent_hypotheses :
    argument.stepRule? .assessBrokenVacuum =
        some ([], .vacuumAssessment) ∧
      argument.stepRule? .calculateAbelianPolarization =
        some ([], .abelianCalculation) ∧
      argument.stepRule? .calculateCompactSelection =
        some ([], .compactCalculation) ∧
      argument.stepRule? .calculateChiralWardRoute =
        some ([], .chiralCalculation) ∧
      argument.stepRule? .interpretRotatedVacuum =
        some ([], .interpretationBridge) ∧
      argument.stepRule? .assessScope =
        some ([], .scopeCalculation) := by
  decide

theorem local_setups_are_independent_hypotheses :
    argument.stepRule? .stateBrokenVacuumSetup =
        some ([], .vacuumSetup) ∧
      argument.stepRule? .stateAbelianLocalSetup =
        some ([], .abelianLocalSetup) ∧
      argument.stepRule? .stateCompactLocalSetup =
        some ([], .compactLocalSetup) ∧
      argument.stepRule? .stateChiralLocalSetup =
        some ([], .chiralLocalSetup) ∧
      argument.stepRule? .stateInterpretationLocalSetup =
        some ([], .interpretationLocalSetup) := by
  decide

theorem setup_assembly_steps_name_all_selected_inputs :
    argument.stepRule? .assembleAbelianSetup =
        some ([.vacuumResult, .abelianLocalSetup], .abelianSetup) ∧
      argument.stepRule? .assembleCompactSetup =
        some ([.vacuumResult, .compactLocalSetup], .compactSetup) ∧
      argument.stepRule? .assembleChiralSetup =
        some ([.chiralLocalSetup], .chiralSetup) ∧
      argument.stepRule? .assembleInterpretationSetup =
        some ([.compactResult, .interpretationLocalSetup],
          .interpretationSetup) ∧
      argument.stepRule? .assembleScopeSetup =
        some ([.abelianResult, .compactResult, .chiralResult,
          .interpretationResult], .scopeSetup) := by
  decide

theorem result_steps_apply_selected_setups_and_contracts :
    argument.stepRule? .establishBrokenVacuum =
        some ([.vacuumSetup, .vacuumAssessment], .vacuumResult) ∧
      argument.stepRule? .establishAbelianMass =
        some ([.abelianSetup, .abelianCalculation], .abelianResult) ∧
      argument.stepRule? .retainPrintedAbelianFormulae =
        some ([.abelianResult], .abelianFormulae) ∧
        argument.stepRule? .establishCompactSelection =
          some ([.compactSetup, .compactCalculation], .compactResult) ∧
          argument.stepRule? .retainPrintedCompactFormulae =
            some ([.compactResult], .compactFormulae) ∧
            argument.stepRule? .establishChiralMass =
              some ([.chiralSetup, .chiralCalculation], .chiralResult) ∧
              argument.stepRule? .establishInterpretation =
                some ([.interpretationSetup, .interpretationBridge],
                  .interpretationResult) ∧
                argument.stepRule? .establishScope =
                  some ([.scopeSetup, .scopeCalculation], .scopeResult) ∧
                  argument.stepRule? .combineCompleteResult =
                    some ([.vacuumResult, .abelianResult, .compactResult,
                      .chiralResult, .interpretationResult, .scopeResult],
                      .completeResult) := by
  decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .abelianSetup .establishBrokenVacuum ∧
      argument.ClaimReliesOnStep
        .compactSetup .establishBrokenVacuum ∧
      argument.ClaimReliesOnStep
        .interpretationSetup .establishCompactSelection ∧
      argument.ClaimReliesOnStep
        .scopeSetup .establishAbelianMass ∧
      argument.ClaimReliesOnStep
        .scopeSetup .establishCompactSelection ∧
      argument.ClaimReliesOnStep
        .scopeSetup .establishChiralMass ∧
      argument.ClaimReliesOnStep
        .scopeSetup .establishInterpretation ∧
      argument.ClaimReliesOnStep
        .completeResult .establishBrokenVacuum ∧
      argument.ClaimReliesOnStep
        .completeResult .establishAbelianMass ∧
      argument.ClaimReliesOnStep
        .completeResult .establishCompactSelection ∧
      argument.ClaimReliesOnStep
        .completeResult .establishChiralMass ∧
      argument.ClaimReliesOnStep
        .completeResult .establishInterpretation ∧
      argument.ClaimReliesOnStep
        .completeResult .establishScope := by
  native_decide

theorem abelian_result_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .abelianResult .controlledApproximation := by
  decide

theorem interpretation_result_retains_interpretive_status :
    argument.ClaimReliesOnJustification
      .interpretationResult .interpretiveInference := by
  decide

theorem scope_result_retains_open_and_expected_status :
    argument.ClaimReliesOnJustification .scopeResult .openObligation ∧
      argument.ClaimReliesOnJustification
        .scopeResult .authorExpectation := by
  decide

theorem complete_result_retains_approximate_interpretive_open_and_expected_inputs :
    argument.ClaimReliesOnJustification
        .completeResult .controlledApproximation ∧
      argument.ClaimReliesOnJustification
          .completeResult .interpretiveInference ∧
        argument.ClaimReliesOnJustification
            .completeResult .openObligation ∧
          argument.ClaimReliesOnJustification
            .completeResult .authorExpectation := by
  decide

end PhysicsLogic.Papers.EnglertBrout1964
