import PhysicsLogic.Logic.Route

/-!
# Kosterlitz-Thouless 1973 Source Map

Original-paper provenance and the checked dependency graph for the planar-spin,
neutral-vortex, iterated-dielectric, conventional-order, and metastability
arguments. The physical propositions live in the primary Lean module.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.KosterlitzThouless1973

open PhysicsLogic.Logic

inductive Atom where
  | sourceScopeHolds
  | vortexDataHold
  | microscopicVortexSetupHolds
  | screeningInputsHold
  | originalScreeningEquationDataHold
  | screeningPhaseReadoutsHold
  | correlationInputsHold
  | sourceCorrelationFactorizationHolds
  | conventionalOrderSuppressionHolds
  | solidDislocationContourCriterionHolds
  | chargedSuperfluidExceptionHolds
  | heisenbergWindingExceptionHolds
  | windingBarrierCalculationHolds
  | logarithmicWindingBarrierFormulaHolds
  | completeKTConclusionHolds
deriving DecidableEq, Repr

inductive ClaimId where
  | sourceScope
  | vortexData
  | microscopicVortexSetup
  | screeningInputs
  | originalScreeningEquation
  | screeningPhaseReadouts
  | correlationInputs
  | sourceCorrelationFactorization
  | conventionalOrderSuppression
  | solidDislocationContourCriterion
  | chargedSuperfluidException
  | heisenbergWindingException
  | windingBarrierCalculation
  | logarithmicWindingBarrierFormula
  | completeKTConclusion
deriving DecidableEq, Repr

inductive StepId where
  | stateSourceScope
  | stateVortexData
  | deriveMicroscopicVortexSetup
  | supplyScreeningInputs
  | deriveOriginalScreeningEquation
  | deriveScreeningPhaseReadouts
  | supplyCorrelationInputs
  | deriveSourceCorrelationFactorization
  | deriveConventionalOrderSuppression
  | deriveSolidDislocationContourCriterion
  | deriveChargedSuperfluidException
  | deriveHeisenbergWindingException
  | supplyWindingBarrierCalculation
  | deriveLogarithmicWindingBarrierFormula
  | deriveCompleteKTConclusion
deriving DecidableEq, Repr

inductive RouteId where
  | microscopicVortexSetup
  | screeningTransition
  | correlationAndOrder
  | physicalScopeQualifications
  | completePhysicalConclusion
deriving DecidableEq, Repr

inductive RouteKind where
  | planarSpinAndNeutralVortexConstruction
  | iteratedDielectricPhaseClassification
  | spinWaveAndOrdinaryOrderSuppression
  | solidScalingAndTopologicalExceptions
  | topologicalTransitionAndMetastability
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "J. M. Kosterlitz and D. J. Thouless, Ordering, metastability and phase transitions in two-dimensional systems, Journal of Physics C 6, 1181-1203 (1973)"
    locator := locator ++ ": " ++ description
    relation := relation }

def pages
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  originalPaper ("journal " ++ locator) description relation

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .sourceScope .sourceScopeHolds .setupPremise
      [pages "pp. 1181-1185"
        "select the positive-temperature two-dimensional finite-core domain, ferromagnetic exchange, and logarithmic-charge scope"],
    paperClaim .vortexData .vortexDataHold .setupPremise
      [pages "pp. 1182-1185, 1191-1193, equations (4), (42)-(50)"
        "retain the nearest-neighbour planar-spin Hamiltonian, harmonic angular energy, integer phase winding, quantized circulation, local irrotationality away from vortex cores, integer neutral vortex gas, and actual vortex-antivortex pair"],
    paperClaim .microscopicVortexSetup .microscopicVortexSetupHolds
      .intermediate
      [pages "pp. 1182-1185, 1191-1193"
        "combine the finite-core scope with the planar-spin and neutral-vortex setup used by both temperature branches"
        .reconstructedStep],
    paperClaim .screeningInputs .screeningInputsHold .intermediate
      [pages "pp. 1184-1189, equations (7)-(22)"
        "supply the dilute neutral-gas reduction, bound dipole shell, nonnegative density and polarizability, susceptibility, dielectric response, renormalized binding, original equation (19), coefficient freezing and rescaling to equation (21) on its own continuation domain, branch classification, and the separate bound and dissociation interpretation bridges"
        .reconstructedStep],
    paperClaim .originalScreeningEquation .originalScreeningEquationDataHold
      .intermediate
      [pages "pp. 1185-1187, equations (14), (19), (20)"
        "retain the exact pair polarizability, radius-indexed dielectric evaluated at r0 exp(x), core boundary at physical radius r0, dilute-pair expansion, and original equation (19), without replacing them by a later recursion"
        .reconstructedStep],
    paperClaim .screeningPhaseReadouts .screeningPhaseReadoutsHold
      .mainConclusion
      [pages "pp. 1187-1189, 1193-1195, 1200-1202, equations (21)-(22), Figure A1"
        "obtain a finite low-temperature approximate screening trajectory and a negative high-temperature continuation; retain the rescaling and equation (21) on its domain, interpret the reported runaway as failure of the approximation rather than physical y below minus four, and use separate bridges to bound and unbound vortex phases and loss of rigidity"
        .reconstructedStep],
    paperClaim .correlationInputs .correlationInputsHold .intermediate
      [pages "pp. 1191-1195, equations (53), (59)-(61)"
        "supply the shared spin-wave algebraic-correlation-decay channel, vortex-factor limit, correlation factorization, ordinary-order suppression, and spontaneous-limit identification"
        .reconstructedStep],
    paperClaim .sourceCorrelationFactorization
      .sourceCorrelationFactorizationHolds .intermediate
      [pages "pp. 1192-1194, equations (53), (59)-(61)"
        "separate the spin-wave power law, the vortex-factor limit, and the paper's independent spin-wave/vortex correlation factorization"
        .reconstructedStep],
    paperClaim .conventionalOrderSuppression
      .conventionalOrderSuppressionHolds .mainConclusion
      [pages "pp. 1191-1195"
        "exclude conventional two-point and spontaneous magnetic order while retaining the possibility of finite topological rigidity below the transition"],
    paperClaim .solidDislocationContourCriterion
      .solidDislocationContourCriterionHolds .mainConclusion
      [pages "p. 1182"
        "distinguish free-dislocation contour failure proportional to L from bound-pair contour failure proportional to sqrt(L r)"],
    paperClaim .chargedSuperfluidException
      .chargedSuperfluidExceptionHolds .mainConclusion
      [pages "pp. 1182, 1198"
        "exclude a charged superfluid because finite magnetic penetration depth makes isolated-flux-line energy finite while positional entropy still grows"],
    paperClaim .heisenbergWindingException
      .heisenbergWindingExceptionHolds .mainConclusion
      [pages "pp. 1198-1200"
        "contract planar phase winding through the third Heisenberg spin component and retain the bounded order-one topological barrier"],
    paperClaim .windingBarrierCalculation
      .windingBarrierCalculationHolds .intermediate
      [pages "pp. 1197-1198"
        "supply the separate positive-coefficient logarithmic vortex-pair winding-barrier argument for metastability in the bound-vortex phase"
        .reconstructedStep],
    paperClaim .logarithmicWindingBarrierFormula
      .logarithmicWindingBarrierFormulaHolds .intermediate
      [pages "pp. 1197-1199"
        "derive the positive logarithmic vortex-pair winding barrier only after establishing the bound-vortex phase"
        .reconstructedStep],
    paperClaim .completeKTConclusion .completeKTConclusionHolds
      .mainConclusion
      [pages "pp. 1181-1203"
        "assemble neutral quantized vortices, the bound-to-unbound transition, absent conventional order, surviving low-temperature rigidity, solid contour scaling, charged-superfluid and Heisenberg exclusions, and qualified thermodynamic metastability"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateSourceScope, premises := [], conclusion := .sourceScope,
      inference := .introduce, justification := .physicalPrinciple },
    { id := .stateVortexData, premises := [], conclusion := .vortexData,
      inference := .introduce, justification := .controlledApproximation },
    { id := .deriveMicroscopicVortexSetup,
      premises := [.sourceScope, .vortexData],
      conclusion := .microscopicVortexSetup,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .supplyScreeningInputs, premises := [],
      conclusion := .screeningInputs,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveOriginalScreeningEquation,
      premises := [.microscopicVortexSetup, .screeningInputs],
      conclusion := .originalScreeningEquation,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveScreeningPhaseReadouts,
      premises :=
        [.microscopicVortexSetup, .screeningInputs,
          .originalScreeningEquation],
      conclusion := .screeningPhaseReadouts,
      inference := .logicalComposition,
      justification := .interpretiveInference },
    { id := .supplyCorrelationInputs, premises := [],
      conclusion := .correlationInputs,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveSourceCorrelationFactorization,
      premises := [.correlationInputs],
      conclusion := .sourceCorrelationFactorization,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveConventionalOrderSuppression,
      premises :=
        [.microscopicVortexSetup, .correlationInputs,
          .sourceCorrelationFactorization],
      conclusion := .conventionalOrderSuppression,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveSolidDislocationContourCriterion,
      premises := [.microscopicVortexSetup],
      conclusion := .solidDislocationContourCriterion,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveChargedSuperfluidException,
      premises := [.microscopicVortexSetup],
      conclusion := .chargedSuperfluidException,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveHeisenbergWindingException,
      premises := [.microscopicVortexSetup],
      conclusion := .heisenbergWindingException,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .supplyWindingBarrierCalculation, premises := [],
      conclusion := .windingBarrierCalculation,
      inference := .computation, justification := .paperDerivation },
    { id := .deriveLogarithmicWindingBarrierFormula,
      premises := [.screeningPhaseReadouts, .windingBarrierCalculation],
      conclusion := .logarithmicWindingBarrierFormula,
      inference := .logicalComposition, justification := .paperDerivation },
    { id := .deriveCompleteKTConclusion,
      premises :=
        [.microscopicVortexSetup, .screeningPhaseReadouts,
          .conventionalOrderSuppression, .solidDislocationContourCriterion,
          .chargedSuperfluidException, .heisenbergWindingException,
          .windingBarrierCalculation, .logarithmicWindingBarrierFormula],
      conclusion := .completeKTConclusion,
      inference := .logicalComposition,
      justification := .interpretiveInference }
  ]

def stepSources : StepId -> List SourceRef
  | .stateSourceScope =>
      [pages "pp. 1181-1185" "state the finite-core two-dimensional scope"]
  | .stateVortexData =>
      [pages "pp. 1182-1185, 1191-1193, equations (4), (42)-(50)"
        "state the planar-spin, harmonic, integer phase-winding, quantized-circulation, locally irrotational, and neutral unit-vortex data"]
  | .deriveMicroscopicVortexSetup =>
      [pages "pp. 1182-1185, 1191-1193"
        "assemble the scoped microscopic vortex setup"
        .reconstructedStep]
  | .supplyScreeningInputs =>
      [pages "pp. 1184-1189, equations (7)-(22)"
        "apply dilute-pair linear response, susceptibility and dielectric screening, the original equation (19), solution classification, and physical phase bridges"
        .reconstructedStep]
  | .deriveOriginalScreeningEquation =>
      [pages "pp. 1185-1187, equations (14), (19), (20)"
        "extract the physical dielectric variable, finite-core boundary, dilute-pair scope, pair polarizability, and original screening equation"
        .reconstructedStep]
  | .deriveScreeningPhaseReadouts =>
      [pages "pp. 1188-1189, 1193-1195"
        "derive the bound and dissociated branches with their distinct rigidity readouts"
        .reconstructedStep]
  | .supplyCorrelationInputs =>
      [pages "pp. 1191-1195, equations (53), (59)-(61)"
        "supply the spin-wave, factorization, and ordinary-order inputs"
        .reconstructedStep]
  | .deriveSourceCorrelationFactorization =>
      [pages "pp. 1192-1194, equations (53), (59)-(61)"
        "extract the distinct spin-wave power law, vortex-factor limit, and factorized full correlation"
        .reconstructedStep]
  | .deriveConventionalOrderSuppression =>
      [pages "pp. 1191-1195"
        "derive conventional-order suppression without discarding topological rigidity"
        .reconstructedStep]
  | .deriveSolidDislocationContourCriterion =>
      [pages "p. 1182"
        "compare the free-dislocation L scaling with the bound-pair sqrt(L r) scaling"
        .reconstructedStep]
  | .deriveChargedSuperfluidException =>
      [pages "p. 1198"
        "deduce that finite screened vortex energy loses to positional entropy at every positive temperature"
        .reconstructedStep]
  | .deriveHeisenbergWindingException =>
      [pages "pp. 1198-1200"
        "contract planar winding through the third spin component and reject its bounded barrier as thermodynamic protection"
        .reconstructedStep]
  | .supplyWindingBarrierCalculation =>
      [pages "pp. 1197-1198"
        "supply the positive-coefficient logarithmic vortex-pair winding-barrier calculation"
        .reconstructedStep]
  | .deriveLogarithmicWindingBarrierFormula =>
      [pages "pp. 1197-1199"
        "apply the separate barrier calculation to the established bound-vortex phase"
        .reconstructedStep]
  | .deriveCompleteKTConclusion =>
      [pages "pp. 1181-1203"
        "assemble the transition, order, solid scaling, charged and Heisenberg exclusions, and qualified metastability conclusions"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def microscopicRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .microscopicVortexSetup,
    kind := .planarSpinAndNeutralVortexConstruction,
    dependsOn := [],
    steps :=
      [.stateSourceScope, .stateVortexData, .deriveMicroscopicVortexSetup],
    outputs := [.sourceScope, .vortexData, .microscopicVortexSetup] }

def screeningRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .screeningTransition,
    kind := .iteratedDielectricPhaseClassification,
    dependsOn := [.microscopicVortexSetup],
    steps := [.supplyScreeningInputs, .deriveOriginalScreeningEquation,
      .deriveScreeningPhaseReadouts],
    outputs :=
      [.screeningInputs, .originalScreeningEquation,
        .screeningPhaseReadouts] }

def correlationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .correlationAndOrder,
    kind := .spinWaveAndOrdinaryOrderSuppression,
    dependsOn := [.microscopicVortexSetup],
    steps :=
      [.supplyCorrelationInputs, .deriveSourceCorrelationFactorization,
        .deriveConventionalOrderSuppression],
    outputs :=
      [.correlationInputs, .sourceCorrelationFactorization,
        .conventionalOrderSuppression] }

def qualificationRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .physicalScopeQualifications,
    kind := .solidScalingAndTopologicalExceptions,
    dependsOn := [.microscopicVortexSetup],
    steps :=
      [.deriveSolidDislocationContourCriterion,
        .deriveChargedSuperfluidException, .deriveHeisenbergWindingException],
    outputs :=
      [.solidDislocationContourCriterion, .chargedSuperfluidException,
        .heisenbergWindingException] }

def completeRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completePhysicalConclusion,
    kind := .topologicalTransitionAndMetastability,
    dependsOn :=
      [.screeningTransition, .correlationAndOrder,
        .physicalScopeQualifications],
    steps :=
      [.supplyWindingBarrierCalculation,
        .deriveLogarithmicWindingBarrierFormula, .deriveCompleteKTConclusion],
    outputs :=
      [.windingBarrierCalculation, .logarithmicWindingBarrierFormula,
        .completeKTConclusion] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [microscopicRoute, screeningRoute, correlationRoute, qualificationRoute,
    completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Kosterlitz-Thouless vortex transition and metastability (1973)"
    sources :=
      [originalPaper "complete original article, journal pp. 1181-1203"
        "primary source"]
    claims := claims
    steps := steps
    mainConclusion := .completeKTConclusion }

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
    microscopicRoute.dependsOn = [] /\
      screeningRoute.dependsOn = [.microscopicVortexSetup] /\
        correlationRoute.dependsOn = [.microscopicVortexSetup] /\
          qualificationRoute.dependsOn = [.microscopicVortexSetup] /\
            completeRoute.dependsOn =
              [.screeningTransition, .correlationAndOrder,
                .physicalScopeQualifications] := by
  native_decide

theorem original_source_inputs_are_independent_hypotheses :
    argument.stepRule? .stateSourceScope = some ([], .sourceScope) /\
      argument.stepRule? .stateVortexData = some ([], .vortexData) /\
        argument.stepRule? .supplyScreeningInputs =
          some ([], .screeningInputs) /\
          argument.stepRule? .supplyCorrelationInputs =
            some ([], .correlationInputs) /\
            argument.stepRule? .supplyWindingBarrierCalculation =
              some ([], .windingBarrierCalculation) := by
  native_decide

theorem result_steps_apply_exact_physical_predecessors :
    argument.stepRule? .deriveMicroscopicVortexSetup =
        some ([.sourceScope, .vortexData], .microscopicVortexSetup) /\
      argument.stepRule? .deriveScreeningPhaseReadouts =
        some
          ([.microscopicVortexSetup, .screeningInputs,
            .originalScreeningEquation],
            .screeningPhaseReadouts) /\
        argument.stepRule? .deriveConventionalOrderSuppression =
          some
            ([.microscopicVortexSetup, .correlationInputs,
              .sourceCorrelationFactorization],
              .conventionalOrderSuppression) /\
          argument.stepRule? .deriveCompleteKTConclusion =
            some
              ([.microscopicVortexSetup, .screeningPhaseReadouts,
                .conventionalOrderSuppression,
                .solidDislocationContourCriterion,
                .chargedSuperfluidException, .heisenbergWindingException,
                .windingBarrierCalculation,
                .logarithmicWindingBarrierFormula],
                .completeKTConclusion) := by
  native_decide

theorem screening_and_order_are_independent_downstream_routes :
    screeningRoute.dependsOn = [.microscopicVortexSetup] /\
      correlationRoute.dependsOn = [.microscopicVortexSetup] /\
        ¬screeningRoute.dependsOn.contains .correlationAndOrder /\
          ¬correlationRoute.dependsOn.contains .screeningTransition := by
  native_decide

end PhysicsLogic.Papers.KosterlitzThouless1973
