import PhysicsLogic.Logic.Route

/-!
# Zwanzig 1973 Source Map

Auxiliary provenance and dependency order for the proposition-valued semantics
in `PhysicsLogic.Papers.Zwanzig1973`. Calculation and interpretation contracts
are recorded as independent hypotheses and are applied only to the source
inputs they explicitly require.
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace PhysicsLogic.Papers.Zwanzig1973

open PhysicsLogic.Logic

inductive Atom where
  | generalizedDynamicsSetup
  | conservationCalculation
  | conservationResult
  | hamiltonianEmbeddingAssessment
  | generalizedDynamicsResult
  | quadraticBathSetup
  | bathLinearityCalculation
  | quadraticBathResult
  | bathTrajectorySetup
  | bathTrajectoryCalculation
  | bathTrajectoryResult
  | eliminationSetup
  | eliminationCalculation
  | eliminationResult
  | noiseSetup
  | canonicalBathCalculation
  | canonicalBathResult
  | noiseCalculation
  | noiseResult
  | particleExampleSetup
  | particleEquationCalculation
  | particleEquationResult
  | particleNoiseCalculation
  | particleExampleResult
  | continuumSetup
  | continuumKernelCalculation
  | continuumKernelResult
  | recurrenceAssessment
  | continuumResult
  | markovSetup
  | markovCalculation
  | markovResult
  | scopeSetup
  | scopeAssessment
  | scopeResult
  | completeResult
deriving DecidableEq, Repr

inductive ClaimId where
  | generalizedDynamicsSetup
  | conservationCalculation
  | conservationResult
  | hamiltonianEmbeddingAssessment
  | generalizedDynamicsResult
  | quadraticBathSetup
  | bathLinearityCalculation
  | quadraticBathResult
  | bathTrajectorySetup
  | bathTrajectoryCalculation
  | bathTrajectoryResult
  | eliminationSetup
  | eliminationCalculation
  | eliminationResult
  | noiseSetup
  | canonicalBathCalculation
  | canonicalBathResult
  | noiseCalculation
  | noiseResult
  | particleExampleSetup
  | particleEquationCalculation
  | particleEquationResult
  | particleNoiseCalculation
  | particleExampleResult
  | continuumSetup
  | continuumKernelCalculation
  | continuumKernelResult
  | recurrenceAssessment
  | continuumResult
  | markovSetup
  | markovCalculation
  | markovResult
  | scopeSetup
  | scopeAssessment
  | scopeResult
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateGeneralizedDynamicsSetup
  | supplyConservationCalculation
  | deriveConservationResult
  | supplyHamiltonianEmbeddingAssessment
  | deriveGeneralizedDynamicsResult
  | stateQuadraticBathSetup
  | supplyBathLinearityCalculation
  | deriveQuadraticBathResult
  | stateBathTrajectorySetup
  | supplyBathTrajectoryCalculation
  | deriveBathTrajectoryResult
  | stateEliminationSetup
  | supplyEliminationCalculation
  | deriveEliminationResult
  | stateNoiseSetup
  | supplyCanonicalBathCalculation
  | deriveCanonicalBathResult
  | supplyNoiseCalculation
  | deriveNoiseResult
  | stateParticleExampleSetup
  | supplyParticleEquationCalculation
  | deriveParticleEquationResult
  | supplyParticleNoiseCalculation
  | deriveParticleExampleResult
  | stateContinuumSetup
  | supplyContinuumKernelCalculation
  | deriveContinuumKernelResult
  | supplyRecurrenceAssessment
  | deriveContinuumResult
  | stateMarkovSetup
  | supplyMarkovCalculation
  | deriveMarkovResult
  | stateScopeSetup
  | supplyScopeAssessment
  | deriveScopeResult
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | harmonicBathElimination
  | canonicalNoiseRelation
  | particleHamiltonianExample
  | continuumBathApproximation
  | markovApproximation
  | scopeQualification
  | completeAssessment
deriving DecidableEq, Repr

inductive RouteKind where
  | exactGeneralizedBathElimination
  | canonicalFluctuationDissipation
  | exactParticleHamiltonianSpecialization
  | debyeContinuumKernel
  | slowSystemMarkovApproximation
  | exactAndApproximateScope
  | completePaperSynthesis
deriving DecidableEq, Repr

def originalPaper
    (pages : String) (description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "R. Zwanzig, Nonlinear Generalized Langevin Equations, Journal of Statistical Physics 9 (1973) 215-220"
    locator := "journal pp. " ++ pages ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (pages : String) (description : String)
    (relation : SourceRelation := .directStatement) : Claim ClaimId Atom :=
  { id := id
    formula := .atom atom
    role := role
    sources := [originalPaper pages description relation] }

def claims : List (Claim ClaimId Atom) :=
  [paperClaim .generalizedDynamicsSetup .generalizedDynamicsSetup
      .setupPremise "216"
      "system and bath variables, decomposed energy, antisymmetric structure matrices, and generalized equations (1)-(3)"
      .normalizedStatement,
   paperClaim .conservationCalculation .conservationCalculation .intermediate
      "216" "antisymmetry calculation establishing conservation of H"
      .reconstructedStep,
   paperClaim .conservationResult .conservationResult .intermediate "216"
      "total H is a constant of motion",
   paperClaim .hamiltonianEmbeddingAssessment .hamiltonianEmbeddingAssessment
      .intermediate "216"
      "Hamiltonian equations embed in the generalized form, which does not require an explicit coordinate-momentum split"
      .normalizedStatement,
   paperClaim .generalizedDynamicsResult .generalizedDynamicsResult
      .intermediate "216" "established conservative generalized dynamics",

   paperClaim .quadraticBathSetup .quadraticBathSetup .setupPremise "216-217"
      "arbitrary system energy, symmetric nonsingular K, arbitrary shift a(X), and shifted quadratic harmonic bath (5)-(6)"
      .normalizedStatement,
   paperClaim .bathLinearityCalculation .bathLinearityCalculation .intermediate
      "217" "calculate that the bath equation is linear for a given system history"
      .reconstructedStep,
   paperClaim .quadraticBathResult .quadraticBathResult .intermediate "217"
      "the specially shifted quadratic bath has linear driven dynamics",

   paperClaim .bathTrajectorySetup .bathTrajectorySetup .setupPremise "217"
      "treat the time dependence of the system variables as known",
   paperClaim .bathTrajectoryCalculation .bathTrajectoryCalculation
      .intermediate "217"
      "solve the inhomogeneous bath equation and integrate by parts in equations (7)-(8)"
      .reconstructedStep,
   paperClaim .bathTrajectoryResult .bathTrajectoryResult .intermediate "217"
      "bath trajectory separates initial bath data from system history",

   paperClaim .eliminationSetup .eliminationSetup .setupPremise "217"
      "define system drift and coupling-gradient matrix and rewrite the system equation (9)-(12)"
      .normalizedStatement,
   paperClaim .eliminationCalculation .eliminationCalculation .intermediate
      "217-218"
      "substitute the integrated bath trajectory, calculate the history integral, define the initial-data force (13)-(14), and retain the componentwise equation (19)"
      .reconstructedStep,
   paperClaim .eliminationResult .eliminationResult .mainConclusion "217-218"
      "obtain exact system dynamics with a derivative, causal A W L W-transpose history action, and A W F initial-data noise action in equation (19), retaining the generator, shifted initial force (14), and common matrix kernel (17)",

   paperClaim .noiseSetup .noiseSetup .setupPremise "218"
      "hold the initial system state fixed and select the conditional canonical bath distribution (15), with the positive quadratic energy needed for its normalizability"
      .normalizedStatement,
   paperClaim .canonicalBathCalculation .canonicalBathCalculation .intermediate
      "218" "calculate the initial bath mean and covariance (16)"
      .reconstructedStep,
   paperClaim .canonicalBathResult .canonicalBathResult .intermediate "218"
      "canonical bath mean equals the shift and covariance is temperature times the inverse quadratic form",
   paperClaim .noiseCalculation .noiseCalculation .intermediate "218"
      "use Gaussian linearity and matrix identity (18) to calculate the componentwise noise mean and covariance (17)"
      .reconstructedStep,
   paperClaim .noiseResult .noiseResult .mainConclusion "218"
      "Gaussian zero-mean noise has componentwise covariance kT times the friction kernel, identified as fluctuation-dissipation, with the initial covariance (16) and matrix identity (18) retained",

   paperClaim .particleExampleSetup .particleExampleSetup .setupPremise "219"
      "particle coordinate and momentum, kinetic-plus-potential energy, unit-mass oscillators, and coordinate-linear shifted coupling (20)-(21)"
      .normalizedStatement,
   paperClaim .particleEquationCalculation .particleEquationCalculation
      .intermediate "219"
      "derive the exact particle equation and discrete oscillator kernel (22)-(23)"
      .reconstructedStep,
   paperClaim .particleEquationResult .particleEquationResult .intermediate
      "219"
      "exact non-Markovian particle equation has momentum-linear friction and arbitrary nonlinear conservative force, retaining the derivative, causal integral, and finite cosine sum in (22)-(23)",
   paperClaim .particleNoiseCalculation .particleNoiseCalculation .intermediate
      "219" "specialize the canonical noise-memory calculation to equation (24)"
      .reconstructedStep,
   paperClaim .particleExampleResult .particleExampleResult .mainConclusion
      "219" "complete exact particle-plus-oscillator specialization",

   paperClaim .continuumSetup .continuumSetup .setupPremise "219-220"
      "many oscillators, continuous Debye spectrum with cutoff, and equal N^(-1/2)-scaled couplings (25), (27)"
      .normalizedStatement,
   paperClaim .continuumKernelCalculation .continuumKernelCalculation
      .intermediate "220"
      "replace the oscillator sum by the continuum integral and calculate the sinc kernel (26), (28)"
      .reconstructedStep,
   paperClaim .continuumKernelResult .continuumKernelResult .intermediate "220"
      "continuum Debye bath yields the displayed sinc friction kernel, retaining the printed cutoff-squared convention in (25) and (28), not an assumed normalized density",
   paperClaim .recurrenceAssessment .recurrenceAssessment .intermediate
      "219-220"
      "assess the continuum replacement as an approximation whose serious effect is removal of very-long-time Poincare recurrences"
      .normalizedStatement,
   paperClaim .continuumResult .continuumResult .mainConclusion "219-220"
      "qualified continuum-bath kernel and recurrence result",

   paperClaim .markovSetup .markovSetup .setupPremise "220"
      "assume system momentum varies slowly on the inverse-cutoff time scale",
   paperClaim .markovCalculation .markovCalculation .intermediate "220"
      "replace the sinc kernel by a delta kernel and derive equation (30) from equations (29)-(30)"
      .reconstructedStep,
   paperClaim .markovResult .markovResult .mainConclusion "220"
      "approximately Markovian but nonlinear Langevin equation, retaining the two-sided delta-kernel action, printed friction coefficient (29), and distinct local dynamics (30)",

   paperClaim .scopeSetup .scopeSetup .setupPremise "215-220"
      "retain exact elimination, canonical noise, particle, continuum, and Markov outputs",
   paperClaim .scopeAssessment .scopeAssessment .intermediate "215-220"
      "separate arbitrary system nonlinearity from special bath assumptions, exact non-Markov dynamics from approximate localization, Mori's linearized near-equilibrium contrast, and the deferred quartic example"
      .normalizedStatement,
   paperClaim .scopeResult .scopeResult .mainConclusion "215-220"
      "qualified exact and approximate scope",
   paperClaim .completeResult .completeResult .mainConclusion "215-220"
      "complete nonlinear generalized-Langevin argument"]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [{ id := .stateGeneralizedDynamicsSetup, premises := [],
     conclusion := .generalizedDynamicsSetup, inference := .introduce,
     justification := .physicalPrinciple },
   { id := .supplyConservationCalculation, premises := [],
     conclusion := .conservationCalculation, inference := .computation,
     justification := .paperDerivation },
   { id := .deriveConservationResult,
     premises := [.generalizedDynamicsSetup, .conservationCalculation],
     conclusion := .conservationResult, inference := .logicalComposition,
     justification := .paperDerivation },
   { id := .supplyHamiltonianEmbeddingAssessment, premises := [],
     conclusion := .hamiltonianEmbeddingAssessment,
     inference := .logicalComposition,
     justification := .interpretiveInference },
   { id := .deriveGeneralizedDynamicsResult,
     premises := [.generalizedDynamicsSetup, .conservationResult,
       .hamiltonianEmbeddingAssessment],
     conclusion := .generalizedDynamicsResult,
     inference := .logicalComposition, justification := .paperDerivation },

   { id := .stateQuadraticBathSetup,
     premises := [.generalizedDynamicsResult],
     conclusion := .quadraticBathSetup, inference := .introduce,
     justification := .physicalPrinciple },
   { id := .supplyBathLinearityCalculation, premises := [],
     conclusion := .bathLinearityCalculation, inference := .computation,
     justification := .paperDerivation },
   { id := .deriveQuadraticBathResult,
     premises := [.quadraticBathSetup, .bathLinearityCalculation],
     conclusion := .quadraticBathResult, inference := .logicalComposition,
     justification := .paperDerivation },

   { id := .stateBathTrajectorySetup,
     premises := [.quadraticBathResult], conclusion := .bathTrajectorySetup,
     inference := .introduce, justification := .physicalPrinciple },
   { id := .supplyBathTrajectoryCalculation, premises := [],
     conclusion := .bathTrajectoryCalculation, inference := .computation,
     justification := .paperDerivation },
   { id := .deriveBathTrajectoryResult,
     premises := [.bathTrajectorySetup, .bathTrajectoryCalculation],
     conclusion := .bathTrajectoryResult, inference := .logicalComposition,
     justification := .paperDerivation },

   { id := .stateEliminationSetup, premises := [.bathTrajectoryResult],
     conclusion := .eliminationSetup, inference := .introduce,
     justification := .physicalPrinciple },
   { id := .supplyEliminationCalculation, premises := [],
     conclusion := .eliminationCalculation, inference := .computation,
     justification := .paperDerivation },
   { id := .deriveEliminationResult,
     premises := [.eliminationSetup, .eliminationCalculation],
     conclusion := .eliminationResult, inference := .logicalComposition,
     justification := .paperDerivation },

   { id := .stateNoiseSetup, premises := [.eliminationResult],
     conclusion := .noiseSetup, inference := .introduce,
     justification := .physicalPrinciple },
   { id := .supplyCanonicalBathCalculation, premises := [],
     conclusion := .canonicalBathCalculation, inference := .computation,
     justification := .paperDerivation },
   { id := .deriveCanonicalBathResult,
     premises := [.noiseSetup, .canonicalBathCalculation],
     conclusion := .canonicalBathResult, inference := .logicalComposition,
     justification := .paperDerivation },
   { id := .supplyNoiseCalculation, premises := [],
     conclusion := .noiseCalculation, inference := .computation,
     justification := .paperDerivation },
   { id := .deriveNoiseResult,
     premises := [.noiseSetup, .canonicalBathResult, .noiseCalculation],
     conclusion := .noiseResult, inference := .logicalComposition,
     justification := .paperDerivation },

   { id := .stateParticleExampleSetup, premises := [.noiseResult],
     conclusion := .particleExampleSetup, inference := .introduce,
     justification := .physicalPrinciple },
   { id := .supplyParticleEquationCalculation, premises := [],
     conclusion := .particleEquationCalculation, inference := .computation,
     justification := .paperDerivation },
   { id := .deriveParticleEquationResult,
     premises := [.particleExampleSetup, .particleEquationCalculation],
     conclusion := .particleEquationResult,
     inference := .logicalComposition, justification := .paperDerivation },
   { id := .supplyParticleNoiseCalculation, premises := [],
     conclusion := .particleNoiseCalculation, inference := .computation,
     justification := .paperDerivation },
   { id := .deriveParticleExampleResult,
     premises := [.particleExampleSetup, .particleEquationResult,
       .particleNoiseCalculation],
     conclusion := .particleExampleResult, inference := .logicalComposition,
     justification := .paperDerivation },

   { id := .stateContinuumSetup, premises := [.particleExampleResult],
     conclusion := .continuumSetup, inference := .introduce,
     justification := .controlledApproximation },
   { id := .supplyContinuumKernelCalculation, premises := [],
     conclusion := .continuumKernelCalculation, inference := .approximation,
     justification := .controlledApproximation },
   { id := .deriveContinuumKernelResult,
     premises := [.continuumSetup, .continuumKernelCalculation],
     conclusion := .continuumKernelResult,
     inference := .logicalComposition,
     justification := .controlledApproximation },
   { id := .supplyRecurrenceAssessment, premises := [],
     conclusion := .recurrenceAssessment,
     inference := .logicalComposition,
     justification := .interpretiveInference },
   { id := .deriveContinuumResult,
     premises := [.continuumSetup, .continuumKernelResult,
       .recurrenceAssessment],
     conclusion := .continuumResult, inference := .logicalComposition,
     justification := .controlledApproximation },

   { id := .stateMarkovSetup, premises := [.continuumResult],
     conclusion := .markovSetup, inference := .introduce,
     justification := .controlledApproximation },
   { id := .supplyMarkovCalculation, premises := [],
     conclusion := .markovCalculation, inference := .approximation,
     justification := .controlledApproximation },
   { id := .deriveMarkovResult,
     premises := [.markovSetup, .markovCalculation],
     conclusion := .markovResult, inference := .logicalComposition,
     justification := .controlledApproximation },

   { id := .stateScopeSetup,
     premises := [.eliminationResult, .noiseResult, .particleExampleResult,
       .continuumResult, .markovResult],
     conclusion := .scopeSetup, inference := .introduce,
     justification := .logicalRule },
   { id := .supplyScopeAssessment, premises := [],
     conclusion := .scopeAssessment, inference := .logicalComposition,
     justification := .interpretiveInference },
   { id := .deriveScopeResult,
     premises := [.scopeSetup, .scopeAssessment],
     conclusion := .scopeResult, inference := .logicalComposition,
     justification := .paperDerivation },

   { id := .assembleCompleteResult,
     premises := [.eliminationResult, .noiseResult, .particleExampleResult,
       .continuumResult, .markovResult, .scopeResult],
     conclusion := .completeResult, inference := .logicalComposition,
     justification := .logicalRule }]

def stepSources : StepId -> List SourceRef
  | .stateGeneralizedDynamicsSetup =>
      [originalPaper "216" "equations (1)-(3) and generalized-dynamics setup"]
  | .supplyConservationCalculation =>
      [originalPaper "216" "antisymmetry conservation calculation"]
  | .deriveConservationResult =>
      [originalPaper "216" "H is a constant of motion"]
  | .supplyHamiltonianEmbeddingAssessment =>
      [originalPaper "216" "Hamiltonian embedding and generalized-form comparison"]
  | .deriveGeneralizedDynamicsResult =>
      [originalPaper "216" "generalized conservative dynamics synthesis"]
  | .stateQuadraticBathSetup =>
      [originalPaper "216-217" "equations (5)-(6)"]
  | .supplyBathLinearityCalculation =>
      [originalPaper "217" "linear inhomogeneous bath equation"]
  | .deriveQuadraticBathResult =>
      [originalPaper "217" "shifted quadratic bath has linear dynamics"]
  | .stateBathTrajectorySetup =>
      [originalPaper "217" "system history treated as known"]
  | .supplyBathTrajectoryCalculation =>
      [originalPaper "217" "equations (7)-(8)"]
  | .deriveBathTrajectoryResult =>
      [originalPaper "217" "solved and integrated bath trajectory"]
  | .stateEliminationSetup =>
      [originalPaper "217" "definitions (9)-(12)"]
  | .supplyEliminationCalculation =>
      [originalPaper "217-218" "substitution (13) and force definition (14)"]
  | .deriveEliminationResult =>
      [originalPaper "217-218" "exact generalized Langevin equation (19)"]
  | .stateNoiseSetup => [originalPaper "218" "conditional law (15)"]
  | .supplyCanonicalBathCalculation =>
      [originalPaper "218" "bath moments (16)"]
  | .deriveCanonicalBathResult =>
      [originalPaper "218" "canonical initial bath statistics"]
  | .supplyNoiseCalculation =>
      [originalPaper "218" "noise moments (17) and identity (18)"]
  | .deriveNoiseResult =>
      [originalPaper "218" "fluctuation-dissipation statement after (19)"]
  | .stateParticleExampleSetup =>
      [originalPaper "219" "Hamiltonians (20)-(21)"]
  | .supplyParticleEquationCalculation =>
      [originalPaper "219" "particle equation and kernel (22)-(23)"]
  | .deriveParticleEquationResult =>
      [originalPaper "219" "exact nonlinear non-Markovian particle equation"]
  | .supplyParticleNoiseCalculation =>
      [originalPaper "219" "specialized fluctuation-dissipation relation (24)"]
  | .deriveParticleExampleResult =>
      [originalPaper "219" "particle-example synthesis"]
  | .stateContinuumSetup =>
      [originalPaper "219-220" "many-oscillator continuum, (25), and (27)"]
  | .supplyContinuumKernelCalculation =>
      [originalPaper "220" "sum replacement (26) and sinc kernel (28)"]
  | .deriveContinuumKernelResult =>
      [originalPaper "220" "Debye continuum kernel"]
  | .supplyRecurrenceAssessment =>
      [originalPaper "219-220" "Poincare-recurrence qualification"]
  | .deriveContinuumResult =>
      [originalPaper "219-220" "qualified continuum-bath result"]
  | .stateMarkovSetup => [originalPaper "220" "slow momentum assumption"]
  | .supplyMarkovCalculation =>
      [originalPaper "220" "delta approximation (29) and equation (30)"]
  | .deriveMarkovResult =>
      [originalPaper "220" "approximately Markovian nonlinear equation"]
  | .stateScopeSetup => [originalPaper "215-220" "scope inputs"]
  | .supplyScopeAssessment =>
      [originalPaper "215-220" "exact, approximate, comparison, and deferred scope"]
  | .deriveScopeResult => [originalPaper "220" "qualified conclusion"]
  | .assembleCompleteResult => [originalPaper "215-220" "paper synthesis"]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Nonlinear Generalized Langevin Equations (1973)"
    sources := [originalPaper "215-220" "complete original article"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

def eliminationRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .harmonicBathElimination,
    kind := .exactGeneralizedBathElimination,
    dependsOn := [],
    steps := [.stateGeneralizedDynamicsSetup,
      .supplyConservationCalculation, .deriveConservationResult,
      .supplyHamiltonianEmbeddingAssessment,
      .deriveGeneralizedDynamicsResult, .stateQuadraticBathSetup,
      .supplyBathLinearityCalculation, .deriveQuadraticBathResult,
      .stateBathTrajectorySetup, .supplyBathTrajectoryCalculation,
      .deriveBathTrajectoryResult, .stateEliminationSetup,
      .supplyEliminationCalculation, .deriveEliminationResult],
    outputs := [.eliminationResult] }

def noiseRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .canonicalNoiseRelation, kind := .canonicalFluctuationDissipation,
    dependsOn := [.harmonicBathElimination],
    steps := [.stateNoiseSetup, .supplyCanonicalBathCalculation,
      .deriveCanonicalBathResult, .supplyNoiseCalculation,
      .deriveNoiseResult],
    outputs := [.noiseResult] }

def particleExampleRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .particleHamiltonianExample,
    kind := .exactParticleHamiltonianSpecialization,
    dependsOn := [.canonicalNoiseRelation],
    steps := [.stateParticleExampleSetup,
      .supplyParticleEquationCalculation, .deriveParticleEquationResult,
      .supplyParticleNoiseCalculation, .deriveParticleExampleResult],
    outputs := [.particleExampleResult] }

def continuumRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .continuumBathApproximation, kind := .debyeContinuumKernel,
    dependsOn := [.particleHamiltonianExample],
    steps := [.stateContinuumSetup, .supplyContinuumKernelCalculation,
      .deriveContinuumKernelResult, .supplyRecurrenceAssessment,
      .deriveContinuumResult],
    outputs := [.continuumResult] }

def markovRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .markovApproximation, kind := .slowSystemMarkovApproximation,
    dependsOn := [.continuumBathApproximation],
    steps := [.stateMarkovSetup, .supplyMarkovCalculation,
      .deriveMarkovResult],
    outputs := [.markovResult] }

def substantiveRouteIds : List RouteId :=
  [.harmonicBathElimination, .canonicalNoiseRelation,
    .particleHamiltonianExample, .continuumBathApproximation,
    .markovApproximation]

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .scopeQualification, kind := .exactAndApproximateScope,
    dependsOn := substantiveRouteIds,
    steps := [.stateScopeSetup, .supplyScopeAssessment, .deriveScopeResult],
    outputs := [.scopeResult] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeAssessment, kind := .completePaperSynthesis,
    dependsOn := substantiveRouteIds ++ [.scopeQualification],
    steps := [.assembleCompleteResult], outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [eliminationRoute, noiseRoute, particleExampleRoute, continuumRoute,
    markovRoute, scopeRoute, completeRoute]

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by native_decide
theorem argument_auditable : argument.auditable = true := by native_decide
theorem routes_wellFormed : routedArgument.wellFormed = true := by native_decide

theorem routes_have_exact_predecessor_graph :
    eliminationRoute.dependsOn = [] ∧
      noiseRoute.dependsOn = [.harmonicBathElimination] ∧
        particleExampleRoute.dependsOn = [.canonicalNoiseRelation] ∧
          continuumRoute.dependsOn = [.particleHamiltonianExample] ∧
            markovRoute.dependsOn = [.continuumBathApproximation] ∧
              scopeRoute.dependsOn = substantiveRouteIds ∧
                completeRoute.dependsOn =
                  substantiveRouteIds ++ [.scopeQualification] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds eliminationRoute = [] ∧
      routedArgument.routeDependencyIds noiseRoute =
        [.harmonicBathElimination] ∧
      routedArgument.routeDependencyIds particleExampleRoute =
        [.canonicalNoiseRelation, .harmonicBathElimination] ∧
      routedArgument.routeDependencyIds continuumRoute =
        [.particleHamiltonianExample, .canonicalNoiseRelation,
          .harmonicBathElimination] ∧
      routedArgument.routeDependencyIds markovRoute =
        [.continuumBathApproximation, .particleHamiltonianExample,
          .canonicalNoiseRelation, .harmonicBathElimination] ∧
      routedArgument.routeDependencyIds scopeRoute =
        [.harmonicBathElimination, .canonicalNoiseRelation,
          .particleHamiltonianExample, .continuumBathApproximation,
          .markovApproximation] ∧
      routedArgument.routeDependencyIds completeRoute =
        [.harmonicBathElimination, .canonicalNoiseRelation,
          .particleHamiltonianExample, .continuumBathApproximation,
          .markovApproximation, .scopeQualification] := by
  repeat' constructor

theorem routes_expose_only_terminal_outputs :
    eliminationRoute.outputs = [.eliminationResult] ∧
      noiseRoute.outputs = [.noiseResult] ∧
      particleExampleRoute.outputs = [.particleExampleResult] ∧
      continuumRoute.outputs = [.continuumResult] ∧
      markovRoute.outputs = [.markovResult] ∧
      scopeRoute.outputs = [.scopeResult] ∧
      completeRoute.outputs = [.completeResult] := by
  repeat' constructor

def calculationContractSteps : List (StepId × ClaimId) :=
  [(.supplyConservationCalculation, .conservationCalculation),
   (.supplyHamiltonianEmbeddingAssessment, .hamiltonianEmbeddingAssessment),
   (.supplyBathLinearityCalculation, .bathLinearityCalculation),
   (.supplyBathTrajectoryCalculation, .bathTrajectoryCalculation),
   (.supplyEliminationCalculation, .eliminationCalculation),
   (.supplyCanonicalBathCalculation, .canonicalBathCalculation),
   (.supplyNoiseCalculation, .noiseCalculation),
   (.supplyParticleEquationCalculation, .particleEquationCalculation),
   (.supplyParticleNoiseCalculation, .particleNoiseCalculation),
   (.supplyContinuumKernelCalculation, .continuumKernelCalculation),
   (.supplyRecurrenceAssessment, .recurrenceAssessment),
   (.supplyMarkovCalculation, .markovCalculation),
   (.supplyScopeAssessment, .scopeAssessment)]

def isIndependentCalculationContract : StepId × ClaimId -> Bool
  | (stepId, claimId) =>
      match argument.stepRule? stepId with
      | some ([], conclusion) => decide (conclusion = claimId)
      | _ => false

theorem calculation_contracts_are_independent_hypotheses :
    calculationContractSteps.all isIndependentCalculationContract = true := by
  native_decide

theorem dependent_setup_steps_use_only_selected_predecessor_outputs :
    argument.stepRule? .stateQuadraticBathSetup =
        some ([.generalizedDynamicsResult], .quadraticBathSetup) ∧
      argument.stepRule? .stateBathTrajectorySetup =
        some ([.quadraticBathResult], .bathTrajectorySetup) ∧
      argument.stepRule? .stateEliminationSetup =
        some ([.bathTrajectoryResult], .eliminationSetup) ∧
      argument.stepRule? .stateNoiseSetup =
        some ([.eliminationResult], .noiseSetup) ∧
      argument.stepRule? .stateParticleExampleSetup =
        some ([.noiseResult], .particleExampleSetup) ∧
      argument.stepRule? .stateContinuumSetup =
        some ([.particleExampleResult], .continuumSetup) ∧
      argument.stepRule? .stateMarkovSetup =
        some ([.continuumResult], .markovSetup) ∧
      argument.stepRule? .stateScopeSetup =
        some ([.eliminationResult, .noiseResult, .particleExampleResult,
          .continuumResult, .markovResult], .scopeSetup) := by
  repeat' constructor

theorem result_steps_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveConservationResult =
        some ([.generalizedDynamicsSetup, .conservationCalculation],
          .conservationResult) ∧
      argument.stepRule? .deriveGeneralizedDynamicsResult =
        some ([.generalizedDynamicsSetup, .conservationResult,
          .hamiltonianEmbeddingAssessment], .generalizedDynamicsResult) ∧
      argument.stepRule? .deriveQuadraticBathResult =
        some ([.quadraticBathSetup, .bathLinearityCalculation],
          .quadraticBathResult) ∧
      argument.stepRule? .deriveBathTrajectoryResult =
        some ([.bathTrajectorySetup, .bathTrajectoryCalculation],
          .bathTrajectoryResult) ∧
      argument.stepRule? .deriveEliminationResult =
        some ([.eliminationSetup, .eliminationCalculation],
          .eliminationResult) ∧
      argument.stepRule? .deriveCanonicalBathResult =
        some ([.noiseSetup, .canonicalBathCalculation],
          .canonicalBathResult) ∧
      argument.stepRule? .deriveNoiseResult =
        some ([.noiseSetup, .canonicalBathResult, .noiseCalculation],
          .noiseResult) ∧
      argument.stepRule? .deriveParticleEquationResult =
        some ([.particleExampleSetup, .particleEquationCalculation],
          .particleEquationResult) ∧
      argument.stepRule? .deriveParticleExampleResult =
        some ([.particleExampleSetup, .particleEquationResult,
          .particleNoiseCalculation], .particleExampleResult) ∧
      argument.stepRule? .deriveContinuumKernelResult =
        some ([.continuumSetup, .continuumKernelCalculation],
          .continuumKernelResult) ∧
      argument.stepRule? .deriveContinuumResult =
        some ([.continuumSetup, .continuumKernelResult,
          .recurrenceAssessment], .continuumResult) ∧
      argument.stepRule? .deriveMarkovResult =
        some ([.markovSetup, .markovCalculation], .markovResult) ∧
      argument.stepRule? .deriveScopeResult =
        some ([.scopeSetup, .scopeAssessment], .scopeResult) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.eliminationResult, .noiseResult, .particleExampleResult,
          .continuumResult, .markovResult, .scopeResult],
          .completeResult) := by
  repeat' constructor

theorem exact_elimination_stages_consume_prior_calculated_outputs :
    argument.stepRule? .deriveConservationResult =
        some ([.generalizedDynamicsSetup, .conservationCalculation],
          .conservationResult) ∧
      argument.stepRule? .stateQuadraticBathSetup =
        some ([.generalizedDynamicsResult], .quadraticBathSetup) ∧
      argument.stepRule? .stateBathTrajectorySetup =
        some ([.quadraticBathResult], .bathTrajectorySetup) ∧
      argument.stepRule? .stateEliminationSetup =
        some ([.bathTrajectoryResult], .eliminationSetup) ∧
      argument.stepRule? .deriveEliminationResult =
        some ([.eliminationSetup, .eliminationCalculation],
          .eliminationResult) := by
  native_decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep .noiseSetup .deriveEliminationResult ∧
      argument.ClaimReliesOnStep
        .particleExampleSetup .deriveNoiseResult ∧
        argument.ClaimReliesOnStep
          .continuumSetup .deriveParticleExampleResult ∧
          argument.ClaimReliesOnStep
            .markovSetup .deriveContinuumResult ∧
            argument.ClaimReliesOnStep
              .scopeSetup .deriveEliminationResult ∧
              argument.ClaimReliesOnStep
                .scopeSetup .deriveNoiseResult ∧
                argument.ClaimReliesOnStep
                  .scopeSetup .deriveParticleExampleResult ∧
                  argument.ClaimReliesOnStep
                    .scopeSetup .deriveContinuumResult ∧
                    argument.ClaimReliesOnStep
                      .scopeSetup .deriveMarkovResult := by
  native_decide

theorem canonical_and_debye_distributions_have_separate_source_steps :
    argument.stepRule? .stateNoiseSetup =
        some ([.eliminationResult], .noiseSetup) ∧
      argument.stepRule? .stateContinuumSetup =
        some ([.particleExampleResult], .continuumSetup) ∧
      .noiseSetup ≠ ClaimId.continuumSetup := by
  native_decide

theorem continuum_and_markov_are_separate_stages :
    continuumRoute.dependsOn = [.particleHamiltonianExample] ∧
      markovRoute.dependsOn = [.continuumBathApproximation] ∧
        argument.stepRule? .stateMarkovSetup =
          some ([.continuumResult], .markovSetup) := by
  native_decide

theorem continuum_result_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .continuumResult .controlledApproximation := by
  decide

theorem markov_result_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .markovResult .controlledApproximation := by
  decide

theorem scope_result_retains_interpretive_and_approximate_inputs :
    argument.ClaimReliesOnJustification .scopeResult .interpretiveInference ∧
      argument.ClaimReliesOnJustification
        .scopeResult .controlledApproximation := by
  decide

theorem complete_result_retains_controlled_approximation :
    argument.ClaimReliesOnJustification
      .completeResult .controlledApproximation := by
  decide

theorem complete_result_relies_on_every_substantive_route :
    argument.ClaimReliesOnStep
        .completeResult .deriveEliminationResult ∧
      argument.ClaimReliesOnStep .completeResult .deriveNoiseResult ∧
        argument.ClaimReliesOnStep
          .completeResult .deriveParticleExampleResult ∧
          argument.ClaimReliesOnStep
            .completeResult .deriveContinuumResult ∧
            argument.ClaimReliesOnStep
              .completeResult .deriveMarkovResult ∧
              argument.ClaimReliesOnStep
                .completeResult .deriveScopeResult := by
  native_decide

end PhysicsLogic.Papers.Zwanzig1973
