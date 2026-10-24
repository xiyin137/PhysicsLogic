import PhysicsLogic.Logic.Route

/-!
# Landau 1941 Source Map

Auxiliary provenance, paper order, and epistemic classification for the
paper-local proposition-valued formalization.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.LandauSuperfluidity1941

open PhysicsLogic.Logic

inductive Atom where
  | quantumLiquidSetup
  | potentialVortexOrderingAssumption
  | quantumLiquidSpectrumCalculation
  | establishedQuantumLiquidSpectrum
  | phononRotonDispersionFormulaPackage
  | excitationThermodynamicCalculation
  | establishedExcitationThermodynamics
  | subthresholdFlowCalculation
  | attainedRotonCriticalVelocityMinimum
  | establishedSubthresholdFlow
  | twoMotionStatisticalCalculation
  | establishedTwoMotionStatistics
  | hydrodynamicCalculation
  | establishedHydrodynamics
  | qualifiedScope
  | completeScopedResult
deriving DecidableEq, Repr

inductive ClaimId where
  | spectrumSetup
  | orderingAssumption
  | spectrumCalculation
  | spectrumResult
  | spectrumFormula
  | thermodynamicCalculation
  | thermodynamicResult
  | flowCalculation
  | rotonMinimum
  | flowResult
  | statisticsCalculation
  | statisticsResult
  | hydrodynamicCalculation
  | hydrodynamicResult
  | scope
  | completeResult
deriving DecidableEq, Repr

inductive StepId where
  | stateQuantumLiquidSetup
  | statePotentialVortexOrdering
  | calculateQuantumLiquidSpectrum
  | deriveQuantumLiquidSpectrum
  | retainSpectrumDispersionFormulas
  | calculateExcitationThermodynamics
  | deriveExcitationThermodynamics
  | calculateSubthresholdFlow
  | deriveRotonMinimum
  | deriveSubthresholdFlow
  | calculateTwoMotionStatistics
  | deriveTwoMotionStatistics
  | calculateHydrodynamics
  | deriveHydrodynamics
  | retainQualifiedScope
  | assembleCompleteResult
deriving DecidableEq, Repr

inductive RouteId where
  | quantumLiquidSpectrum
  | excitationThermodynamics
  | subthresholdFlow
  | twoMotionStatistics
  | hydrodynamics
  | qualifiedScope
  | completeScopedResult
deriving DecidableEq, Repr

inductive RouteKind where
  | operatorAndPhononRotonSpectrum
  | lowTemperaturePhononRotonThermodynamics
  | zeroTemperatureWallDissipationThreshold
  | rotatingVesselTwoMotionStatistics
  | twoVelocityHydrodynamicsAndSecondSound
  | approximationAndInterpretiveScope
  | completePaperAssessment
deriving DecidableEq, Repr

def originalPaper
    (locator description : String)
    (relation : SourceRelation := .directStatement) : SourceRef :=
  { work :=
      "L. Landau, Theory of the Superfluidity of Helium II, Physical Review 60 (1941) 356-358"
    locator := "journal " ++ locator ++ ": " ++ description
    relation := relation }

def paperClaim
    (id : ClaimId) (atom : Atom) (role : ClaimRole)
    (sources : List SourceRef) : Claim ClaimId Atom :=
  { id := id, formula := .atom atom, role := role, sources := sources }

def claims : List (Claim ClaimId Atom) :=
  [
    paperClaim .spectrumSetup .quantumLiquidSetup .setupPremise
      [originalPaper "p. 356, columns 1-2"
        "introduce microscopic density, momentum-density, and velocity operators for an interacting quantum liquid; rho=sum m delta, j=(1/2)sum(p delta+delta p), v=(1/2)(rho^(-1)j+j rho^(-1)), without statistical averaging",
       originalPaper "p. 356, equation (1)"
        "the formalization gives the particle operators a common wavefunction interpretation and supplies an explicit optional regulated realization of inverse-density products; this mathematical construction and its domains are not established in the short source"
        .reconstructedStep],
    paperClaim .orderingAssumption .potentialVortexOrderingAssumption
      .setupPremise
      [originalPaper "p. 356, column 2"
        "both level orderings are left logically possible; explicitly suppose E_potential<E_vortex for helium"],
    paperClaim .spectrumCalculation .quantumLiquidSpectrumCalculation
      .intermediate
      [originalPaper "pp. 356-357"
        "calculate operator commutators and specify phonon epsilon_ph(p)=c p and original 1941 roton epsilon_rot(p)=Delta+p^2/(2 mu), whose energy minimum is at p=0"
        .reconstructedStep,
       originalPaper "p. 356, equation (2)"
        "retain [rho(R1),rho(R2)]=0, [v_i(R1),rho(R2)]=(hbar/i) partial_i delta(R1-R2), and [v_i(R1),v_k(R2)]=(hbar/i) delta(R1-R2) rho(R1)^(-1) (rot v)_ik; (rot v)_ik=partial_i v_k-partial_k v_i",
       originalPaper "p. 356, column 2"
        "derive preservation of the actual zero-curl joint kernel using explicit common-domain and Hamiltonian/propagator limit inputs; conservation alone does not establish a normalized potential state"
        .reconstructedStep,
       originalPaper "p. 356, column 2"
        "make the state domain of the no-arbitrarily-small-vorticity assertion explicit; stationary, pure-sector, and all-normalized-state readings are not identified; retain existence of sector ground states and the extra energy-separation inference as open inputs"
        .reconstructedStep],
    paperClaim .spectrumResult .establishedQuantumLiquidSpectrum
      .mainConclusion
      [originalPaper "pp. 356-357"
        "obtain the qualified low-temperature phonon-roton spectrum while retaining the ordering supposition"
        .reconstructedStep,
       originalPaper "p. 356, column 2; p. 357, column 1"
        "use normalized whole-liquid stationary sector states and energy lower bounds, with Delta=E_vortex-E_potential, not single-atom levels or an assigned ordering residual"
        .reconstructedStep],
    paperClaim .spectrumFormula .phononRotonDispersionFormulaPackage
      .intermediate
      [originalPaper "pp. 356-357"
        "retain the displayed ε_ph(p)=cp and ε_rot(p)=Δ+p²/(2μ) elementary-excitation branches as a separate formula claim"
        .normalizedStatement],

    paperClaim .thermodynamicCalculation
      .excitationThermodynamicCalculation .intermediate
      [originalPaper "p. 357, column 1"
        "use Bose phonons and a Boltzmann roton approximation at kT much smaller than Delta without fixing the roton statistics; retain the original minimum at p=0 and the measured Delta/k=8-9 K and mu=7-8 m_He"
        .directStatement,
       originalPaper "p. 357, column 1; p. 358, equation (3)"
        "the printed phonon heat law is proportional to T^4, while the later phonon energy is also proportional to T^4; the fixed-parameter three-dimensional reconstruction derives heat as the energy derivative and records their conditional incompatibility"
        .reconstructedStep,
       originalPaper "pp. 357-358, low-temperature ideal excitation gas"
        "make the mathematical phase-space evaluations explicit: E_ph=alpha T^4, N_rot=A T sqrt(T) exp(-Delta/(kT)), and E_rot=N_rot(Delta+3 kT/2), all per unit mass; quantify the statistics correction without interpreting exponential suppression as an exact population formula"
        .reconstructedStep],
    paperClaim .thermodynamicResult
      .establishedExcitationThermodynamics .mainConclusion
      [originalPaper "p. 357, column 1"
        "compare the low-temperature phonon-roton heat-capacity parameters with experiment"
        .directStatement,
       originalPaper "p. 357, column 1; p. 358, equation (3)"
        "derive both heat capacities and their additive split from the same selected gas energy families; retain a separate literal quartic heat reading rather than silently identifying it with the cubic energy derivative"
        .reconstructedStep],

    paperClaim .flowCalculation .subthresholdFlowCalculation .intermediate
      [originalPaper "p. 357, column 1"
        "specialize to the unexcited absolute-zero state, retain the phonon and roton dispersion equations, and select the wall-flow critical speed"
        .reconstructedStep],
    paperClaim .rotonMinimum .attainedRotonCriticalVelocityMinimum
      .intermediate
      [originalPaper "p. 357, column 1"
        "derive min_p epsilon_rot(p)/p=sqrt(2 Delta/mu), attained at p=mu sqrt(2 Delta/mu), unlike the roton energy minimum at p=0"
        .reconstructedStep],
    paperClaim .flowResult .establishedSubthresholdFlow .mainConclusion
      [originalPaper "p. 357, column 1"
        "exclude wall-induced selected internal excitation, energy dissipation, and viscosity below the stated thresholds"],

    paperClaim .statisticsCalculation .twoMotionStatisticalCalculation
      .intermediate
      [originalPaper "p. 357, column 2"
        "analyze rotating-vessel angular momentum and carried inertia, infer normal mass fractions, and keep each temperature endpoint's own total density; capillary counterflow is a separate hydrodynamic comparison"
        .reconstructedStep,
       originalPaper "p. 358, equation (3)"
        "derive rho_n/rho=(4/3) E_ph/c^2+mu N_rot from Bose phonon and classical quadratic roton momentum moments, with E_ph and N_rot per one gram; normal density is the response of the same momentum current, with an explicit low-temperature statistics-error bound"
        .reconstructedStep],
    paperClaim .statisticsResult .establishedTwoMotionStatistics
      .mainConclusion
      [originalPaper "p. 357, column 2"
        "establish simultaneous normal and superfluid motions without a literal division into particle species",
       originalPaper "p. 358, equation (3)"
        "retain the leading ideal-gas normal fraction with its per-unit-mass normalization; the subsequent lambda-temperature estimate is an approximate extrapolation, not a proof that the low-temperature gas remains valid at the transition"
        .normalizedStatement],

    paperClaim .hydrodynamicCalculation .hydrodynamicCalculation
      .intermediate
      [originalPaper "p. 358, equations (4) and (8)"
        "retain j=rho_n v_n+rho_s v_s and entropy current rho s v_n in the low-velocity hydrodynamic regime with viscosity terms omitted"
        .normalizedStatement,
       originalPaper "p. 358, capillary heat-transfer discussion"
        "reconstruct reversible thermal transport as temperature times entropy current, separate chemical work and heat relative to mass flow, and test the constitutive possibility of small counterflows without claiming a solved boundary-value problem"
        .reconstructedStep,
       originalPaper "p. 358, equations (5)-(9)"
        "reconstruct the four linearized longitudinal balances with coefficients from one Helmholtz free energy; retain the coupled characteristic, computed density-temperature mixing errors, genuine wave profiles, and explicit mathematical mode and constitutive regularity inputs; positive amplitude rescaling gives arbitrarily small fields without changing the phase speed or mixing corrections"
        .reconstructedStep,
       originalPaper "p. 358, limits following equation (9)"
        "derive u_1(T->0)=c and u_2(T->0)=c/sqrt(3) from the same phonon-roton thermal and normal-response families plus vanishing mixing; treat a finite lambda thermal prefactor and vanishing superfluid density as separate sufficient limit inputs, not as a controlled extrapolation of the dilute gas"
        .reconstructedStep],
    paperClaim .hydrodynamicResult .establishedHydrodynamics
      .mainConclusion
      [originalPaper "p. 358"
        "equation (9) gives approximate sound speeds: u_1^2 approximately dp/drho and u_2^2 approximately T s^2 rho_s/(C rho_n); u_2(T->0)=c/sqrt(3) and second sound vanishes toward the lambda point; omitted normal-viscosity terms do not assert zero physical viscosity"
        .normalizedStatement,
       originalPaper "p. 358, equation (9)"
        "the printed pressure derivative and heat capacity have no held-variable subscripts; distinguish isothermal from adiabatic pressure slopes and fixed-density from fixed-pressure heat in the reconstruction, and compare an ideal wave with the actual curvature-dependent positive-viscosity residual"
        .reconstructedStep],

    paperClaim .scope .qualifiedScope .intermediate
      [originalPaper "pp. 356-358"
        "retain the assumed spectral ordering, low-temperature ideal-gas regime, selected wall channel, nonliteral two-fluid language, and promised later detail"
        .reconstructedStep],
    paperClaim .completeResult .completeScopedResult .mainConclusion
      [originalPaper "pp. 356-358"
        "assemble spectrum, excitation thermodynamics, zero-temperature flow, finite-temperature statistics, hydrodynamics, and explicit qualifications"
        .reconstructedStep]
  ]

def rawSteps : List (ArgumentStep StepId ClaimId) :=
  [
    { id := .stateQuantumLiquidSetup, premises := [],
      conclusion := .spectrumSetup, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .statePotentialVortexOrdering, premises := [],
      conclusion := .orderingAssumption, inference := .introduce,
      justification := .physicalPrinciple },
    { id := .calculateQuantumLiquidSpectrum,
      premises := [],
      conclusion := .spectrumCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveQuantumLiquidSpectrum,
      premises := [.spectrumSetup, .orderingAssumption, .spectrumCalculation],
      conclusion := .spectrumResult, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .retainSpectrumDispersionFormulas,
      premises := [.spectrumResult],
      conclusion := .spectrumFormula, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .calculateExcitationThermodynamics,
      premises := [],
      conclusion := .thermodynamicCalculation, inference := .computation,
      justification := .controlledApproximation },
    { id := .deriveExcitationThermodynamics,
      premises := [.spectrumResult, .thermodynamicCalculation],
      conclusion := .thermodynamicResult,
      inference := .logicalComposition, justification := .paperDerivation },

    { id := .calculateSubthresholdFlow, premises := [],
      conclusion := .flowCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveRotonMinimum,
      premises := [.spectrumResult, .flowCalculation],
      conclusion := .rotonMinimum, inference := .logicalComposition,
      justification := .paperDerivation },
    { id := .deriveSubthresholdFlow,
      premises := [.spectrumResult, .flowCalculation, .rotonMinimum],
      conclusion := .flowResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .calculateTwoMotionStatistics,
      premises := [],
      conclusion := .statisticsCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveTwoMotionStatistics,
      premises := [.thermodynamicResult, .statisticsCalculation],
      conclusion := .statisticsResult, inference := .logicalComposition,
      justification := .interpretiveInference },

    { id := .calculateHydrodynamics, premises := [],
      conclusion := .hydrodynamicCalculation, inference := .computation,
      justification := .paperDerivation },
    { id := .deriveHydrodynamics,
      premises := [.statisticsResult, .hydrodynamicCalculation],
      conclusion := .hydrodynamicResult, inference := .logicalComposition,
      justification := .paperDerivation },

    { id := .retainQualifiedScope, premises := [],
      conclusion := .scope, inference := .introduce,
      justification := .openObligation },
    { id := .assembleCompleteResult,
      premises := [.spectrumResult, .thermodynamicResult, .flowResult,
        .statisticsResult, .hydrodynamicResult, .scope],
      conclusion := .completeResult, inference := .logicalComposition,
      justification := .interpretiveInference }
  ]

def stepSources : StepId → List SourceRef
  | .stateQuantumLiquidSetup =>
      [originalPaper "p. 356" "state the microscopic quantum-liquid variables"]
  | .statePotentialVortexOrdering =>
      [originalPaper "p. 356" "state the potential-below-vortex supposition"]
  | .calculateQuantumLiquidSpectrum =>
      [originalPaper "pp. 356-357"
        "calculate commutators and retain the explicit phonon and roton dispersion formulas"
        .reconstructedStep]
  | .deriveQuantumLiquidSpectrum =>
      [originalPaper "pp. 356-357" "assemble the low-temperature elementary spectrum"
        .reconstructedStep]
  | .retainSpectrumDispersionFormulas =>
      [originalPaper "pp. 356-357"
        "retain the displayed phonon and roton dispersion equations"]
  | .calculateExcitationThermodynamics =>
      [originalPaper "p. 357"
        "calculate the dilute ideal phonon-roton gas and split heat capacity"
        .reconstructedStep]
  | .deriveExcitationThermodynamics =>
      [originalPaper "p. 357"
        "retain the heat-capacity comparison before the wall-flow argument"
        .reconstructedStep]
  | .calculateSubthresholdFlow =>
      [originalPaper "p. 357"
        "specialize the actual phonon-roton spectrum to absolute zero and select the wall-flow critical speed"
        .reconstructedStep]
  | .deriveRotonMinimum =>
      [originalPaper "p. 357"
        "derive and attain the roton ε(p)/p threshold √(2Δ/μ) from ε(p)=Δ+p²/(2μ)"
        .reconstructedStep]
  | .deriveSubthresholdFlow =>
      [originalPaper "p. 357" "identify exclusion of the selected wall channel with absent viscosity"]
  | .calculateTwoMotionStatistics =>
      [originalPaper "p. 357" "perform the rotating-vessel statistical analysis"]
  | .deriveTwoMotionStatistics =>
      [originalPaper "p. 357" "interpret carried and stationary fractions as two simultaneous motions"]
  | .calculateHydrodynamics =>
      [originalPaper "pp. 357-358" "construct the two-velocity macroscopic equations"]
  | .deriveHydrodynamics =>
      [originalPaper "p. 358" "derive the two sound velocities"]
  | .retainQualifiedScope =>
      [originalPaper "pp. 356-358" "retain assumptions, approximations, omitted viscosity, and deferred details"]
  | .assembleCompleteResult =>
      [originalPaper "pp. 356-358" "assemble the complete qualified argument"
        .reconstructedStep]

def steps : List (ArgumentStep StepId ClaimId) :=
  rawSteps.map fun step => { step with sources := stepSources step.id }

def spectrumRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .quantumLiquidSpectrum, kind := .operatorAndPhononRotonSpectrum,
    dependsOn := [],
    steps := [.stateQuantumLiquidSetup, .statePotentialVortexOrdering,
      .calculateQuantumLiquidSpectrum, .deriveQuantumLiquidSpectrum,
      .retainSpectrumDispersionFormulas],
    outputs := [.spectrumFormula, .spectrumResult] }

def excitationThermodynamicsRoute :
    ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .excitationThermodynamics,
    kind := .lowTemperaturePhononRotonThermodynamics,
    dependsOn := [.quantumLiquidSpectrum],
    steps :=
      [.calculateExcitationThermodynamics,
        .deriveExcitationThermodynamics],
    outputs := [.thermodynamicResult] }

def flowRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .subthresholdFlow,
    kind := .zeroTemperatureWallDissipationThreshold,
    dependsOn := [.quantumLiquidSpectrum],
    steps := [.calculateSubthresholdFlow, .deriveRotonMinimum,
      .deriveSubthresholdFlow],
    outputs := [.rotonMinimum, .flowResult] }

def statisticsRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .twoMotionStatistics,
    kind := .rotatingVesselTwoMotionStatistics,
    dependsOn := [.excitationThermodynamics],
    steps := [.calculateTwoMotionStatistics, .deriveTwoMotionStatistics],
    outputs := [.statisticsResult] }

def hydrodynamicsRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .hydrodynamics,
    kind := .twoVelocityHydrodynamicsAndSecondSound,
    dependsOn := [.twoMotionStatistics],
    steps := [.calculateHydrodynamics, .deriveHydrodynamics],
    outputs := [.hydrodynamicResult] }

def scopeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .qualifiedScope, kind := .approximationAndInterpretiveScope,
    dependsOn := [],
    steps := [.retainQualifiedScope], outputs := [.scope] }

def completeRoute : ArgumentRoute RouteId RouteKind StepId ClaimId :=
  { id := .completeScopedResult, kind := .completePaperAssessment,
    dependsOn := [.quantumLiquidSpectrum, .excitationThermodynamics,
      .subthresholdFlow, .twoMotionStatistics, .hydrodynamics,
      .qualifiedScope],
    steps := [.assembleCompleteResult], outputs := [.completeResult] }

def routes : List (ArgumentRoute RouteId RouteKind StepId ClaimId) :=
  [spectrumRoute, excitationThermodynamicsRoute, flowRoute,
    statisticsRoute, hydrodynamicsRoute, scopeRoute, completeRoute]

def argument : PaperArgument ClaimId StepId Atom :=
  { title := "Landau theory of superfluid helium II (1941)"
    sources := [originalPaper "pp. 356-358" "complete original article"]
    claims := claims
    steps := steps
    mainConclusion := .completeResult }

def routedArgument :
    RoutedArgument ClaimId StepId Atom RouteId RouteKind :=
  { argument := argument, routes := routes }

theorem argument_wellFormed : argument.wellFormed = true := by
  native_decide

theorem argument_auditable : argument.auditable = true := by
  native_decide

theorem routes_wellFormed : routedArgument.wellFormed = true := by
  native_decide

theorem spectrum_route_exposes_phonon_roton_dispersion_formula_package :
    spectrumRoute.steps =
        [.stateQuantumLiquidSetup, .statePotentialVortexOrdering,
          .calculateQuantumLiquidSpectrum, .deriveQuantumLiquidSpectrum,
          .retainSpectrumDispersionFormulas] /\
      spectrumRoute.outputs = [.spectrumFormula, .spectrumResult] /\
      argument.stepRule? .retainSpectrumDispersionFormulas =
        some ([.spectrumResult], .spectrumFormula) := by
  native_decide

theorem flow_route_derives_roton_minimum_before_wall_stability :
    flowRoute.steps =
        [.calculateSubthresholdFlow, .deriveRotonMinimum,
          .deriveSubthresholdFlow] ∧
      flowRoute.outputs = [.rotonMinimum, .flowResult] ∧
      argument.stepRule? .deriveRotonMinimum =
        some ([.spectrumResult, .flowCalculation], .rotonMinimum) ∧
      argument.stepRule? .deriveSubthresholdFlow =
        some ([.spectrumResult, .flowCalculation, .rotonMinimum],
          .flowResult) := by
  decide

theorem routes_have_exact_predecessor_graph :
    spectrumRoute.dependsOn = [] ∧
      excitationThermodynamicsRoute.dependsOn =
        [.quantumLiquidSpectrum] ∧
      flowRoute.dependsOn = [.quantumLiquidSpectrum] ∧
      statisticsRoute.dependsOn = [.excitationThermodynamics] ∧
      hydrodynamicsRoute.dependsOn = [.twoMotionStatistics] ∧
      scopeRoute.dependsOn = [] ∧
      completeRoute.dependsOn =
        [.quantumLiquidSpectrum, .excitationThermodynamics,
          .subthresholdFlow, .twoMotionStatistics, .hydrodynamics,
          .qualifiedScope] := by
  native_decide

theorem routes_have_exact_dependency_closure :
    routedArgument.routeDependencyIds spectrumRoute = [] ∧
      routedArgument.routeDependencyIds excitationThermodynamicsRoute =
        [.quantumLiquidSpectrum] ∧
      routedArgument.routeDependencyIds flowRoute =
        [.quantumLiquidSpectrum] ∧
      routedArgument.routeDependencyIds statisticsRoute =
        [.excitationThermodynamics, .quantumLiquidSpectrum] ∧
      routedArgument.routeDependencyIds hydrodynamicsRoute =
        [.twoMotionStatistics, .excitationThermodynamics,
          .quantumLiquidSpectrum] ∧
      routedArgument.routeDependencyIds scopeRoute = [] ∧
      routedArgument.routeDependencyIds completeRoute =
        [.quantumLiquidSpectrum, .excitationThermodynamics,
          .subthresholdFlow, .twoMotionStatistics, .hydrodynamics,
          .qualifiedScope] := by
  decide

-- These implication-shaped calculations are applied by result steps; their
-- declarations are not consequences of the antecedents they mention.
theorem calculation_contracts_are_independent_hypotheses :
    argument.stepRule? .calculateQuantumLiquidSpectrum =
        some ([], .spectrumCalculation) ∧
      argument.stepRule? .calculateExcitationThermodynamics =
        some ([], .thermodynamicCalculation) ∧
      argument.stepRule? .calculateSubthresholdFlow =
        some ([], .flowCalculation) ∧
      argument.stepRule? .calculateTwoMotionStatistics =
        some ([], .statisticsCalculation) ∧
      argument.stepRule? .calculateHydrodynamics =
        some ([], .hydrodynamicCalculation) := by
  decide

theorem local_setup_ordering_and_scope_inputs_are_independent_hypotheses :
    argument.stepRule? .stateQuantumLiquidSetup =
        some ([], .spectrumSetup) ∧
      argument.stepRule? .statePotentialVortexOrdering =
        some ([], .orderingAssumption) ∧
      argument.stepRule? .retainQualifiedScope =
        some ([], .scope) := by
  decide

theorem derived_results_apply_selected_inputs_and_contracts :
    argument.stepRule? .deriveQuantumLiquidSpectrum =
        some ([.spectrumSetup, .orderingAssumption, .spectrumCalculation],
          .spectrumResult) ∧
      argument.stepRule? .retainSpectrumDispersionFormulas =
        some ([.spectrumResult], .spectrumFormula) ∧
      argument.stepRule? .deriveExcitationThermodynamics =
        some ([.spectrumResult, .thermodynamicCalculation],
          .thermodynamicResult) ∧
      argument.stepRule? .deriveRotonMinimum =
        some ([.spectrumResult, .flowCalculation],
          .rotonMinimum) ∧
      argument.stepRule? .deriveSubthresholdFlow =
        some ([.spectrumResult, .flowCalculation, .rotonMinimum],
          .flowResult) ∧
      argument.stepRule? .deriveTwoMotionStatistics =
        some ([.thermodynamicResult, .statisticsCalculation],
          .statisticsResult) ∧
      argument.stepRule? .deriveHydrodynamics =
        some ([.statisticsResult, .hydrodynamicCalculation],
          .hydrodynamicResult) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.spectrumResult, .thermodynamicResult, .flowResult,
          .statisticsResult, .hydrodynamicResult, .scope],
          .completeResult) := by
  decide

theorem result_steps_apply_exact_semantic_inputs :
    argument.stepRule? .deriveQuantumLiquidSpectrum =
        some ([.spectrumSetup, .orderingAssumption, .spectrumCalculation],
          .spectrumResult) ∧
      argument.stepRule? .retainSpectrumDispersionFormulas =
        some ([.spectrumResult], .spectrumFormula) ∧
      argument.stepRule? .deriveExcitationThermodynamics =
        some ([.spectrumResult, .thermodynamicCalculation],
          .thermodynamicResult) ∧
      argument.stepRule? .deriveRotonMinimum =
        some ([.spectrumResult, .flowCalculation],
          .rotonMinimum) ∧
      argument.stepRule? .deriveSubthresholdFlow =
        some ([.spectrumResult, .flowCalculation, .rotonMinimum],
          .flowResult) ∧
      argument.stepRule? .deriveTwoMotionStatistics =
        some ([.thermodynamicResult, .statisticsCalculation],
          .statisticsResult) ∧
      argument.stepRule? .deriveHydrodynamics =
        some ([.statisticsResult, .hydrodynamicCalculation],
          .hydrodynamicResult) ∧
      argument.stepRule? .assembleCompleteResult =
        some ([.spectrumResult, .thermodynamicResult, .flowResult,
          .statisticsResult, .hydrodynamicResult, .scope],
          .completeResult) := by
  decide

theorem dependent_routes_consume_certified_predecessor_outputs :
    argument.ClaimReliesOnStep
        .thermodynamicResult .deriveQuantumLiquidSpectrum ∧
      argument.ClaimReliesOnStep
        .flowResult .deriveQuantumLiquidSpectrum ∧
      argument.ClaimReliesOnStep
        .flowResult .deriveRotonMinimum ∧
      argument.ClaimReliesOnStep
        .statisticsResult .deriveExcitationThermodynamics ∧
      argument.ClaimReliesOnStep
        .hydrodynamicResult .deriveTwoMotionStatistics ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveQuantumLiquidSpectrum ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveExcitationThermodynamics ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveSubthresholdFlow ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveTwoMotionStatistics ∧
      argument.ClaimReliesOnStep
        .completeResult .deriveHydrodynamics ∧
      argument.ClaimReliesOnStep
        .completeResult .retainQualifiedScope := by
  decide

theorem spectrum_retains_physical_ordering_input :
    argument.ClaimReliesOnJustification
      .spectrumResult .physicalPrinciple := by
  decide

theorem statistics_retains_controlled_low_temperature_approximation :
    argument.ClaimReliesOnJustification
      .statisticsResult .controlledApproximation := by
  decide

theorem thermodynamics_precedes_rotating_vessel_statistics :
    argument.ClaimIndependentOfStep
        .thermodynamicResult .calculateSubthresholdFlow ∧
      argument.ClaimIndependentOfStep
        .flowResult .deriveExcitationThermodynamics ∧
      argument.ClaimReliesOnStep
        .statisticsResult .deriveExcitationThermodynamics ∧
      argument.ClaimReliesOnStep
        .statisticsResult .calculateTwoMotionStatistics := by
  decide

theorem flow_retains_interpretive_identification :
    argument.ClaimReliesOnJustification
      .flowResult .interpretiveInference := by
  decide

theorem final_result_retains_open_scope :
    argument.ClaimReliesOnJustification
      .completeResult .openObligation := by
  decide

end PhysicsLogic.Papers.LandauSuperfluidity1941
