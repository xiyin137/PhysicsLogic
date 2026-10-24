# Portegies Zwart-Boekholt 2014 Formalization Target

## Primary Source

Simon Portegies Zwart and Tjarda Boekholt, *On the minimal accuracy required
for simulating self-gravitating systems by means of direct N-body methods*,
arXiv:1402.6713v1 (2014).

The archived original v1 PDF, complete author source, extracted main TeX, and
provenance record are in:

`references/paradigm/classical-mechanics/portegies-zwart-boekholt-2014/`

## Required Formal Content

`PhysicsLogic/Papers/PortegiesZwartBoekholt2014.lean` must distinguish:

1. the printed Section 2 equation
   `delta^2 = (1 / (6N)) sum_i ((r_A-r_B)^2 + (v_A-v_B)^2)`,
   with the two vector squares expanded over three coordinate axes in
   dimensionless N-body units, together with the all-positive-times
   `delta < 10^-p` convergence criterion and selected
   `N = 3`, `p = 3` validation branch, kept separate from energy
   conservation;
2. arbitrary-precision Brutus validation from comparison with an ordinary
   approximate integration;
3. tolerance reduction and word-length increase from the conclusion that the
   converged reference is independent of both;
4. validation on the unstable triangular configuration from the resonant
   three-body ensemble calculation;
5. disagreement of individual approximate and converged trajectories from
   unreliability of selected point predictions;
6. the first integral dynamical time at which one particle has
   center-of-mass kinetic energy exceeding its absolute gravitational
   potential energy, lies beyond twice the initial virial radius, recedes
   from the barycenter, and leaves a bound surviving binary;
7. the four initial-condition classes combining cold/virialized Plummer data
   with equal/`1:2:4` masses, `10^4` realizations per class and `4 * 10^4`
   overall, and the three actually tested algorithms;
8. the reliable `eta <= 1/8` versus unreliable `eta >= 1/4` distinction,
   majority-only energy control better than `1/10`, and distinct source
   survival half-lives `95`, `63`, `42`, and `26`, qualified by their
   approximate validity only through `50` crossing times;
9. ensemble statistical recovery from individual trajectory recovery;
10. the tested three-body result from conjectural extension to larger systems,
   other methods, and collisionless regimes.

## Shared-Framework Test

Together with Miller 1964 and Lorenz 1963, the paper realizes
`Framework/FinitePrecisionTrajectoryPredictability.lean`. The shared
component ends at selected point-prediction failure. Arbitrary-precision
convergence, the energy threshold, ensemble distributions, statistical tests,
and extrapolations remain paper-local.

The deterministic Newtonian classification does not itself supply trajectory
uniqueness. `ThreeBodyDynamicsDeterminismRealization` is an explicit imported
mathematical-physics premise connecting the selected exact equations of motion
to forward uniqueness of the reference trajectory relation. The converged
trajectory calculation then supplies nonvacuous existence at the selected
state and time.

The established shared endpoint is exact selected semantics conjoined with
`NonvacuousFinitePrecisionPredictabilityAt`. This direct proposition uses all
seven selected indices and all eight relation families. Sections 1-3 separate
the converged reference from the approximate trajectory and infer loss of
individual predicting power after divergence; the statistically
indistinguishable ensemble distributions are a later, independent result and
must not enter the shared point-prediction proposition.

`individual_comparison_realizes_structural_prediction_failure_explanation`
uses the paper's Sections 1-3 comparison setup, explicit Newtonian trajectory
determinism, individual divergence calculation, and reliability bridge to
realize the shared typed structural explanation directly. Ensemble recovery
does not enter that explanation.

`arbitrary_precision_comparison_realizes_source_structural_prediction_failure`
retains the token
`arbitraryPrecisionBrutusReferenceAndHermiteTrajectoryDisagreement`. It begins
with `ConvergenceCriterionSetup`, the tolerance/word-length validation, and
raw same-realization Hermite-comparison conditions. The converged Brutus
reference and `IndividualComparisonSetup` are constructed internally before
the shared route is applied.

`individual_setup_and_determinism_realize_shared_selected_setup` maps the
converged Brutus reference, same-realization comparison, finite-resolution
input, Hermite application, and explicit Newtonian determinism realization to
the complete shared pre-output boundary. The paper adapter constructs the
output-led endpoint directly from that setup and the later individual
divergence and prediction-failure outputs.

`shared_nearby_setup_replays_individual_comparison_setup` reconstructs the
individual comparison from the shared validity, deterministic, admissibility,
resolution, and compatibility facts while retaining the converged Brutus
reference, same-realization fact, and Hermite application locally. Both the
divergence calculation and reliability bridge use that reconstructed setup.

The source map keeps raw individual and ensemble comparison conditions
separate from their completed setups. Each completed setup is derived only
after reopening the checked converged-reference output and its local
same-realization conditions. Validation, divergence, distribution, and
reliability bridges remain premise-free proposition-valued contracts; their
applications occur only in result steps with exact checked premises. The
extrapolation qualification is an independent open-scope route rather than a
consequence extracted from ensemble recovery.

The convergence setup now owns
`PhaseSpaceDistanceFormulaReadout.SourceFormulaAt`. Its dependent
particle count indexes the finite sum, each squared bold-vector difference
is an explicit sum over `Fin 3`, and
`DecimalThresholdValueAt p = 1 / 10^p` retains the paper's
`10^-p` criterion without replacing it by a named convergence label.
`SelectedPhaseSpaceDistanceFormulaAt` binds the readout to the
converged and approximate final states, selected comparison time,
convergence resolution, `N = 3`, and `p = 3` before Brutus
validation is used. The checked threshold theorem reduces the selected
three-decimal bound to `1 / 1000`, and a countermodel rejects a
named phase-space criterion with no equation (1).

The reduced countermodels retain the source's quantitative distinctions. A
small relative energy error within the positive `1/10` tolerance coexists
with unequal survival fractions outside statistical tolerance. A second
witness has individual phase-space distance above the `1/10` recognition
threshold while the selected ensemble fractions agree. The equation-(1)
witness retains positive particle count, nonnegative position/velocity
squares, and positive distance square while falsifying the printed
`1/(6N)`-normalized sum. No enum or `Unit` truth table replaces these
value-level non-implications.

## Acceptance Criteria

- The original v1 PDF and author TeX are archived and checksum-audited.
- Every main route terminates in a substantive Lean theorem.
- Convergence, individual disagreement, and ensemble recovery remain separate
  checked routes.
- The convergence setup retains equation (1), dimensionless N-body units,
  the explicit `6N` normalization, the all-times `10^-p` definition,
  and the selected `N = 3`, `p = 3` branch as proposition-valued
  Lean content.
- Energy control alone does not supply statistical agreement.
- Individual point-prediction failure remains compatible with reliable
  selected ensemble statistics.
- The checked shared scope-boundary witness retains distinct inputs with
  initial distance `1/10000` within resolution `1/1000`, separated outputs
  at distance `1/5` beyond prediction resolution `1/10`, two identical
  candidate successors and exactly one physical successor, 10,000 ensemble
  realizations, equal `4/5` survival fractions, and tolerance `1/100`.
  It realizes deterministic pointwise failure together with the tested
  resonant-three-body ensemble agreement, without promoting that result to
  untested algorithms or larger particle number.
- The established individual-comparison route realizes the direct
  nonvacuous shared finite-precision predictability proposition.
- Shared divergence and reliability stages reconstruct the stronger
  individual-comparison setup from the supplied shared nearby-state facts
  before applying their setup-indexed calculations.
- The source-sensitive theorem does not accept
  `EstablishedConvergedReferenceMethod`, `IndividualComparisonSetup`, the
  ordinary structural explanation, or a completed predictability endpoint as
  a premise.
- Untested extrapolations retain open-obligation status.
- The shared adapter constructs an exact fifteen-component proof-free model,
  proves paper-local semantic retention, and uses that certificate in route
  applicability.
- Route applicability consumes the named trajectory-determinism realization;
  numerical convergence and a proposition named deterministic cannot replace
  that premise.
- Its context owns the selected resonant three-body system, converged and
  approximate initial states, time, both resolutions, and regime; the named
  model is the resulting `selectedModel`.
- Theory/model/world grounding requires the exact selected model, complete
  `IndividualComparisonSetup`, and explicit trajectory-determinism
  realization. It does not consume the individual divergence calculation,
  reliability bridge, divergent outputs, or established prediction limit.
- The paper grounding theorem supplies the selected pre-output setup
  certificate to the generic constructor and does not reconstruct its transfer
  proof locally.
- A checked countermodel has a complete selected finite-resolution setup and
  grounding while state separation, the direct endpoint, and the established
  result are false.
- A named grounded certificate transfers every retained finite-precision
  trajectory claim to three-body dynamics and the selected resonant system.
- Every source-map atom and route has exhaustive semantic coverage.
- Dependent individual and ensemble setup steps reconstruct the checked
  converged reference together with raw local comparison conditions.
- Implication-valued validation, divergence, distribution, and reliability
  contracts stay premise-free; every nonempty result step reopens exact
  `ClaimsHold` premises.
- The extrapolation caveat remains an independent premise-free route and is
  not inferred from tested ensemble recovery.
- Both ensemble-condition and ensemble-recovery source atoms retain the
  complete value-level dissolution criterion and original four-class protocol.
- Thirteen inhabited fidelity boundaries separate energy control from
  ensemble agreement, individual from distributional reliability,
  deterministic divergence from ontic indeterminism, a named distance from
  equation (1), unbound energy from the `2 R_vir` threshold, remote escape
  from outward motion, a qualifying step from the first qualifying step,
  escaper conditions from a bound surviving binary, four named classes from
  their sample counts, majority from universal energy control, a positive
  timestep from the reported reliability threshold, four source half-lives
  from equal half-lives, and the reported fitting interval from arbitrary
  late-time extrapolation.
- Source, policy, build, formal-logic, and axiom audits pass.
