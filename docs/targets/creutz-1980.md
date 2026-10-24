# Creutz 1980 Formalization Target

## Primary source

Michael Creutz, *Monte Carlo Study of Quantized SU(2) Gauge Theory*,
Physical Review D 21 (1980), 2308-2315.

The archived original is:

- `references/paradigm/qft/creutz-1980/creutz-1980.pdf`

## Local Updates And Actual Finite Dynamics

The original p. 2309 equation (2.6) fixes every other link while resampling
one link from its conditional Boltzmann distribution. The main Lean setup
now quantifies the Boltzmann and detailed-balance conditions over every
local link update. The shared algorithm relation denotes those local
conditions, not an assertion that a fixed ordered sweep is reversible.
Convergence and physical interpretation remain separate source inputs.

A new finite two-spin Gibbs diagnostic computes both conditional update
matrices and their ordered composition. For mismatch probability
`0 < epsilon < 1/2`, all four Gibbs probabilities are positive; each
local update is exactly conditional and detailed-balanced. The sweep
preserves that target but need not satisfy same-order detailed balance.
This is checked at `epsilon=1/4`, not inferred from a residual label.

The last-spin mode has rate `(1-2 epsilon)^2`. Lean derives every
finite probability and proves convergence of the full distribution from
both polarized preparations. Nevertheless, at any prescribed run length
`n`, choosing `epsilon=1/(8(n+1))` leaves mean discrepancy at least
one. The 30-sweep diagnostic now rejects tolerance `1/20` using that
actual evolution. The separate interpretation boundary compares the
computed target with another normalized law, not a freely assigned
interpretation residual.

This finite mechanism is not an SU(2) lattice, the original initial
preparations, or a reproduction or refutation of the reported curves.
The original Figure 1 and finite-run discussion are on p. 2312. The
area-law equations (3.20)-(3.21) are also on p. 2312; their old p. 2311
anchors have been corrected.

## Configuration Correlations Versus Update Index

Original p. 2309 distinguishes a four-dimensional Euclidean lattice from
iterations of the conditional replacement algorithm. The finite two-spin
diagnostic now compares that local conditional-sweep mechanism with a
full independent Gibbs draw. Both have the same normalized joint-law
marginals and converge from the two tested polarized preparations.
At `epsilon=1/4`, the within-configuration spin correlation is `1/2`,
while the last-spin correlation across one update is `1/4` for the sweep
and `0` for the independent draw.

The comparison draw is a finite diagnostic, not the source algorithm or
an SU(2) simulation. Update-index correlations are not identified with
Euclidean coordinate correlations or Minkowski-time dynamics. A separate
positive-branching witness rejects deterministic evolution of the retained
link-state data alone without excluding hidden-state or open-system physics.

## Probability-Law Evolution And Larger-State Realization

The finite heat-bath kernel now derives the dynamics paradigm's total
retained evolution, well-posed evolution of normalized probability laws,
and branching at a configuration with positive Gibbs mass. The existing
equilibrium and convergence guarantees remain in the strengthened fidelity
boundary. Unique law evolution does not imply a unique retained successor.

A constructed deterministic two-coordinate swap has the same actual
one-step joint law as the selected sweep. It does not reproduce the second
sweep: at `epsilon=1/4`, the Markov joint mass from `(true,true)` to
`(false,false)` is `63/512`, while the two-swap realization assigns zero.
This is a finite statistical-realization test, not an SU(2) microscopic
theory, a physical clock identification, or a general denial of deterministic
larger-state realizations of a Markov process.

## Required formal content

`PhysicsLogic/Papers/Creutz1980.lean` must distinguish:

1. the regulated four-dimensional periodic SU(2) lattice construction;
2. exact local gauge symmetry, invariant action and closed Wilson-loop
   quantities, invariant group integration, and the absence of gauge fixing;
3. the local heat-bath update, successive replacement of every link from the
   entire group with exact single-link Boltzmann weight, target-space
   accessibility, repeated-update convergence, and a separate interpretation
   that the limiting ensemble simulates equilibrium;
4. the equilibrium-ensemble claim from the separate empirical checks that a
   finite simulation has converged;
5. the perturbative beta-function prediction from the continuum-limit and
   no-fixed-point assumptions;
6. Wilson-loop measurement, equations (3.20)-(3.21)
   `ln W(C) = -K A(C) + O(P(C))`, equation (4.3)
   `W(S) = exp[-(A + B S + C S^2)]`, and equation (4.4) `C = a^2 K`;
7. independent-start agreement and finite-size stability as prerequisites for
   using the selected loop data;
8. fitted area-law behavior from its separate physical interpretation as a
   linearly rising static potential;
9. the linear-potential result from the separate criterion identifying the
   selected static sources as confined;
10. finite-cutoff confinement separately from continuum confinement;
11. scale setting by fixed physical string tension and comparison with
    asymptotic-freedom scaling;
12. evidence for coexistence separately from a proof of coexistence;
13. the weak-coupling fit limitation and the absence of an observed
    finite-coupling transition separately from a proof that no transition
    exists.

## Acceptance criteria

- The original paper anchors every substantive claim and inference step.
- Every declared route has a semantic realization theorem.
- Group integrations, perturbative running, and Monte Carlo estimates occur
  as named proposition hypotheses with exact logical outputs. The displayed
  loop-area, lattice-unit, square-loop-fit, and area-coefficient formulas are
  retained as value-level paper-local propositions.
- The loop-fit route consumes the independently checked numerical-reliability
  result at the final confinement application step, rather than hiding that
  predecessor output inside the loop-fit contract.
- Gauge, heat-bath, perturbative-scaling, reliability, loop-fit,
  potential-interpretation, confinement-interpretation, scaling-comparison,
  and coexistence-evidence contracts remain independent implication-valued
  hypotheses. Result steps apply them to the selected setups and certified
  predecessor outputs rather than falsely deriving the contracts from those
  outputs.
- Coverage reconstructs every nonempty-premise result from its exact checked
  `ClaimsHold` map. Route certificates establish transitive predecessor
  availability but are not mined for semantic witnesses.
- `all_routes_are_semantically_realizable` constructs the checked route-id
  list from sixteen raw setup, calculation, bridge, and scope inputs rather
  than assuming completed routes; `route_semantic_realization_is_exhaustive`
  is only its compatibility alias.
- The source map checks both transitive dependency closure and terminal route
  interfaces, so downstream certificates cannot silently expose intermediate
  setup or calculation claims.
- Dependent route setups remain local: the heat-bath, finite-run reliability,
  and scaling-comparison setup propositions do not hide regulated-gauge,
  equilibrium, confinement, or perturbative-scaling results inside their own
  hypotheses.
- The heat-bath, reliability, confinement, coexistence, and final-scope route
  proofs recover every inherited physical result from checked predecessor
  claims rather than accepting those results as independent theorem
  parameters.
- An equilibrium-sampling update rule does not silently establish convergence
  of a finite run.
- The heat-bath setup plus repeated-update convergence do not by themselves
  establish that the limiting ensemble is the physical equilibrium ensemble
  used for measurements; the route keeps an explicit interpretation bridge
  consuming that setup and convergence output.
- The heat-bath setup and calculation prove a separate shared
  equilibrium-sampling route-applicability theorem before the asymptotic
  shared conclusion is derived.
- The regulated predecessor, heat-bath setup, validity, asymptotic
  equilibration calculation, and equilibrium interpretation directly realize
  `RouteStructuralEquilibriumSamplingExplanationAt`. The calculation and
  interpretation remain separate theorem inputs, and the adapter consumes no
  shared established or nonvacuous endpoint.
- The source-sensitive explanation records
  `fullGroupSingleLinkHeatBathAndDetailedBalance`. Its realization requires
  the regulated SU(2) predecessor, p. 2309 conditional entire-group
  single-link Boltzmann replacement, detailed balance and accessibility,
  equilibration, and the separate equilibrium interpretation. It consumes
  neither `EquilibriumSamplingResult`, the established shared endpoint, nor
  the source-neutral explanation.
- A complete common route and ordinary explanation cannot reconstruct the
  Creutz heat-bath token when its independent source relation is false; in
  particular, output agreement with Metropolis does not identify the two
  algorithms.
- A named proof-free sampling model retains the selected lattice description,
  finite-cutoff regime, heat-bath algorithm, ensemble, and the exact validity,
  target, balance, accessibility, convergence, and equilibrium-production
  relations. Its retention certificate is consumed by route applicability.
- The sampling context itself fixes those four selected indices, and the named
  model is its `selectedModel`; no arbitrary candidate may define selection by
  supplying its own indices.
- A finite framework witness realizes the complete asymptotic route while its
  selected finite run remains unestablished, and direct activity theorems make
  all four indices and six relations affect route-used propositions.
- The established shared result is definitionally exact selected semantics
  plus the direct nonvacuous output; it stores no calculation or route proof.
  The heat-bath setup, equilibration contract, distinct interpretation bridge,
  and route are reconstructed from the inhabited output relations.
- The established technical route does not itself supply theory/model/world
  grounding. A separate paper-local interpretation identifies the regulated
  gauge framework as the theory and the heat-bath process, including its
  single-link Boltzmann weight, as the represented world.
- Exact equality with the context-selected model together with validity,
  equilibrium targeting, detailed balance, and accessibility is required in
  theory membership, world representation, and the grounding theorem.
  Grounding assumes neither convergence nor equilibrium production.
- A false setup cannot ground the sampling model, while a setup-complete model
  with convergence false can be grounded without making the route applicable.
- Only the conjunction of the established sampling route and this explicit
  grounding yields the grounded shared result.
- The established route realizes every shared equilibrium-sampling claim, and
  the paper adapter transfers each claim, not only the final ensemble
  conclusion, to both the regulated gauge theory and represented heat-bath
  sampling process.
- The represented sampling process is not identified with real-time
  gauge-field dynamics or convergence of the selected finite run.
- A fitted loop law does not silently become an asymptotic continuum result.
- Evidence for confinement and asymptotic freedom does not become proof.
- The finite-regulator gauge-invariance route is realized through explicit
  action/closed-observable invariance and a separate no-gauge-fixing bridge.
- The regulated SU(2) setup, calculation, and bridge prove a separate shared
  gauge-route applicability theorem before the shared conclusion is derived.
- The quantity-invariance and invariant-group-integration adapters reconstruct
  the paper-local SU(2) lattice setup from the shared finite-regulator setup
  before rerunning Creutz's calculation; the shared setup is not accepted and
  then ignored.
- The established finite-regulator result is output-led: it retains exact
  selected setup, regulated action and loop invariance, and the no-gauge-fixing
  output. Named theorems reconstruct Creutz's calculation, invariant-group
  interpretation, and complete route.
- The regulated `SU(2)` construction derives the direct
  `NonvacuousFiniteRegulatorGaugeInvarianceAt` proposition, so the finite
  setup, action and loop invariance, invariant group integration, and
  no-gauge-fixing output all hold at the selected model rather than only
  through implication-valued route fields.
- The raw regulated-`SU(2)` route also realizes
  `DirectStructuralFiniteRegulatorGaugeInvarianceExplanationAt` for the exact
  selected action-and-loop phenomenon; the explanation requires exact selected
  model identity as well as the complete raw route.
- `CreutzFiniteRegulatorGaugeDerivation.pureSU2WilsonActionInvariantMeasureAndGaugeFixingIndependence`
  records the original journal pp. 2308-2310 pure-`SU(2)` links, Wilson
  action, invariant group measure, exact local symmetry, regulated path
  integral, and gauge-fixing-independent correlation route. Its
  source-sensitive theorem reconstructs raw shared applicability before
  producing `DirectSourceStructuralFiniteRegulatorGaugeInvarianceExplanationAt`;
  it does not consume the established shared endpoint or ordinary explanation.
- A named proof-free regulated `SU(2)` model retains the selected description,
  spacing, action, loop quantity, and all nine shared semantic relation
  families. The context owns all four indices and the named model is its
  `selectedCalculation`; its exact-retention theorem is checked before route
  completion.
- Gauge invariance does not become representative-independent physical
  meaning without both an actual representation witness and orbit
  completeness.
- The finite-regulator shared component also contains a direct finite witness:
  every one of its four indices changes the realized base route, and every one
  of its nine relations changes an actually represented physical-value lane.
- The regulated calculation is kept distinct from the pure `SU(2)` theory and
  simulated finite-cutoff construction. Explicit theory/model and model/world
  bridges ground the exact model together with an actual lattice setup, without
  assuming the regulated calculation, invariance output, gauge-fixing
  conclusion, or established route.
- The final grounded result separately combines the independent grounding with
  Creutz's complete technical route and transfers all ten base claims.
- Representative-independent action and Wilson-loop values transfer only in
  the stronger theorem that explicitly assumes representation existence and
  orbit completeness; that theorem transfers all fourteen extended claims.
  The current Creutz vocabulary does not select a gauge configuration and
  physical state, so representation existence remains a visible theorem
  parameter rather than a paper-derived conclusion.
- The shared loop-area confinement component is realized through explicit
  calculation and interpretation bridges.
- The loop-area adapter consumes Creutz's established regulated gauge
  construction only after a separate paper-local admissibility theorem uses
  the validated finite-cutoff loop setup to justify the selected regime.
  Exact gauge invariance alone supplies neither numerical reliability nor an
  area law.
- The loop-fit route separately proves the selected loop/surface/source/tension
  setup and full shared route applicability. The established result is
  output-led: exact selected setup, fitted area law, equations (3.20)-(3.21),
  (4.3), and (4.4), linear potential, and confinement. Checked eliminators
  reconstruct the loop-fit calculation and both physical interpretation
  bridges.
- The complete loop-fit route derives `NonvacuousLoopAreaConfinementAt` at
  Creutz's named finite-cutoff model, so the selected regime, loop, surface,
  sources, tension, fitted area law, linear potential, and qualified
  confinement all hold directly rather than only through implication-valued
  bridge fields.
- `CreutzLoopAreaConfinementDerivation.finiteCutoffMonteCarloLoopFitAndStaticPotentialInterpretation`
  is a proof-free source token for the finite-cutoff calculation on journal
  pp. 2312-2314. `CreutzLoopAreaConfinementDerivationObtains` requires the
  lattice Monte Carlo construction, regulated calculation, equilibrium result,
  independent-start and finite-size reliability route, loop-tension setup,
  numerical fit, and separate potential and confinement interpretations. It
  does not absorb the later coexistence comparison or a continuum result.
- `loop_fit_source_inputs_realize_source_structural_loop_area_confinement_explanation`
  first derives reliable loop data from Creutz's independent numerical checks,
  then combines the exact source relation with the raw applicable loop-area
  route. It does not appeal to an established confinement endpoint or the
  ordinary structural explanation.
- `loop_fit_source_inputs_realize_source_gauge_and_loop_area_explanations`
  retains both source-sensitive stages: the pure-`SU(2)` regulated gauge
  construction and the later equilibrium-backed finite-cutoff loop fit. The
  conjunction keeps gauge provenance visible without promoting gauge
  invariance or numerical reliability alone into confinement.
- The source-order loop-fit route also derives
  `NonvacuousFiniteGaugeSupportedLoopAreaConfinementAt`, retaining
  the direct regulated-gauge child, established gauge route, admissibility
  bridge, selected loop setup, and direct confinement endpoint together.
- Creutz's Eq. (3.20) retains
  `ln W(C) = -K A(C) + O(P(C))`; Eq. (3.21) retains the lattice rewrite with
  `A(C) = a^2 N_0(C)`; Eq. (4.3) retains
  `W(S) = exp[-(A + B S + C S^2)]`; and Eq. (4.4) retains `C = a^2 K`.
  The reverse area-law-to-potential step is still an explicit interpretation
  premise, not a deduction from Eq. (3.20) alone.
- A named area-law predicate does not supply equations (3.20)-(3.21), and a
  named loop-fit predicate does not supply equations (4.3)-(4.4); finite
  countermodels enforce both distinctions while retaining positive
  expectation, tension, area/side, and spacing domains.
- The finite sampling countermodels retain normalized Gibbs weights, actual
  conditional update kernels, local detailed balance, a stationary ordered
  sweep, genuine distributional convergence, and a computed opposite-start
  discrepancy after thirty sweeps. They do not represent full SU(2) group
  support. The other paper-local countermodels retain an exact
  selected finite-loop fit, finite-spacing perturbative agreement, a bounded
  transition search with positive latent heat, and a scaling residual within
  uncertainty. They falsify only finite convergence, equilibrium
  interpretation, asymptotic area law, continuum confinement, transition
  exclusion, or coexistence; no constant proposition, enum truth table, or
  assumed countermodel conclusion replaces those distinctions.
- A named proof-free loop-area model retains the selected description, regime,
  loop, surface, source configuration, tension, and all seven shared relation
  families. The context owns all six indices and the named model is its
  `selectedCalculation`; its exact-retention theorem is checked independently
  of numerical reliability, fitting, and route completion.
- The regulated loop model is kept distinct from the pure `SU(2)` theory and
  represented finite-cutoff static-source situation. Explicit theory/model
  and model/world bridges ground the exact model and actual finite-cutoff
  loop/surface/source/tension setup without assuming the lattice construction,
  regulated calculation, reliability, fit, area law, or confinement route.
- The final grounded confinement theorem separately combines that independent
  grounding with the complete numerical route and transfers all eleven
  finite-regime claims. It does not transfer continuum confinement.
- Countermodels ground exact selected setup while withholding the area law and
  reject grounding from confinement outputs when selected setup is false. A complete six-index,
  seven-relation mutation audit are checked in the shared component.
- The shared loop-area component also contains a direct finite witness: every
  one of its six indices and seven relation families changes the realized
  nonvacuous confinement route itself.
- The independent-start and finite-size checks, their reliability
  interpretation, the Wilson-loop fit, and identification of the fitted
  string tension realize the shared validated-numerical-prediction component.
- The output-led established validated numerical prediction retains Creutz's
  exact selected-regime setup and direct protocol, validation, reliability,
  loop-fit, representation, and fitted-string-tension prediction outputs. It
  reconstructs both calculation/interpretation contracts and the complete
  shared route.
- A typed
  `CreutzValidatedNumericalPredictionDerivation.equilibriumCheckedFiniteSizeWilsonLoopFit`
  relation retains equilibrium sampling, independent-start and finite-size
  reliability inputs, the selected loop-tension setup, and the loop-fit
  calculation before any shared endpoint is used. The raw
  `loop_fit_inputs_make_shared_validated_numerical_prediction_route_applicable`
  theorem owns the generic route, while
  `loop_fit_source_inputs_realize_source_structural_validated_numerical_prediction_explanation`
  requires that typed source and does not consume an established prediction,
  ordinary explanation, loop-area-confinement endpoint, or continuum claim.
- `loop_fit_route_realizes_scoped_computational_evidence` maps that exact
  finite-cutoff run, fitted string tension, validation suite, and supported
  claim into the neutral computational-evidence contract.
- A paper-named proof-free numerical model fixes the lattice description,
  heat-bath algorithm, finite-cutoff regime, selected Wilson loop, fitted
  string tension, and all nine shared semantic relations. Its exact retention
  certificate is consumed by the main route theorem. The numerical context
  owns all five indices, including the fitted value.
- The finite calculation model is kept distinct from the regulated gauge
  theory and represented finite-cutoff loop measurement. Its grounding uses
  the valid measured-loop setup and exact model semantics without assuming
  reliability checks, the loop fit, area-law output, selected result, or
  established prediction. The grounded prediction theorem later retains the
  fitted string tension together with explicit theory/model and model/world
  bridges and does not transfer it to the continuum theory.
- `creutz_numerical_model_inputs_establish_theory_model_grounding` exposes
  this pre-fit grounding directly.
- The grounded loop-fit adapter exposes a named theory/world transfer
  certificate for all thirteen validated-numerical-prediction claims.
- The established loop-fit output directly exposes the selected fitted string
  tension and derives the nonvacuous numerical-prediction proposition, so the independent
  starts, finite-size checks, reliability bridge, fit, representation, and
  prediction hold at one selected model. This route is anchored by the run
  comparisons on p. 2312 and the finite-size loop stability and fitted string
  tension on p. 2313.
- The proof-free computational-evidence adapter has no mathematical-
  certification, physical-establishment, or continuum-transfer relation;
  those questions remain separate paper-local or domain-limit propositions.
- The heat-bath adapter exhaustively transfers every shared
  equilibrium-sampling claim while retaining the asymptotic, not finite-run,
  scope of the convergence argument.
- The source-sensitive regulated-gauge/confinement composition preserves
  independent pure-SU(2) gauge and finite-loop confinement explanations plus
  Creutz's actual joining history: exact regulated gauge symmetry,
  detailed-balance equilibrium, independent ordered/random starts, finite-size
  validation, statistical uncertainty, and printed equations (3.20), (3.21),
  (4.3), and (4.4). The finite constant/perimeter/area fit is not identified
  with Wilson's analytic minimal-surface expansion or promoted to a
  continuum-confinement proof.
- The active formalization contains no `sorry`, `admit`, or custom axiom.
