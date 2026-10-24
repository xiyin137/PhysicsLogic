# Miller 1964 Formalization Target

## Primary Source

R. H. Miller, *Irreversibility in Small Stellar Dynamical Systems*,
The Astrophysical Journal **140** (1964), 250-256.

The archived original NASA ADS scan and provenance record are in:

`references/paradigm/classical-mechanics/miller-1964/`

## Required Formal Content

`PhysicsLogic/Papers/Miller1964.lean` must distinguish:

1. deterministic, time-reversible Newtonian evolution from numerical
   trajectory predictability;
2. the paired finite-precision initial conditions from the later separation
   calculation;
3. control of first integrals and reproduction at reduced time step from the
   reported divergent phase-space tracks;
4. exponential separation and its fitted rate from a generic chaos label;
5. close-encounter amplification from the collective inverse-square-force
   comparison, retaining the actual survey `n = 4, 8, 12, 16, 24, 32` and
   the measured `0.2 <= tau * (d log Delta / dt) / n <= 0.3` range;
6. the inverse-sixth-power comparison from the inverse-square conclusion;
7. qualified macroscopic irreversibility from microscopic irreversibility;
8. failure of selected individual point prediction from failure of ensemble
   averages.

## Shared-Framework Test

Miller 1964, Portegies Zwart-Boekholt 2014, and Lorenz 1963 independently
realize `Framework/FinitePrecisionTrajectoryPredictability.lean`.

The shared route contains only a paper-local deterministic classification, an
explicit bridge from that classification to forward uniqueness of the
selected trajectory relation, two finite-resolution-compatible initial
states, a paper-local selected-time divergence calculation, and an explicit
bridge saying that reliable point prediction would exclude that divergence.
The reference trajectory makes selected evolution nonvacuously unique.
Miller's exponential-rate,
encounter, force-law, irreversibility, and ensemble-scope claims remain
paper-local.

`miller_parallel_experiment_realizes_structural_prediction_failure_explanation`
uses Miller's pp. 253-256 parallel setup, explicit trajectory determinism,
separation calculation, and reliability bridge to realize the shared typed
structural explanation directly. The explanation is not reconstructed from
the packaged shared predictability limit.

`miller_parallel_experiment_realizes_source_structural_prediction_failure`
retains the distinct token
`controlledParallelNBodyPerturbationAndPhaseSpaceSeparation`. Its raw relation
contains the reversible equal-mass inverse-square setup, common numerical
protocol and time step, perturbation above roundoff, first-integral and
reduced-step checks, measured separation, trajectory determinism, and
prediction criterion.

The established shared endpoint is exact selected semantics conjoined with
`NonvacuousFinitePrecisionPredictabilityAt`. The direct proposition consumes all seven
selected indices and all eight relation families. Miller's pp. 253-256
provide the source pattern: controlled parallel phase-space tracks separate,
the calculated path does not continue along one physical trajectory, and
recourse to higher precision does not restore reliability of the selected
individual N-body calculation.

`parallel_setup_and_determinism_realize_shared_selected_setup` maps Miller's
complete controlled parallel experiment and explicit noncrossing/uniqueness
bridge to the selected pre-output grounding boundary. The established
endpoint is then constructed directly from that setup, the separated
trajectory pair, nonvacuously unique reference evolution, and prediction
failure. It does not store the implication-valued calculation or reliability
contracts as evidence.

`shared_nearby_setup_replays_parallel_experiment_setup` reconstructs the full
parallel experiment from the shared validity, deterministic, admissibility,
finite-resolution, and compatibility facts plus Miller's local reversibility,
equal-mass, numerical-protocol, time-step, and roundoff controls. Both the
divergence calculation and reliability bridge use that reconstructed setup.

## Printed-Formula Domain Audit

The parallel and encounter countermodels retain positive phase-space
separation, angular-error and encounter scales, and an amplification factor
above one while withholding the printed equations. No constant named-output
predicate replaces these distinctions.

## Collective Inverse-Square Survey

The central p. 255 conclusion is a finite measured particle-count family, not
an uninterpreted collective-effect label. Every original count `4, 8, 12,
16, 24, 32` has an actual represented sample with positive count, mean
encounter interval `tau`, logarithmic phase-space separation rate `lambda`,
and relaxation time `t_relax`. The selected source values satisfy

`lambda * t_relax = 1`

and the reported physical band

`1/5 <= tau * lambda / n <= 3/10`.

Lean derives the resulting source-compatible relaxation bounds

`(10/3) * tau / n <= t_relax <= 5 * tau / n`.

The abstract's `about 4 tau / n` estimate is therefore not silently promoted
to an exact equality. The rate band is asserted only for the six experimental
counts. It does not extrapolate to arbitrary `n`, and it does not replace the
separate binary-encounter estimate, short-range-force comparison, or open
ensemble-validity question.

## Acceptance Criteria

- The original paper is archived and checksum-audited.
- Every main route terminates in a substantive Lean theorem.
- The four-route source map fixes its direct predecessor graph, transitive
  dependency closure, and selected exported outputs; internal encounter and
  short-range bookkeeping is not exported as a downstream conclusion.
- Implication-valued separation, encounter, collective-scaling, short-range,
  irreversibility, determinism, and prediction contracts remain premise-free
  source hypotheses. Only result steps apply them to checked setup or
  predecessor claims.
- Every premise-aware coverage step reconstructs its conclusion from the
  exact `ClaimsHold` map named by the source-map rule; route certificates are
  used only to certify dependency closure, not to mine output propositions.
- `all_routes_are_semantically_realizable` constructs all four routes from
  raw paper inputs, with `route_semantic_realization_is_exhaustive` retained
  as its compatibility alias.
- Numerical controls are retained in the established divergence result.
- The collective conclusion retains all six inhabited original count samples,
  their positive measured rates, the source's actual `0.2-0.3` dimensionless
  range, and the separately derived positive relaxation-time bounds.
- The finite measured range is not replaced by one selected sample, six
  unmeasured count labels, an exact `4 tau / n` identity, or an unrestricted
  all-particle-count scaling law.
- Shared divergence and reliability stages reconstruct the full parallel
  experiment from the supplied shared trajectory setup before applying
  Miller's setup-indexed calculations.
- The source-sensitive theorem consumes the raw controlled parallel route and
  cannot use the ordinary explanation, established endpoint, or nonvacuous
  endpoint as a premise.
- The ensemble question remains an open obligation.
- The established paper route realizes the direct nonvacuous shared
  finite-precision predictability proposition.
- Countermodels separate conserved first integrals from trajectory agreement
  and point-prediction failure from ensemble failure.
- Five additional physical countermodels separate positive exponential growth
  from the collective band, one valid sample from the complete six-count
  survey, complete count coverage from measured rates, the observed band from
  an exact central relaxation law, and the finite survey from unbounded
  particle-number extrapolation.
- The checked shared scope-boundary witness retains distinct inputs with
  initial distance `1/10^9` within resolution `1/10^8`, separated outputs
  at distance one beyond prediction resolution `1/10`, two identical
  candidate successors of the same reference input and exactly one physical
  successor, and zero tested ensemble realizations. This matches pp. 253-256:
  the phase-space separation grows by `10^8-10^9`, deterministic
  trajectories remain unique, and validity of ensemble averages is explicitly
  left open.
- The shared adapter constructs an exact fifteen-component proof-free model,
  proves paper-local semantic retention, and uses that certificate in route
  applicability.
- `StellarDynamicsDeterminismRealization` remains an explicit imported
  physics/mathematics premise anchored to Miller's statement that physical
  phase-space trajectories cannot cross; the deterministic classification
  alone does not establish the shared route.
- Its context owns Miller's selected stellar system, paired initial states,
  time, two resolutions, and stellar regime; the named model is the resulting
  `selectedModel` rather than a candidate-indexed reconstruction.
- Theory/model/world grounding requires the exact selected model, Miller's
  complete parallel-experiment setup, and the explicit trajectory-
  determinism realization. It does not consume the separation calculation,
  reliability bridge, divergent final states, or established prediction
  limit.
- The paper grounding theorem supplies the selected pre-output setup
  certificate to the generic constructor and does not reconstruct its transfer
  proof locally.
- A checked countermodel has a complete selected finite-resolution setup and
  grounding while state separation, the direct endpoint, and the established
  result are false.
- A named grounded certificate transfers every retained finite-precision
  trajectory claim to Newtonian stellar theory and the selected stellar
  system.
- Every source-map atom and route has exhaustive semantic coverage.
- Source, policy, build, formal-logic, and axiom audits pass.
