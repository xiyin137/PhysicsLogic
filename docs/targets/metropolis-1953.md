# Metropolis et al. 1953 Formalization Target

## Primary source

Nicholas Metropolis, Arianna W. Rosenbluth, Marshall N. Rosenbluth,
Augusta H. Teller, and Edward Teller,
*Equation of State Calculations by Fast Computing Machines*,
Journal of Chemical Physics 21 (1953), 1087-1092.

The archived original is:

- `references/paradigm/statistical-mechanics/metropolis-1953/metropolis-1953.pdf`

## Actual Finite-Run Diagnostic

The source report's pp. 7-8 explicitly uses a finite ensemble argument and
leaves its convergence rate unspecified. `FiniteMetropolisRun` now tests
that distinction with a complete two-state accept/reject chain, rather than
independently assigned bias numbers. At `kT=1`, energies `0, log(3)`
give canonical weights `3/4,1/4`. Symmetric proposal probability `q`
gives uphill probability `q/3`, downward probability `q`, and an
explicit rejected-attempt contribution to the diagonal.

The actual law after `n` attempts differs from equilibrium by
`(1-4q/3)^n` times its initial difference. Lean proves normalization,
detailed balance, positive transitions, and convergence of every state
probability. For any chosen length, a smaller positive proposal can leave
probability bias at least `1/8`. The existing 64-attempt diagnostic now
computes that bias and rejects tolerance `1/100`; it does not reproduce
the historical rigid-disk production run or assign its error.

## Equilibrium Versus Dynamics

The original report p. 4, equation (2), separates the momentum integral
from the configuration-space equilibrium average. The local moves on
pp. 5-8 supply a sampling rule, not a calibrated molecular trajectory.
The finite diagnostic now compares two actual valid proposals, `3/8` and
`3/4`, with the same canonical law `(3/4,1/4)`. Both satisfy detailed
balance and converge. Their normalized consecutive-configuration laws
have equal marginals but different joint probabilities: the centered
occupation's adjacent-update correlations are `3/32` and `0`.

`canonical_sampling_does_not_determine_adjacent_step_correlations` replaces
the old assigned-clock and energy-residual countermodel. A separate
branching proof rules out a deterministic update on these retained
configuration states alone. It does not rule out hidden momenta or bath
variables, nor claim that stochastic open-system dynamics is unphysical.
These are constructed inference diagnostics, not reconstructions of the
original rigid-disk trajectories or their physical-time correlations.

## Distribution, Retained State, And Larger-State Realization

The actual kernel now directly realizes the existing dynamics paradigm on
normalized probability laws and, separately, on retained configurations.
At a populated initial configuration, positive transitions supply genuine
branching even though the probability law has a unique next value.
The point-mass test and the paradigm's relational uniqueness test agree for
finite stochastic kernels.

A constructed two-coordinate swap dynamics starts from the actual joint
law `pi(i)K(i,j)` and reproduces the same observed one-step statistics.
Its full-state evolution is deterministic. After two swaps it returns to
the initial observed state, but the actual `q=3/8` sampler has two-step
joint mass `9/64` for `(false,true)`. The fidelity boundaries retain the
existing canonical, balance, and convergence guarantees while separating
these three dynamical levels. This construction is not molecular dynamics,
an implementation of the original random-number generator, or a claim that
no deterministic larger-state model could realize the full Markov history.

## Required formal content

`PhysicsLogic/Papers/Metropolis1953.lean` must distinguish:

1. the finite periodic interacting-particle model from the infinite
   substance it is intended to approximate, including the rapid-potential-
   falloff condition under which the minimum periodic image contribution is
   sufficient;
2. the canonical equilibrium target from the numerical method used to sample
   it, retaining original equation (2) as actual value-level data: positive
   `kT`, the Boltzmann-weight configuration integral, its positive partition
   denominator, the normalized admissible configuration density, and the
   weighted observable numerator after independent velocity-based momentum
   separation;
3. naive uniformly sampled, Boltzmann-weighted configurations from the
   modified importance-sampling construction, with the close-packing
   weight-concentration calculation separated from the resulting
   impracticality assessment;
4. the positive-width symmetric local displacement proposal, periodic
   wraparound, successive particle attempts, finite move probability, and the
   selected update's implementation of that proposal from the
   energy-dependent acceptance rule;
5. conditional acceptance of downhill moves and conditional probabilistic
   acceptance of uphill moves, with the uphill probability explicitly equal to
   `exp(-DeltaE/kT)`, together with retention of the old configuration after
   rejection;
6. pairwise balance of actual positive equilibrium fluxes from the printed
   equation-(2) canonical state weights, equal positive forward/reverse
   proposal probabilities, the uphill transition
   `T_rs = P_rs exp(-DeltaE/kT)`, the downhill transition `T_sr = P_sr`,
   the checked source equality `p_r T_rs = p_s T_sr`, and the actual
   global population-flux equality for every admissible configuration pair;
7. configuration-space accessibility as the reflexive-transitive closure of
   actual strictly positive update-transition probabilities between every
   pair of admissible configurations, obtained from repeated local moves in
   the finite periodic cell independently of the balance calculation; a
   disconnected two-state Markov kernel satisfies global detailed balance
   while lacking any finite positive-probability path between components;
8. asymptotic equilibration from any claim about the finite convergence rate;
9. equilibrium sampling updates from physical molecular dynamics;
10. the rigid-sphere specialization from the arbitrary-potential algorithm;
11. the virial/contact-density calculation from the Monte Carlo estimator,
    retaining equations (7)-(10): the Clausius virial identity, kinetic-energy
    relation, averaged contact force, negative internal virial, and both
    kinetic-energy and `NkT` forms of the rigid-sphere pressure equation;
12. the finite-cycle numerical equation-of-state evidence from an exact
    thermodynamic-limit result;
13. reported statistical errors from systematic finite-size and equilibration
    limitations.

## Paradigm integration

The finite-cycle route directly realizes
`Paradigm/ComputationalEvidence.OpenScopedComputationalEvidenceAt`. Transient
removal, the reported statistical-error assessment, and the free-volume and
virial comparisons form a nonempty selected passing family. Finite-size
systematic control is separately relevant and unpassed. The exact
thermodynamic-limit equation of state is therefore not mathematically
certified by this route.

The finite-run evidence remains in the proof-free
`toEquationOfStateComputationalEvidenceContext`. Only the separate
`toEquationOfStateMathematicalCertificationContext` contains the paper's
thermodynamic-limit proof-status relation; it adds no generic physical-
establishment or finite-to-infinite transfer claim.

The asymptotic canonical-sampling route separately realizes
`RouteStructuralEquilibriumSamplingExplanationAt`. Its source-granular adapter
starts from the finite-periodic setup and calculation, canonical-target setup
and reduction, modified-update setup and acceptance calculation, and separate
balance and accessibility calculations. It constructs the paper's packaged
target and balance results internally before consuming the asymptotic
equilibration calculation and canonical-ensemble interpretation. The theorem
uses no shared established or nonvacuous endpoint and certifies neither a
mixing rate nor a finite numerical run.

The stronger source-sensitive adapter records
`symmetricProposalAcceptanceAndPairwisePopulationFlow`.
`metropolisEquilibriumSamplingDerivationObtains` requires the complete
pp. 1088-1089 source chain, including rejected configurations counted as
repeated samples and the pairwise population-flow argument.
`metropolis_source_inputs_make_shared_equilibrium_sampling_route_applicable`
constructs the common route directly, and
`symmetric_proposal_acceptance_and_population_flow_realize_source_structural_equilibrium_sampling_explanation`
adds provenance without consuming `CanonicalSamplingResult`, the established
shared endpoint, or the source-neutral explanation.

The source additionally realizes the separate shared
`CanonicalGibbsNormalization` framework directly from its finite periodic
model, canonical-target setup, and equation-(2) momentum-reduction
calculation. Its actual normalization is a configuration-space measure
integral rather than Jaynes's finite enumerated-energy sum. A two-point
measure witness has partition `3/4`, densities `4/3` and `2/3`, and
weighted observable average `1`, explicitly allowing a normalized continuous
density greater than one. The canonical target alone supplies neither
detailed balance nor finite convergence, physical molecular dynamics, or an
exact thermodynamic-limit equation of state. A paper-local countermodel keeps
a named canonical target while falsifying the printed partition denominator.

## Acceptance criteria

- The original report anchors every substantive claim and inference step.
- Every declared source route has a semantic realization theorem.
- Every result step recovers its inherited finite-model, canonical-target,
  modified-update, canonical-sampling, rigid-sphere, virial-pressure, or
  finite-evidence proposition from its checked `ClaimsHold` map before using
  it. Route certificates establish predecessor availability only; local setup
  propositions do not smuggle those predecessor results in as fresh
  assumptions.
- The finite-cell, canonical-target, naive-method, update, rigid-sphere,
  virial, numerical, and scope setups are independent local hypotheses.
  Certified predecessor outputs appear only at the result steps whose primary
  theorem signatures actually consume them.
- Implication-valued finite-model, canonical-reduction, naive-sampling,
  acceptance, balance, accessibility, equilibration, ensemble-interpretation,
  rigid-sphere, virial, and numerical contracts remain independent named
  hypotheses. Result steps apply them to the selected setup and predecessor
  outputs rather than falsely deriving the contracts from those outputs.
- Exhaustive semantic coverage starts from nineteen raw paper-local setups,
  calculations, interpretation, and scope inputs, constructs all eight routes
  in source order, and accepts no completed route certificate as a premise.
- The balance, accessibility, equilibration, virial, and numerical
  calculations occur as named proposition hypotheses with exact outputs.
- The virial result retains a selected value-level
  `RigidSphereVirialFormulaReadout` for equations (7)-(10), rather than
  allowing `pressureEquationCalculated` to stand in for the Clausius,
  contact-force, internal-virial, and pressure equalities. A checked theorem
  derives that the positive contact correction makes `PA` strictly exceed the
  ideal `NkT` term, and a finite countermodel keeps a named virial-pressure
  calculation true while falsifying the source equations.
- The finite periodic model retains rapid potential falloff separately from
  periodic replication, and the minimum-image reduction is a calculated
  output rather than an automatic consequence of periodicity.
- The naive close-packing argument is a named proposition-valued calculation,
  and its impracticality assessment is the checked output rather than an
  implication-shaped evidence placeholder.
- The selected energy observable gives a real-valued proposed energy change.
  Downhill and uphill are the incompatible inequalities `DeltaE < 0` and
  `0 < DeltaE`; they are retained as conditional update branches rather than
  simultaneous facts about one selected move.
- The uphill branch retains positive `kT` and the equality of the selected
  acceptance probability with `exp(-DeltaE/kT)`. A checked theorem derives
  that this probability lies strictly between zero and one, and a finite
  countermodel blocks replacing the exponential by a unit-probability label.
- The modified update retains the normalized equation-(2) canonical target.
  `PositiveSymmetricProposalPairAt` selects admissible states with equal
  positive directional proposal probabilities;
  `UphillPairTransitionFormulaAt` retains both the acceptance-weighted uphill
  transition and unsuppressed reverse transition. Lean derives positive
  `PairwisePopulationFluxBalanceAt` from the actual Boltzmann factors and
  preserves `CanonicalPairwisePopulationFluxAt` in both
  `PairwiseBalanceResult` and `CanonicalSamplingResult`.
- A normalized two-state countermodel has canonical populations `(2/3, 1/3)`
  and uphill acceptance `1/2`, but discarding rejected attempts changes the
  uphill transition to one and destroys directional population balance.
  Another retains the correct acceptance-weighted transition but uses
  noncanonical populations `(1/2, 1/2)`, again falsifying the source flux
  equality.
- A countermodel blocks promotion from the canonical target and naive setup
  alone to the impracticality assessment.
- The paper-local countermodels retain positive thermal/pressure domains,
  Boltzmann weight and kinetic normalization, symmetric proposal rates and
  target-weighted flow, normalized canonical and noncanonical populations,
  rejected-attempt-sensitive transitions, disconnected reach probability,
  local displacement
  and missing wrap/move/attempt data, sixty-four-cycle finite bias, the
  reported three-percent statistical error with a larger finite-size shift,
  and explicit interface/other-image values. They falsify only the missing
  balance, accessibility, finite rate, identification of update-index dynamics, thermodynamic or
  finite-size control, phase coverage, or minimum-image conclusion; no
  constant proposition or truth-table token replaces these distinctions.
- A balance identity does not silently imply convergence without the
  paper-local accessibility and equilibration argument.
- Accessibility consumes the certified finite periodic model together with
  the positive proposal window, periodic wraparound, successive particle
  attempts, finite local-move probability, and selected-update implementation;
  a bare local proposal does not supply those reachability inputs.
- The complete equilibrium target, validity, detailed-balance, accessibility,
  paper-local equilibration calculation, and interpretation inputs prove a
  separate shared route-applicability theorem before the shared
  equilibrium-sampling conclusion is derived.
- The source-local finite-model, target, update, balance, accessibility,
  equilibration, and interpretation inputs directly realize the route-bounded
  structural explanation without accepting `CanonicalTargetResult`,
  `PairwiseBalanceResult`, or the shared established result as theorem
  premises.
- The source-sensitive explanation retains the typed Metropolis
  accept/reject-and-population-flow derivation. A complete common route and
  ordinary explanation cannot reconstruct it when its independent source
  relation is false.
- A named proof-free sampling model retains the selected finite-periodic
  description, finite-model regime, update, canonical ensemble, and the exact
  validity, target, balance, accessibility, convergence, and
  equilibrium-production relations. Its retention certificate is consumed by
  route applicability.
- The sampling context itself fixes those four selected indices, and the named
  model is its `selectedModel`; no arbitrary candidate may define selection by
  supplying its own indices.
- A finite framework witness realizes the complete asymptotic route while its
  selected finite run remains unestablished, and direct activity theorems make
  all four indices and six relations affect route-used propositions.
- The established shared result is definitionally exact selected semantics
  plus the direct nonvacuous output; it stores no calculation or route proof.
  The setup, paper-local equilibration contract, interpretation bridge, and
  route are reconstructed from the inhabited output relations.
- The established technical route does not itself supply theory/model/world
  grounding. A separate paper-local interpretation identifies the modified
  Monte Carlo framework as the theory and an accessible finite-periodic
  canonical sampling process as the represented world.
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
  conclusion, to both the modified Monte Carlo theory and the represented
  accessible sampling process.
- Asymptotic convergence does not supply a finite convergence rate.
- Counting a rejected move as a repeated old configuration remains an
  explicit requirement of the algorithm.
- The numerical Monte Carlo chain is not identified with molecular dynamics.
- `finite_cycles_realize_open_scoped_computational_evidence_without_thermodynamic_proof`
  retains both the witnessed open finite-size check and the absence of an
  exact thermodynamic-limit proof.
- The shared equilibrium-sampling component is used only if Creutz 1980
  independently realizes the same balance-to-equilibrium inference.
- The active formalization contains no `sorry`, `admit`, or custom axiom.
