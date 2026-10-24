# Equilibrium Sampling

`PhysicsLogic/Framework/EquilibriumSampling.lean` is shared by Metropolis et
al. 1953 and Creutz 1980.

The formal route retains:

1. four context-owned selections: description, regime, update, and equilibrium
   ensemble, whose unique combination is exposed as `selectedModel`;
2. an exact proof-free model equal to that `selectedModel`, rather than a
   candidate whose own indices define what counts as selected;
3. the model's exact validity, equilibrium-target, detailed-balance,
   target-space-accessibility, asymptotic-convergence, and
   equilibrium-production relation families;
4. a paper-local calculation establishing asymptotic convergence;
5. a separate bridge interpreting convergence as production of the selected
   equilibrium ensemble.

The established result is definitionally output-led: it is exact selected
semantics conjoined with `NonvacuousEquilibriumSamplingAt`, not a stored
calculation or applicability proof. The direct proposition requires validity,
equilibrium targeting, detailed balance, target-space accessibility,
repeated-update convergence, and equilibrium production to hold together on
one selected model. From those inhabited relations the framework reconstructs
the setup, paper-local calculation contract, interpretation bridge, and
complete route whenever a downstream theorem needs their logical shape.

The complete route now also projects to the structural-explanation interface.
`EquilibriumSamplingStructuralConstraint` and
`AsymptoticEquilibriumSamplingPhenomenon` are distinct proof-free types that
retain the selected description, regime, update, and ensemble. Constraint
satisfaction additionally requires exact model selection, valid equilibrium
targeting, detailed balance, target-space accessibility, the asymptotic
convergence calculation, and the separate equilibrium interpretation bridge.
The generic theorem applies the calculation and bridge directly; it does not
consume `EstablishedEquilibriumSamplingAt` or
`NonvacuousEquilibriumSamplingAt`.

The result realizes all twelve `EquilibriumSamplingClaim` cases, including
exact selected semantics.
`metropolis_route_transfers_every_shared_equilibrium_sampling_claim` and
`heat_bath_route_transfers_every_shared_equilibrium_sampling_claim` now have
policy-enforced `theoryEntails` and `trueIn` conclusions for every claim.
Both paper adapters derive this direct established proposition from their
original source-shaped routes.

Metropolis realizes accessibility as the reflexive-transitive closure of
strictly positive actual update-transition probabilities: every pair of
admissible configurations must be joined by a finite sequence of local
moves. Its detailed-balance relation is likewise the actual all-pairs
canonical population-flux equality. A disconnected two-state Markov kernel
satisfies that global equality but has no positive-probability path between
its components. Creutz realizes accessibility through successive single-link
heat-bath replacement drawn from the entire group. These paper-local
mechanisms remain distinct, and neither source-local condition imposes a
Markov-kernel representation on the shared framework.

Metropolis's source-local balance premise also retains the actual original
population-flow equation. For admissible configurations connected by an
equal positive proposal, its normalized canonical weights, Boltzmann-weighted
uphill transition, and unsuppressed reverse downhill transition yield
`p_r T_rs = p_s T_sr`. Both directional state weights and transition
probabilities are positive. The final paper-local sampling result preserves
that checked equation; the shared framework deliberately receives only the
common detailed-balance conclusion, without imposing accept/reject dynamics
on Creutz's heat bath.

Metropolis's direct explanatory adapter reconstructs the finite periodic
model, canonical target, modified update, pairwise balance, and accessibility
from their source-local setups and calculations before adding equilibration
and interpretation. Creutz's direct adapter keeps
`HeatBathEquilibrationCalculation` and
`HeatBathEquilibriumInterpretation` as separate inputs. Neither adapter uses
the shared established endpoint.

## Source-Sensitive Derivation Projection

The source-neutral explanation intentionally retains only the common
equilibrium-sampling route. `EquilibriumSamplingDerivationConstraint` adds one
typed paper-local derivation and the independent proposition
`derivationObtains sourceDerivation`; it still contains no balance,
accessibility, convergence, or equilibrium-production output.
`toSourceSensitiveStructuralExplanationContext` requires the exact selected
model, the realized derivation, and the complete common route.

Metropolis's token is
`symmetricProposalAcceptanceAndPairwisePopulationFlow`. Its realization
retains the original pp. 1088-1089 chain: finite periodic and canonical
reductions, a symmetric positive-width local proposal, unconditional downhill
acceptance, Boltzmann-weighted uphill acceptance, rejected configurations
counted again, reachability, pairwise ensemble flow, asymptotic equilibration,
and canonical interpretation.
`metropolis_source_inputs_make_shared_equilibrium_sampling_route_applicable`
constructs the common route directly from those source contracts, and
`symmetric_proposal_acceptance_and_population_flow_realize_source_structural_equilibrium_sampling_explanation`
adds the typed provenance.

Creutz's distinct token is
`fullGroupSingleLinkHeatBathAndDetailedBalance`. It retains the regulated SU(2)
lattice predecessor, replacement of each link by an entire-group draw from
the conditional Boltzmann density, detailed balance and full target-space
access, repeated-update equilibration, and the later equilibrium
interpretation on p. 2309.
`full_group_single_link_heat_bath_realizes_source_structural_equilibrium_sampling_explanation`
starts from those separate contracts rather than an established shared
endpoint.

The generic accessor proves that the stronger explanation exposes its
derivation relation.
`source_structural_equilibrium_sampling_explanation_entails_ordinary_explanation`
forgets only that relation, retaining the same common route and asymptotic
sampling phenomenon. A finite countermodel keeps route applicability, the
established sampling endpoint, and the ordinary explanation while making the
source relation false. Therefore common asymptotic outputs cannot reconstruct
either the Metropolis accept/reject derivation or the Creutz heat-bath
derivation.

Metropolis fixes the finite-periodic description, finite-model regime,
modified local update, and canonical ensemble. Creutz fixes the periodic
lattice description, finite-cutoff regime, heat-bath algorithm, and selected
equilibrium ensemble. Both papers use the resulting `selectedModel` and prove
its exact retention certificate before route applicability.

Grounding requires `SelectedEquilibriumSamplingSetupAt`: the same exact-model
certificate together with the actual valid target, balance, and accessibility
setup. It assumes neither an equilibration calculation nor convergence nor
equilibrium production. A false setup therefore cannot ground a model, while
a complete setup with convergence still absent can be grounded without making
the technical route applicable. It cannot be recovered merely from a
downstream sampling conclusion. A ten-component
mutation audit changes each selected index or relation independently. Every
index mutation fails the original context's exact-selection proposition, and
every relation mutation fails exact retained semantics. A separate finite
witness realizes the complete asymptotic sampling route while keeping the
selected finite-run predicate false. Direct activity theorems additionally
show that every index mutation breaks setup and every relation mutation
breaks the setup, equilibration calculation, or interpretation bridge that
consumes it. A second direct mutation audit makes each of the four selected
indices and six relation families falsify `NonvacuousEquilibriumSamplingAt`
itself, so the nonvacuity claim does not depend on exact-record equality.

Countermodels show separately that detailed balance and target-space
accessibility do not supply one another, their conjunction does not supply
the equilibration calculation, convergence does not identify the target or
its physical interpretation, and completed outputs do not reconstruct
missing setup or source provenance. The false-setup countermodel makes both implication-valued
calculation contracts true while every direct sampling relation is false, yet
cannot satisfy the grounding contract. A setup-complete model with no
convergence witnesses the converse separation: grounding can hold while the
route and established output fail. This asymptotic route does not itself
construct a Markov kernel, prove ergodicity, or supply a mixing time or a
finite-run error estimate. The finite-kernel realization below is separate. In
particular, asymptotic equilibration does not certify that a selected finite
run has converged.

The paper-local countermodels now preserve the source distinctions at the
value level. Metropolis retains positive thermal and proposal domains,
Boltzmann weight, symmetric proposal rates, pairwise target flow, local-move
and periodic-wrap data, finite cycle count, pressure estimate, and the
reported three-percent statistical error while separately falsifying balance,
reachability, finite-run tolerance, determination of adjacent-update dynamics, finite-size
control, two-phase coverage, or minimum-image sufficiency. Two normalized
two-state witnesses separately show that discarding rejected attempts and
using non-Boltzmann population weights destroy the directional population
flux equality. Its virial witness
keeps the positive rigid-sphere domain and `E_kin = N kT` while falsifying the
Clausius boundary identity. Creutz's finite sampling witnesses retain actual
conditional-Gibbs kernels, local detailed balance, a stationary ordered sweep,
and genuine distributional convergence. They compute finite-run discrepancies
and compare distinct normalized equilibrium laws; they do not represent full
SU(2) group support. Its other witnesses retain positive loop/tension/spacing
domains, the finite-loop fit, perturbative-scaling agreement, and a bounded
observation window. Together they separately falsify finite convergence, equilibrium
interpretation, printed area/fit equations, asymptotic area law, continuum
confinement, transition exclusion, or coexistence proof. No constant
proposition, enum truth table, or assumed countermodel conclusion replaces
these physical distinctions.

Additional countermodels make the explanatory boundary explicit. A model can
have both asymptotic convergence and equilibrium-production outputs while its
validity premise is false; the phenomenon obtains, but no complete route or
structural explanation exists. A second model converges under repeated
updates while the interpretation bridge and selected equilibrium-production
output are false. Conversely, the complete structural explanation can hold
while the selected finite-run predicate remains false. The explanation is
therefore algorithmic and asymptotic: it is not physical-time dynamics, a
mixing-time bound, or a finite-run numerical certificate.

## Finite Stochastic Updates

`FiniteTransitionKernel` now supplies a separate actual finite-matrix
realization for the discrete-work cases of Jarzynski 1997 and Crooks 1999.
Stochastic rows, normalized state weights, stationarity, and detailed balance
are different predicates on the same transition matrix and probability law.
Stochastic evolution preserves normalization. Detailed balance and
stochastic rows derive stationarity, and a normalized stationary law has an
actual positive-probability transition.

A three-state directed cycle is stationary but not detailed-balanced.
A detailed-balanced two-state alternating update need not equilibrate an
arbitrary preparation in one step. Neither result supplies asymptotic
convergence, an ergodicity theorem, a mixing rate, or a physical clock.
The identity kernel represents a pure controlled energy change with no
state update. The driven-work parent consumes the actual stationary-update
contract, not the source-specific asymptotic sampling result.

## Repeated Updates And Finite Runs

The finite kernel API now computes ordered compositions, evolved laws after
any number of updates, and observable means. If each local kernel preserves
the same target, their ordered composition preserves it too. Local detailed
balance gives the order-reversed identity

```text
pi(i) (K1 K2)(i,j) = pi(j) (K2 K1)(j,i).
```

It does not generally give detailed balance for the same ordered sweep.
Commuting local kernels are a sufficient additional condition. Creutz's main
setup now requires the Boltzmann and detailed-balance conditions for every
local link replacement, not just the selected link and not an unqualified
same-order sweep. Its complete SU(2) convergence calculation remains an
explicit input.

The public `refresh` kernel is `(1-p) I + p pi`. For normalized initial
and target laws and `0 < p <= 1`, Lean derives both

```text
mu_n(i) = pi(i) + (1-p)^n (mu_0(i)-pi(i))
mu_n(i) -> pi(i).
```

A separate backward observable calculation `K f = lambda f` derives the
actual mean `E_mu_n[f] = lambda^n E_mu_0[f]`. A decaying mode has zero
asymptotic mean, but that limit does not remove its finite residual.

Metropolis's finite diagnostic has energies `0, log(3)` at `kT=1`,
canonical weights `(3/4,1/4)`, and symmetric proposal probability `q`.
Its uphill transition is `q/3`, its reverse is `q`, and its lower-state
diagonal explicitly includes rejected attempts. The exact kernel is the
refresh kernel with `p=4q/3`. For any chosen length `n`, selecting
`q=3/(8(n+1))` keeps all transition probabilities positive and gives genuine
distributional convergence, while the selected probability bias at that
length is at least `1/8`. The 64-attempt boundary now uses this actual law
and a `1/100` tolerance; it no longer assigns an asymptotic or finite bias.

Creutz's independent finite diagnostic uses two binary spins with Gibbs
weights `(1-epsilon)/2` for each aligned configuration and `epsilon/2`
for each opposed configuration. Each update resamples one spin from its
exact conditional distribution, with the other fixed. The first-then-second
sweep is stationary but, at `epsilon=1/4`, is not detailed-balanced.
Its last-spin mode decays by `(1-2 epsilon)^2` per sweep. Lean derives the
full evolving probability law and its limit. For any length `n`,
`epsilon=1/(8(n+1))` retains an opposite-preparation mean discrepancy of
at least one. The 30-sweep boundary therefore fails a `1/20` criterion
despite genuine asymptotic convergence. A separate normalized uniform
comparison law is not the calculated correlated equilibrium law.

These are finite mechanism diagnostics, not reproductions of the rigid-disk
data, Creutz's ordered/random-start curves, or an SU(2) lattice. They test
the inference from correct sampling mechanisms or limits to finite-run
certification without changing the papers' imported full-model obligations.

The independent consumer uses a different three-state target
`(1/2,1/3,1/6)`, refresh probability `1/5`, and observable `(0,2,5)`.
It checks actual finite probabilities, their limits, and a nonzero
five-update bias. Two separate three-state local kernels verify the reversed
schedule identity and produce different finite preparations in opposite
orders, despite a common stationary target. Nine additional public-API
dependencies are audited without paper imports or production controls.

## Equilibrium Marginals And Update-Index Correlations

The actual consecutive-configuration law is `J(i,j)=pi(i) K(i,j)`.
`StationaryJointLawAt` requires its normalization and both marginals to
equal the same equilibrium law. It is not the independently sampled product
`pi(i) pi(j)` unless the actual update supplies that factorization.
The lagged product is the expectation of `f(i) g(j)` under this joint law.
If `K g=lambda g`, Lean derives `E[f(X_0) g(X_1)]=lambda E_pi[f g]`.

Metropolis's two finite samplers with proposals `3/8` and `3/4` have the
same canonical weights, detailed balance, normalized stationary joint laws,
and genuine limiting distributions. The centered occupation has variance
`3/16`, but its adjacent-update correlations are `3/32` and `0`.
Thus even the actual equilibrium marginals do not determine the joint law.
The old diagnostic's assigned zero clock and energy residual are removed.

Creutz's finite conditional sweep and a separate full independent Gibbs
replacement share the correlated two-spin target. Both converge from the
two tested polarized preparations. At `epsilon=1/4`, the within-configuration
spin product has mean `1/2` for both samplers, while the last-spin
adjacent-update products are respectively `1/4` and `0`. The comparison
replacement is not asserted to be Creutz's local-link algorithm.

`DeterministicOnRetainedStates` means that a single map of the retained
state gives every transition probability as a point mass. Two distinct
positive-probability destinations exclude that condition. Both finite
paper diagnostics have such branching. This does not exclude a larger
deterministic state space containing unobserved variables, or a physical
stochastic open-system realization. In particular, energy conservation is
not used as a definition of physical dynamics. Equilibrium information
alone supplies neither a calibrated physical clock nor a unique history law.

The independent three-state consumer derives variance `13/4` and adjacent
correlations `13/5` and `13/8`. It also constructs a deterministic identity
update with the same equilibrium marginals. This positive control prevents
equilibrium itself from being mistaken for an obstruction to determinism.

## Actual Connection To The Dynamics Paradigm

The finite kernel now consumes `Paradigm.Dynamics` at two distinct state
types. `retainedStepDynamics` uses positive transition probability as its
one-update relation on configurations. `distributionStepDynamics` acts on
the subtype of normalized probability laws, with actual evolution
`mu_next = K mu`. Stochastic rows supply retained-state successors and
total deterministic distribution evolution. For finite stochastic kernels, the
point-mass condition `DeterministicOnRetainedStates` is proved equivalent
to the paradigm's `ForwardDeterministic` property.

`NonvacuousDistributionEvolutionWithRetainedBranchingAt` retains a genuine
stationary update, positive equilibrium mass at the selected initial state,
total deterministic law evolution, retained-state existence, and actual branching.
Both primary-paper clients derive it from their kernels. The existing
paradigm theorem then excludes retained-state uniqueness; it does not
confuse uniqueness of the probability law with uniqueness of a realization.
`Unit` denotes one algorithmic update, not a calibrated physical clock.

A separate constructed larger-state dynamics swaps two coordinates at each
integer step. Its initial probability law is exactly the sampler's actual
joint law `J(i,j)=pi(i)K(i,j)`. Observing the first coordinate reproduces
the same joint statistics at steps zero and one. Full-state evolution is
deterministic and has an actual successor at every integer step.

After two swaps, the observed joint law is diagonal, whereas the sampler's
Markov law is `pi(i)(K K)(i,j)`. At the selected Metropolis and Creutz
parameters, the latter has off-diagonal masses `9/64` and `63/512`.
Thus matching the actual one-step statistics does not establish a matching
history law. The paper boundaries retain their existing equilibrium and
convergence guarantees as well as the new realization facts.

This is a finite inference diagnostic tied to the two actual paper kernels,
not a microscopic model of either physical system. It neither rules out
other deterministic realizations of a Markov history nor supplies objective
chance, an empirical hidden-state theory, or a general coarse-graining law.
The independent three-state consumer uses the same public paradigm bridge,
constructs a normalized stationary law with a unique successor, and proves
positive two-step transition mass where its two-coordinate realization gives
zero. Nine further public-API dependencies are audited.
