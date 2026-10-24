# Nonequilibrium Work Identity

`PhysicsLogic/Framework/NonequilibriumWorkIdentity.lean` is earned
independently by Jarzynski 1997 and Crooks 1999.

The shared route selects a finite classical process with positive inverse
temperature, canonical initial preparation, equilibrium reference free
energies, and a defined work observable. A paper-local calculation establishes
the exponential work identity; a separate mean-work definition and convexity
bridge establish the average-work bound.

`ClassicalWorkEnsemble.ofPMF` also accepts Mathlib's actual discrete
probability laws. Finite-state clients obtain normalization, integrability,
and a proved weighted-sum formula for expectation without inventing an
averaging operation. The separate `tests/consumer` Lake package exercises
this API on arbitrary finite Gibbs quenches and a three-state example with
a positive-probability run below the free-energy difference.

Jarzynski supplies a Hamiltonian phase-space derivation. Crooks supplies a
forward/reverse stochastic-path derivation. Their continuous dynamics,
steady-state results, sampling assessments, and approximation routes remain
paper-local; the finite discrete-work realization below is shared.

Jarzynski's paper-local canonical route requires strictly positive
`Z_0,Z_1,Y_0,Y_1`. Its checked theorems derive positive initial system and
system-reservoir densities, unit normalization from their Boltzmann
integrals and derived congruence/scaling of actual measure integrals, positive
`Z_1/Z_0` and `Y_1/Y_0`, and positive exponential work averages. Proof-free
countermodels show why source-shaped canonical equations at zero partition,
or a positive partition without the required integral law, do not express a
physical normalized ensemble. Those Hamiltonian phase-integral requirements
remain paper-local: the shared framework retains only the independently
earned canonical-preparation setup, exact work identity, selected mean-work
definition, and convexity bound, without imposing Jarzynski's integration
machinery on Crooks's stochastic derivation.

Its finite-time transport helper now constructs the initial density-weighted
measure and its actual final pushforward. Volume preservation and the same
inverse trajectory derive the final-density integral; normalization of the
probability law alone does not imply volume preservation. Isolated and
combined-reservoir realizations remain distinct paper-local data. The
continuous Gaussian shear client tests this mechanism without asserting a
complete time-dependent switching protocol.

A further paper-local Hamiltonian-history constructor now derives work-energy
balance from the same actual differential, Hamilton equations, switching
clock, and integrable time-power function. It calibrates the paper's endpoint
Hamiltonians, inverse trajectory, and work to that history. The independent
driven-oscillator experiment verifies a complete finite-time protocol,
canonical initial law, endpoint partitions `2*pi` and `pi`, and exponential
work average `1/2`. Its final law is distinguished from final equilibrium by
an observable average. This additional Hamiltonian machinery is not imposed
on Crooks's stochastic derivation and is not yet extracted into a shared
framework.

The combined-system constructor now also derives system-controlled work from
the explicit decomposition `G_lambda=H_lambda+H_bath+H_int`. Control-independent
bath and interaction energies leave the same actual control derivative, and
the time integral gives total rather than reduced-system energy change.
The full partition-ratio API consumes that derived work balance before any
weak-coupling reduction. An independent coupled oscillator with a checked
canonical subsystem split gives work `1`, system change `2`, bath change `1`,
and interaction change `-2`. Its concrete full canonical measure, actual
volume-preserving quarter-turn, endpoint partitions, and finite work average
`exp(-1)` are now proved through the public Hamiltonian and transport APIs.
An actual subsystem marginal differs from a separately normalized bare-system
canonical reference by a bounded observable, even though their full and bare
partition ratios coincide in this additive-control example. This isolates
the reduced sampling assumption from the exact full work identity. No
large-reservoir or weak-coupling conclusion is claimed. The construction
remains paper-local and does not alter the shared stochastic work interface.

Crooks's original author-TeX lines 233-248 distinguish microscopic reversal
of an individual path under the reversed protocol from state-transition
detailed balance under the same protocol. The source-sensitive audit now
encodes that distinction through actual real-valued three-state Markov
physics rather than an isolated Boolean flag. Both forward and reverse
kernels have strictly positive entries and normalized rows; their stationary
state populations are positive and normalized. The selected clockwise
forward probability is 1/2, its reversed-protocol counterpart is also 1/2,
and the opposite same-protocol probability is 1/6. The resulting stationary
population current is 1/9, directly disproving detailed balance while
preserving microscopic path reversibility.

A separate equally valid symmetric process has zero current and satisfies
detailed balance. Therefore the finite-time Crooks fluctuation contract
neither assumes detailed balance nor requires its failure. The optional
Boolean balance report must agree with the actual population-weighted
transition equation; changing the report alone cannot override physical
transition probabilities. Independent controls remove kernel normalization,
reverse-path support, or reversed-protocol selection. These source-specific
checks remain outside the neutral shared exponential-work identity and do
not become assumptions of Jarzynski's independent Hamiltonian derivation.

The Crooks client now also constructs its joint path measures from initial
densities and conditional path weights. Measurable, supported reversal and
the actual reversed preparation derive the weighted path-measure relation;
entropy pushforward and reverse normalization derive the exponential identity.
Canonical endpoint densities and the first law yield the work substitution,
and the same measures yield the forward/reverse scaled-work law. A direct
public theorem reaches the shared identity and mean bound from those raw
equations without an assumed density formula, integration result, or Jensen
conclusion. A normalized two-path control retains probability `1/3` for a
negative-production trajectory. Pointwise density versions and the original
v1 equation-(9) coefficient discrepancy remain paper-local qualifications.

The completed route also realizes a scoped derivational reduction. A typed
`NonequilibriumEnsembleWorkDescription` retains the selected process,
positive inverse temperature, trajectory-work assignment, actual ensemble
measure, and endpoint free-energy difference. A distinct
`AverageWorkDescription` retains the selected process, thermal parameter,
free-energy difference, and mean work. Ordinary source support requires the
actual identity calculation and exact identity together with the mean-work
definition and convexity bridge; target exhibition is only the selected
`freeEnergyDifference <= meanWork` behavior.

The source-sensitive refinement replaces the ordinary source description with
`NonequilibriumWorkDerivationSourceDescription`. It pairs the exact selected
model with a typed paper-local derivation token and additionally requires the
paper's derivation relation to obtain. Jarzynski's token records the canonical
Hamiltonian density, Liouville transport, work-energy, partition-ratio, and
Jensen route. Crooks's distinct token records the forward/reverse path-weight,
entropy-production, entropy-work, distribution-transfer, and Jensen route.
The shared target and inequality are unchanged, so equal outputs do not imply
equal derivations. The source reduction exposes its derivation relation and
conservatively entails the ordinary average-work reduction by translating the
same realization, support, exhibition, and bridge obligations. This is a
reduction of one process-level consequence, not a reduction of complete
theories or an irreversibility claim.

Jarzynski and Crooks realize this reduction directly from their granular
paper-local routes, without consuming the output-led established result.
Countermodels show that an exact identity plus an independently true bound
does not suffice when the mean is not the work ensemble average, and that a
true bound without an exact identity does not reconstruct the reduction. A
third finite countermodel has the complete applicable route, established
result, and ordinary reduction but an everywhere-false derivation relation;
it cannot realize the source-sensitive reduction. Physical completion
therefore does not reconstruct paper provenance.

## Structural Explanation Boundary

The same raw route also projects to a typed structural explanation, separately
from both derivational reduction and the output-led established proposition.
The ordinary constraint is the selected
`NonequilibriumEnsembleWorkDescription`; the phenomenon is the selected
`ScopedFreeEnergyMeanWorkBound`. Its satisfaction clause requires exact
model selection and the raw `MeanWorkBoundRouteApplicableAt`, while its
phenomenon clause is the direct
`NonvacuousNonequilibriumWorkIdentityAndBoundAt`. The generic theorem
executes the identity calculation, mean-work definition, and convexity bridge
from that raw route to exhibit the phenomenon; it does not consume an
established endpoint or an ordinary derivational reduction.

The source-sensitive explanation replaces the ordinary constraint with
`NonequilibriumWorkExplanationSourceConstraint`, which pairs the same
ensemble-work description with a typed paper-local derivation token and its
obtaining relation. Jarzynski's source explanation retains the canonical
Hamiltonian, Liouville, partition-ratio, and Jensen chain. Crooks's retains
the forward/reverse path-weight, entropy-work, distribution-transfer, and
Jensen chain. A source explanation exposes that relation and entails the
ordinary explanation, but the converse fails: a finite countermodel has the
complete route, established result, and ordinary structural explanation while
its derivation relation is false. Thus the explanation is route-bounded and
source-sensitive without claiming a complete explanation of irreversibility
or of either paper's full theory.

The identity-only established proposition is output-led: exact selected setup
plus the exponential identity. The final established proposition is exact
selected semantics plus
`NonvacuousNonequilibriumWorkIdentityAndBoundAt`. It requires the
positive-temperature finite-classical setup, exact exponential identity,
selected mean-work definition, and mean-work bound to hold together at one
process. Neither established proposition stores an implication-valued
calculation or route. Checked recovery theorems reconstruct the identity and
convexity contracts from direct outputs when a downstream shared claim needs
that view.

Both grounding constructors require the exact selected setup, including
positive inverse temperature, canonical preparation, equilibrium reference
free energies, and a defined work observable. They require no identity,
mean-work definition, convexity calculation, or bound. A countermodel proves
that declaring every theory and world claim true cannot ground a false setup.
The grounded adapters transfer every retained setup, identity, convexity,
mean-work, and established-result claim to their selected theory and
represented process.

A finite model realizes that direct proposition with nonzero selected work,
free-energy difference, and mean work. Exhaustive mutation theorems show that
changing any of the six selected data components or any of the five physical
relation families destroys the direct identity-and-bound route itself. Thus
the audit checks semantic use rather than only inequality of records or
failure of an adjacent setup clause.

The paper-local countermodels retain the source-specific work and path
domains. Jarzynski's named work witness has positive switching duration and
the stated constant-rate/parameter convention, but its nonzero work value
disagrees with the zero Hamiltonian-derivative integral. Crooks's reversal
witness assigns positive, protocol-indexed weights to every finite test path
and satisfies the zero-bath-entropy microscopic path relation, while its
collapsed reverse map still fails involutivity. A work label does not supply
the bounded integral, and microscopic reversibility does not supply the
admissible change of variables needed to push forward path distributions.

## Composed Finite Protocols

`FiniteDrivenWork.Data` contains only a thermal parameter, a finite sequence
of energy functions, and actual transition matrices. It composes
`FiniteCanonicalData` with `FiniteTransitionKernel`; neither work identities
nor normalization proofs are stored as physical data.

For a history `h = (x_0,...,x_N)`, the library computes:

```text
P_F(h) = pi_0(x_0) product_i K_i(x_i,x_{i+1})
W(h) = sum_i [E_{i+1}(x_i) - E_i(x_i)]
Q(h) = sum_i [E_{i+1}(x_{i+1}) - E_{i+1}(x_i)]
W(h) + Q(h) = E_N(x_N) - E_0(x_0)
```

Stochastic rows derive normalization of the actual path law. Each update
preserves the canonical law at its post-control energy. The elementary
canonical reweighting identity then iterates over any finite number of
steps to give `<exp(-beta W)> = Z_N/Z_0`. Nonzero inverse temperature gives
the free-energy form, and positive inverse temperature with the actual
finite PMF gives the mean-work bound through the existing Jensen API.
No final-equilibration or detailed-balance premise is needed for this
forward identity.

A stronger finite specialization constructs a physical reverse schedule
for time-even states. Local canonical detailed balance gives the heat
factor and the forward/reverse path-weight equation. To reverse the actual
work and heat as well, each event must be a pure control change with an
identity kernel or a fixed-energy stochastic update. Merely reversing the
order of combined control-then-update steps is insufficient. Detailed
balance is a sufficient construction here, not a new premise of Crooks's
general path-reversibility theorem.

The actual final marginal is summed from the computed forward path law.
It is not identified with the canonical reference law at the final energy.
On positive-probability paths, the computed entropy difference is:

```text
omega_actual = beta (W - DeltaF) + log(pi_N(x_N) / rho_N(x_N))
```

Actual final equilibration removes this correction. Crooks's original
relaxation to equilibrium outside the finite driving window, reversal of
odd variables, and the v1 equation-(9) coefficient discrepancy remain
separate source qualifications. The finite adapter does not assert
relaxation, substitute a canonical final density into the actual endpoint
entropy, or turn arbitrary Gibbs-preserving dynamics into Metropolis
dynamics.

The independent consumer uses two states, beta = 2, and three events:
a quench, a nontrivial stochastic heat update, and a second quench. Its
exponential work average is 9/8, while its final law (11/16, 5/16) differs
from the final canonical law (1/3, 2/3). A run below the free-energy
difference has probability 1/8. A reverse experiment prepared from the
actual forward final law is normalized but fails the canonical work ratio.
This is a finite logical realization, not a reservoir weak-coupling
derivation or a proof of reliable finite-sample free-energy estimation.
