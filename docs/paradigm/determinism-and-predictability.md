# Determinism, Predictability, and Dynamical Level

This audit note records the primary-source pressure behind
`Paradigm/Dynamics.lean`.

## Primary-source pressures

- Bohm 1952 says that the wave field together with initial particle data
  determines an entire trajectory. The paper therefore requires existence as
  well as uniqueness; an empty transition relation would not formalize its
  claim.
- Lorenz 1963 considers deterministic equations for which initially
  indistinguishable states can later separate appreciably. Unique physical
  evolution and reliable finite-resolution point prediction are distinct.
- Landau 1946 treats the collisionless linearized plasma equations as an
  arbitrary-initial-data problem. The transformed formulas provide an actual
  continuation and determine the distribution and field, so the paper-local
  adapter requires existence together with uniqueness. Damping of the selected
  collective field remains distinct from damping of the velocity-resolved
  dynamical state. The same one-sided calculation separately realizes a
  retarded initial-data response; unique evolution alone does not supply that
  temporal-support claim.
- Ghirardi, Rimini, and Weber 1986 use random localization events for
  individual systems while the nonselective statistical state obeys a fixed
  forward semigroup. Determinism is level-relative rather than a single label
  for both state types.

## Archived originals

- `references/paradigm/quantum-foundations/bohm-1952/bohm-1952-part-i.pdf`
- `references/paradigm/classical-mechanics/lorenz-1963/lorenz-1963.pdf`
- `references/paradigm/quantum-foundations/grw-1986/grw-1986.pdf`
- `references/paradigm/plasma-physics/landau-1946/landau-1946-original.pdf`

## Formal distinctions now enforced

- `ForwardDeterministic` states at most one continuation and does not imply
  that any continuation exists;
- `HasForwardEvolutionAt` supplies existence, while
  `UniqueForwardEvolutionAt` combines existence with selected-state
  uniqueness;
- `TotalDeterministicEvolution` combines total forward existence with global
  forward uniqueness, not continuous dependence or an effective solver;
- a uniquely evolving state may remain predictively inaccessible;
- GRW's paper-local individual and ensemble transition relations have
  different state types, and its checked theorem keeps individual branching
  separate from total deterministic ensemble evolution;
- deterministic collisionless evolution can coexist with decay of a selected
  collective observable and persistent motion in the resolved state.

## Finite Sampling And Dynamical Level

Metropolis 1953 and Creutz 1980 now exercise the same paradigm interface
through actual finite stochastic kernels. Positive transition support gives
the retained-state relation; the ensemble state type contains only normalized
probability laws. The shared technical framework proves total retained
evolution and total deterministic probability-law evolution. A populated branching
row refutes retained-state determinism through the existing paradigm theorem.
The finite point-mass and relational definitions of determinism are also
proved equivalent under stochastic-row normalization.

An explicit two-coordinate swap dynamics is deterministic on its larger
state space and reproduces each selected sampler's normalized one-step joint
law. Its two-step observed law is nevertheless different from the Markov
prediction. Both paper clients and an independent three-state consumer check
this distinction. The construction tests which statistical information fixes
which claims; it is not an inferred physical hidden-state model or a source
of objective chance. Algorithmic update indices are not physical clocks.

The original equilibrium-versus-configuration distinction is anchored in the
Metropolis report p. 4, equation (2), and the sampling prescription on pp. 5-8.
Creutz's original p. 2309 distinguishes Euclidean lattice data from the
successive heat-bath replacement iteration. The finite constructions are
diagnostics for those scopes, not reconstructed simulations.

## Existence, Uniqueness, and Stability

The old `WellPosedForwardEvolution` name remains a deprecated definitionally
equal alias. The canonical contract has a checked characterization as an
existing unique successor for each time and initial state. No topological
structure occurs in it. Shared finite-kernel and two-coordinate theorems now
use equally explicit names; deprecated theorem aliases preserve old consumers.

The independent forecasting consumer supplies two distinct checks. The
threshold map sends zero to zero and every nonzero input to one. All its
discrete iterates have total unique evolution, but the first iterate is
discontinuous at zero. This is a definition diagnostic, not Lorenz's or
Miller's dynamics. The smooth exponential mode is continuous at each fixed
time, yet no positive initial radius controls unit error for every future
time. Thus sensitivity over long times is not being mislabeled as
discontinuity at a fixed time. Lorenz p. 133 explicitly lists uniqueness,
continuity and boundedness separately from its stability conclusions; Miller
pp. 255-256 separately discuss a calculated phase point being displaced
between actual trajectories. Those original pages were reinspected.

## Exact Observed-History Sufficiency

`Dynamics.ObservedHistory` now supplies a smaller, source-selected connection:
one observation process and one admissibility relation determine the possible
observed transitions from a selected current time. A transition's present and
future values must come from the same history. The admissibility relation can
retain the time domain, ordering, and selected physical sector.

Agreement of all admitted histories at the present implying agreement at the
future is equivalent to forward uniqueness for this relation. An admitted
history is separately needed to obtain an actual unique continuation.
Conversely, two admitted histories with equal present observations and unequal
future observations supply actual observed branching. Restriction preserves
closure; no theorem promotes sector closure to a larger class.

`Framework/StochasticStatePrediction.lean` uses this interface in its existing
`closed_current_states_cannot_have_different_selected_futures` deduction. The
actual Mori oscillator and Bond et al. cosmological-history
clients therefore reach the same paradigm semantics. Measurable state closure
is sufficient for this pointwise uniqueness. The converse is not asserted:
pointwise uniqueness does not itself construct a globally measurable update,
a probability law, or a statistical Markov property.

Bond et al. 1991, pp. 443-445, describes independent newly admitted Gaussian
modes as resolution increases, and equation (3.2) is a conditional transition
law. The existing three-band client retains that Markov property while
rejecting pointwise closure. Its ordered index is resolution, not physical
time. The shared relation does not collapse that distinction.

The independent `ClassicalDynamics.ObservedHistoryReuse` consumer computes
`q(t)=q0+t*v0`, `v(t)=v0` and verifies both derivative equations. At time zero,
the trajectories `(q0,v0)=(0,1)` and `(0,3)` agree in position but reach positions
one and three at time one. Full phase evolution is unique. Fixing `v0=2`
restores position closure, while velocity is closed even when distinct initial
positions are not reconstructible. In that fixed sector velocity two has an
actual continuation; velocity three has none.

Original Hamilton 1834 p. 250 explicitly includes initial coordinates and
rates in the complete initial data. Original Mori 1965 pp. 437-438 qualifies
the collective composition law by a time scale and most-probable-path reading.
Those original pages were reinspected for this refinement. The free-particle
example is an independent logical test, not a derivation of Mori's statistical
or time-scale-separation claims. The original scans are archived at
`references/paradigm/classical-mechanics/hamilton-general-method-1834/hamilton-1834-original-article.pdf`
and `references/paradigm/statistical-mechanics/mori-1965/mori-1965.pdf`.

## Archived Generic Prototypes

An earlier generic quotient construction existentially lifted microscopic
transitions through a micro-to-macro map and used a finite example to obtain
macro-level branching. No primary paper or framework selected that map or
that particular lift, so the prototype now lives under
`deprecated/paradigm-prototypes/`. This audit does not deny that effective
stochasticity can arise from deterministic microdynamics; it withholds a
shared physical micro-to-macro contract until independent papers determine
its exact logic. The observed-history interface above now serves actual
paper-selected processes, without interpreting their samples as a universally
applicable microscopic ontology or manufacturing transition probabilities.

The new finite-kernel diagnostic above does not restore that generic
quotient interface or assert that either source selects its two-coordinate
map as the physical microscopic description.

The former generic backward-determinism law, global-predictability predicate,
and combined individual/ensemble registry are archived for the same reason.
Backward uniqueness and global predictability had no paper clients, while the
combined registry merely repackaged GRW's stronger paper-local theorem.
