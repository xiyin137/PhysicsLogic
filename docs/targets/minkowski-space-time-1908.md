# Minkowski 1908 Space and Time Target

## Primary Source

Hermann Minkowski, *Raum und Zeit*, lecture delivered 21 September 1908 and
published as a Teubner separate print in 1909.

The archived original is:

- `references/paradigm/spacetime/minkowski-raum-zeit-1908/minkowski-1908-original-compressed.pdf`

It is a size-optimized derivative of the complete public-domain CMU scan. The
source map uses the separate print's numbered pages 1-14.

## Formal Scope

`PhysicsLogic/Papers/Minkowski1908.lean` captures:

1. worldpoints, worldlines, the positive finite-c parameter, the printed
   upper-sheet equation `c^2 t^2 - x^2 - y^2 - z^2 = 1`, the selected
   `(x,y,z,t) -> (x',y,z,t')` preservation relation, the finite-c
   transformation group, and Newtonian group limit;
2. invariance of light propagation and natural laws, underdetermination of a
   reference frame by phenomena, and multiple space-time projections;
3. the rigid-body preferred-direction test and Michelson null result as
   evidence rather than a deduction of the world postulate;
4. the world postulate, timelike material worldlines, local rest frames,
   invariant speed bound, and reciprocal length contraction;
5. past and future light cones, selected light exchange, an explicit bridge
   from light signals to causal reach, exclusion of causal reach outside both
   cones, invariant timelike order, frame-variable spacelike order, proper
   time, normalized four-velocity, orthogonal four-acceleration, and curvature
   hyperbola;
6. motive force, four-momentum, equation of motion, temporal energy equation,
   relativistic energy, frame dependence, and Newtonian limit;
7. retarded point-charge geometry, Lienard-Wiechert potential, frame-relative
   electric-magnetic split, and point-charge four-force;
8. the charge-mass gravity analogy, its special Keplerian approximation, its
   proposal status, and the absence of a universal gravity derivation;
9. the author's expectation of universal validity and future confirmation,
   explicitly separated from established results.

## Logical Cautions

- The Michelson null result motivates but does not entail the world postulate.
- Covariant law form alone does not identify two frame descriptions as the
  same physical situation.
- The world postulate does not manufacture a force law; dynamics and
  electrodynamics require separate calculations.
- Frame dependence of the electric-magnetic split does not mean that the
  electromagnetic field vanishes.
- The gravity analogy depends on the point-charge route and is checked only in
  a special approximation.
- Approximate recovery of Kepler's laws does not establish a universal theory
  of gravitation.
- The closing universal-validity statement remains author expectation, not a
  theorem of the preceding geometry.

## Acceptance Criteria

- Every substantive route terminates in a checked Lean theorem.
- The finite-c route retains a value-level formula package for the printed
  positive parameter, coordinate quadruples, upper hyperboloid, and preserved
  quadratic expression. A checked theorem derives the transformed quadratic
  equation from preservation while retaining the transformed positive-branch
  condition as an explicit source input.
- Every source claim and inference is anchored to the original separate print.
- Every source-map atom has paper-local semantics and every route has a
  semantic realization theorem.
- Implication-shaped finite-c, Michelson, contraction, causal, dynamics,
  point-charge, and gravity calculations remain premise-free source contracts.
  Every nonempty-premise result step reconstructs its physics from the exact
  checked claim map rather than mining a completed route certificate.
- The closing expectation route is premise-free: it records the author's
  expectation and nonderivation status without turning page order or earlier
  world-line kinematics into a logical premise.
- `all_routes_are_semantically_realizable` constructs all nine route
  certificates from twenty raw paper-local inputs in dependency order.
- The evidence, postulate, calculation, approximation, proposal, open scope,
  and expectation statuses remain distinguishable after route assembly.
- The gravity calculation explicitly consumes the preceding point-charge
  electrodynamics result.
- Countermodels reject the important invalid converses.
- A countermodel blocks named finite-c group preservation from supplying the
  printed hyperboloid formula by itself.
- The checked paper-local boundaries retain the original separate-print
  distinctions at value level. A positive finite-c readout preserves the
  quadratic value `4` at `t=t'=2`, hence is not on the printed unit sheet. A
  zero orientation shift with zero detection tolerance coexists with material
  speed `2` at light speed `1`; zero law residuals can describe distinct
  situations; a timelike zero-speed worldline with mass `1`, acceleration `0`,
  and motive force `1` violates the point-mass force equation. The two
  electric/magnetic transverse splits `(0,4)` and `(3,5)` have the same
  nonzero quadratic field invariant. Finally, unit-bounded correction,
  Kepler, and tested-observation residuals coexist with untested residual
  `2`. No finite-c, evidence, framework, geometry, field, or gravity enum
  truth table replaces these physical boundaries.
- Only independently repeated inertial-frame semantics may be extracted into
  the shared framework.
- Source, policy, build, formal-logic, and axiom audits pass.

## Shared Framework

Minkowski 1908 and Einstein 1905 independently earn
`Framework/InertialFrameKinematics`. Minkowski's adapter uses the invariant
quadratic form as the selected light structure and consumes the exact finite-c
setup, group calculation, and world-postulate no-preference premise. Causal
geometry, dynamics, electrodynamics, gravity, and the closing expectation
remain local. Typed shared countermodels separate light preservation, law
covariance, and physical no-preference, while mutation witnesses cover all
seven selected indices and eight retained relation families. The finite-c
setup now records that the selected reference systems are distinct, matching
Minkowski's printed freedom to change reference system and his resulting
multiplicity of spaces; a reflexive one-frame instance is rejected.

The source-sensitive adapter realizes the typed
`finiteCGroupAndWorldPostulate` derivation directly from `FiniteCSetup`, the
finite-c group calculation, and `WorldPostulate`. It constructs the shared
route and structural explanation without assuming established finite-c or
shared inertial kinematics. The shared finite converse proves that the common
output and ordinary explanation do not recover this spacetime-geometric
derivation.

The adapter separately proves that `FiniteCSetup` supplies the shared
inhabited two-frame and finite-light setup. Theory/model/world grounding uses
that setup and explicit interpretation bridges, but not the finite-c group
calculation, natural-law covariance result, world-postulate bridge, applicable
route, or established kinematics. The established shared result is
output-led: it retains the direct selected kinematic facts, from which the
route contract can be reconstructed without preserving its derivation.

The established finite-c invariance route independently realizes
`Philosophy/Covariance.NonvacuousLawCovariant`: natural-law covariance is
paired with the selected admissible finite-c transformation relating the two
reference systems. This does not turn covariance into the world postulate or
infer that the frames represent one physical situation without the separate
representation data.

Before that projection, the paper-local route now retains Minkowski's printed
section-I calculation at value level: one real positive `c`, one selected
point of the hyperboloid with coordinates `(x,y,z,t)`, the upper-sheet equation
`c^2 t^2 - x^2 - y^2 - z^2 = 1`, and the selected transformation to
`(x',y,z,t')` preserving that expression. Lean checks that preservation and
the original upper-sheet equation imply the transformed upper-sheet equation.
This remains paper-local; the shared inertial-frame framework receives only
the independently repeated finite-light-structure semantics, not a generic
Lorentz-coordinate formula.

The section-III route additionally realizes the narrower
`Paradigm.CausalLocality.PropagationContext`: paper-local light signals imply
paper-local causal reach, and outside-both-cones separation excludes that
reach, so exact no-spacelike-light-signalling follows. The strengthened
adapter also consumes the source-mapped causal setup: the past-to-origin light
exchange witnesses an inhabited signal scope, and the selected point between
the cones witnesses an inhabited spacelike scope. Thus the universal laws are
not promoted to substantive causal locality merely because their domains are
empty. The adapter does not fill or claim unrelated observable-compatibility,
Bell-locality, or generic interventionist-causation fields.

The same route projects to the still narrower
`Paradigm.CausalLocality.SignallingContext`. This projection forgets causal
reachability and retains only the source-defined outside-cone separation and
light-signal relation. It is independently realized by Dieks 1982 through a
quantum operational no-readout argument, while Minkowski retains the stronger
finite-propagation and causal-exclusion premises locally.

The section-I setup also independently realizes
`Philosophy.Observer.FrameContext`, alongside Einstein 1905. The same selected
worldpoint has coordinate descriptions in both selected reference systems,
while its identity as a worldpoint is not frame indexed. This bridge captures
the printed p. 4 distinction between a reference system that may be changed
and the one world being represented. It does not classify a frame as a
physical observer, conscious subject, apparatus, or information-bearing
agent.

## Non-Goals

- proving Lorentzian geometry or differential equations internally;
- treating Minkowski's proposed attraction law as general relativity;
- importing later tensor notation or identifying the lecture's light-signal
  relation with every modern causal notion;
- identifying the paper's philosophical language with background independence.

## Source-Valued Physical Witnesses

The section-I witness uses `c=1`, `beta=3/5`, and `gamma=5/4`. The selected
upper-sheet event `(x,t)=(3/4,5/4)` becomes `(0,1)`, while the null ray
`(1,1)` becomes `(1/2,1/2)`. Two rods with rest length `5` both have
reciprocally observed length `4`. These numerical values are reconstructed
instances of the original geometric argument, not values printed in the paper.

The section-III witness has timelike separation `(dt,dx)=(5,3)`, proper
time `4`, four-velocity `(5/4,3/4)`, and orthogonal four-acceleration
`(3/4,5/4)`. A selected spacelike event changes time coordinate from `1`
to `-1/4`, whereas a timelike future event stays future directed.

Sections IV-V retain mass `2`, four-momentum `(5/2,3/2)`, four-force
`(3/2,5/2)`, energy `5/2`, a unique retarded null separation `(5,3,4)`, and
selected scalar potential `2/5`. Charge product `6` and proposed mass
product `10` remain different, and a successful tested gravity approximation
coexists with an untested nonzero residual. The independent certificate has
**twenty-nine physically inhabited Minkowski spacetime boundaries**.
