# BBCKK 2004 Formalization Target

## Primary source

M. Biskup, C. Borgs, J. T. Chayes, and R. Kotecky,
*Partition function zeros at first-order phase transitions:
Pirogov-Sinai theory*, Journal of Statistical Physics 116 (2004), 97-155,
arXiv:math-ph/0312041v2.

The archived primary materials are:

- `references/paradigm/statistical-mechanics/biskup-borgs-chayes-kotecky-2004/biskup-borgs-chayes-kotecky-2004.pdf`
- `references/paradigm/statistical-mechanics/biskup-borgs-chayes-kotecky-2004/biskup-borgs-chayes-kotecky-2004-source.tar`
- `references/paradigm/statistical-mechanics/biskup-borgs-chayes-kotecky-2004/source/PSnuly-final.tex`

## Required formal content

`PhysicsLogic/Papers/BiskupBorgsChayesKotecky2004.lean` must distinguish:

1. the finite-state, finite-range periodic lattice model from its
   low-temperature regime;
2. the separate clauses of Assumption C: holomorphy, derivative control,
   Peierls suppression, pairwise nondegeneracy, and multiple-phase convexity;
3. exact contour representation from the later cluster-expansion estimates;
4. truncated contour control from construction of metastable free energies;
5. maximal metastable weight from physical stability;
6. stable labels from distinguishable infinite-volume Gibbs phases;
7. physical phase coexistence from a merely degenerate formal phase label;
8. the controlled periodic torus phase sum for `L >= L_0` and
   `z in U_{kappa/L}(Q)` from both unrestricted finite-lattice existence
   and exact zero locations;
9. this paper's Pirogov-Sinai verification from the imported preceding
   general zero-location theorem;
10. near-coexistence localization from two-phase equations, inverse-volume
    spacing, density, and multiple-point multiplicity;
11. the standard Ising circle result from generic perturbed-Ising
    localization;
12. the Blume-Capel three-phase point from a generic two-phase curve;
13. low-temperature and multiple-point precision qualifications from
    all-temperature or exponential-precision claims.

Theorem B must retain the exact phase-subset domain in equations (2.7) and
(2.7a): `kappa = tau / 4`, every phase in `Q` is almost stable at width
`kappa/L`, and every phase outside `Q` is excluded even from the closed
half-width stability region. Assumption C holds on the larger complex region,
which contains an `epsilon` neighborhood of every selected-domain point.
Theorem B separately makes the finite partition analytic there, constructs
analytic nonzero finite metastable weights, bounds their logarithmic and
`z`/`z-bar` derivative corrections by `exp(-tau L/8)`, bounds normalized
derivatives by `(ell!)^2 M_0^ell`, and preserves overlap separation by
`alpha - 2 exp(-tau/2)`. Its remainder derivatives obey the original
`ell! (C_0 L^d)^(ell+1) zeta(z)^(L^d) (sum q_m) exp(-tau L/16)`
bound. Neither arbitrary small tori nor arbitrary complex controls fall
inside this theorem's scope.

Finite partition definition and regularity at an actual physical control
instead come from the independently selected finite-state lattice model.
A complex finite partition can have a valid phase sum even when its
thermodynamic logarithm is not regular.

## Shared infrastructure

Together with Lee and Yang 1952, the paper earns
`Framework/PartitionZeroPhaseBoundary.lean`. Both papers independently require
a regular finite partition family, a calculation from a physical phase
boundary to accumulation of finite-volume zeros, a calculation from
accumulation to a singular limiting description, and a separate physical
bridge from singularity to a phase boundary.

BBCKK's contours, cluster expansion, metastable free energies, stable Gibbs
phases, phase-sum approximation, two-phase zero equations, and model-specific
applications remain paper-local.

The paper's
`physical_coexistence_and_zero_route_exhibit_nonvacuous_shared_partition_zero_phase_boundary`
adapter keeps the two source routes separate: the physical coexistence result
on pp. 109-110 supplies an actual selected phase boundary, while the
zero-location discussion on pp. 112-115 supplies the conditional shared
correspondence. The imported preceding zero theorem and contour control remain
explicit paper-local premises.

The source map also keeps the physical singularity-to-boundary interpretation
as its own proposition-valued bridge. The final shared correspondence consumes
the checked torus result, selected coexistence setup, physical coexistence
result, partition-zero control, and that bridge; none of those witnesses is
extracted from a route certificate.

`controlled_coexistence_source_inputs_realize_structural_partition_zero_accumulation_explanation`
uses the controlled torus phase sum, distinguishable-phase coexistence setup,
physical coexistence result, and imported zero-location control to realize the
ordinary one-way explanation. The typed
`controlledZerosAtPhysicalCoexistence` relation then reconstructs that raw
route and yields the stronger source-sensitive explanation. Neither uses the
separate singularity-to-boundary interpretation, an established shared
endpoint, or the ordinary explanation as source evidence.

The paper constructs a named shared model retaining the selected control,
region, finite and limiting descriptions, and all eight relation families,
then proves exact retention by reduction. Shared theory/model/world grounding
uses the paper-local inhabited finite-partition-family setup plus explicit
theory-use, representation, and conditional transfer bridges. It does not use
the controlled periodic torus phase sum, imported zero theorem, physical
coexistence result, zero accumulation, limiting singularity, or physical
singularity-to-boundary interpretation.

The reduced countermodels retain the source's quantitative distinctions. Two
distinguishable ground states can coexist with a contour weight above its
Peierls bound, and a suppressed contour can still have zero metastable
analyticity radius. Two positive phase magnitudes and a small remainder can
have nonzero cancellation residual; a localized complex control can have
nonzero imaginary part; a finite unit-circle zero can have zero limiting
density; and controlled low-temperature error can coexist with
higher-temperature error outside tolerance. Seven further numerical witnesses
retain a regular physical finite family below `L_0`, an ambient complex
control intersecting an excluded phase closure, an admissible torus with the
wrong `kappa/L` width, an in-scope complex phase sum without thermodynamic
regularity, an analytic finite partition with a vanishing finite phase
weight, the correct remainder exponent with the wrong finite-weight exponent,
and a bounded single-phase derivative without overlapping-phase separation.
All thirteen witnesses have explicit axiom-ledger checks. No enum,
empty-list, or `Unit` truth table replaces these value-level non-implications.

## Acceptance criteria

- The original 2004 paper and author TeX anchor every substantive claim and
  inference.
- The preceding general zero theorem is an explicit imported hypothesis.
- Every source-map route has a compile-checked semantic realization theorem.
- Paper-supplied setup, calculation, imported-theorem, and interpretation
  contracts are premise-free source hypotheses; only result steps consume
  checked predecessor claims.
- Every nontrivial result step reconstructs its exact declared atoms from a
  checked `ClaimsHold` map before applying the matching paper-local theorem;
  route certificates establish dependency availability only.
- The physical coexistence route uses distinct Gibbs phases, not labels alone.
- Theorem B requires `L >= L_0`, `kappa = tau/4`, and
  `z in U_{kappa/L}(Q)` with competing-phase closure exclusion.
- Assumption C and partition analyticity retain the larger complex domain
  and its explicit `epsilon`-neighborhood condition.
- Finite metastable weights remain nonzero and analytic; their corrections,
  normalized derivatives, and overlap separation retain the original
  `exp(-tau L/8)`, `(ell!)^2 M_0^ell`, and
  `alpha - 2 exp(-tau/2)` bounds.
- The derivative remainder retains its factorial, volume, phase-weight,
  ground-state-multiplicity, and `exp(-tau L/16)` factors.
- Regular finite partition data at a physical control are derived from the
  finite lattice setup, never from an unrestricted complex phase-sum claim.
- The torus phase sum does not itself imply any zero-location result.
- The singularity-to-boundary interpretation is an explicit source-mapped
  bridge, and the shared correspondence cannot be certified without it.
- The shared named model retains every selected index and relation used by the
  route, and its retention theorem is required before route applicability.
- The shared framework has a nonvacuous finite model realizing the complete
  correspondence and direct nonvacuous result, and every selected index and
  relation directly changes that completed proposition.
- The paper-local direct adapter requires physical coexistence as an actual
  boundary premise; the controlled torus phase sum alone does not create it.
- The structural explanation uses the one-way boundary-to-accumulation-to-
  singularity route and cannot be reconstructed from completed outputs or the
  converse physical bridge.
- Exact circle location requires the stated symmetry.
- Low-temperature results are not promoted to all temperatures.
- The output-led established result contains the actual boundary,
  zero-accumulation, and limiting-singularity propositions; grounded transfer
  consumes that result without separately supplied endpoints.
- Shared model grounding requires the inhabited selected finite-family setup
  but does not imply the partition-zero technical route or any of its physical
  outputs.
- The active formalization contains no `sorry`, `admit`, or custom axiom.
- All source, policy, build, formal-logic, and axiom audits pass.
