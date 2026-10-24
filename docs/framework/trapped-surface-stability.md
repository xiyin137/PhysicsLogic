# Trapped-Surface Stability

`PhysicsLogic/Framework/TrappedSurfaceStability.lean` extracts the robustness
step independently used by Penrose 1965 and Hawking 1965 before their global
incompleteness arguments.

## Oriented Normal-Area Geometry

The same module contains `PhysicsLogic.Framework.NullSurfaceGeometry`,
independently earned by Penrose's future Schwarzschild reference and
Hawking's past Robertson-Walker reference. `NullSurfaceReadout` contains
physical data, not trapping proofs: a two-surface with its topology and
charts, local frames, a future timelike vector, spacelike tangent directions,
two normal vectors, a local area function, and their actual normal curves.

`RegularGeometryAt` requires a nonempty compact Hausdorff C1 two-manifold,
null orthogonal normals in the selected time orientation, a positive initial
area and differentiable area function, and curves whose actual initial
derivatives equal those normals. The expansion is the derivative of the
pulled-back area divided by its initial value. Convergence is minus half
that expansion. `NonvacuousOrientedTrappingAt` requires regular geometry
and negative expansion at every surface point in both normal families.

The chain rule derives each actual area derivative. On the compact surface,
continuity of both convergence functions and strict trapping give a uniform
positive lower margin. Pointwise comparison with a reference function bounded
below by `delta`, and an actual error at most `epsilon < delta`, derives
target convergence at least `delta-epsilon > 0`; target trapping is not an
input to this quantitative theorem. Hawking's adapter uses an explicit map
from every target point to its reference point and uses one normalization
for both margin and error.

The independent framework-only consumer computes its own compact Minkowski
normal geometry and Jacobi area density. Its inward convergence is `1` and
outward convergence is `-1`. Closed spacelike geometry and actual ingoing
focusing therefore do not imply future trapping. Actual point-dependent
Hawking area deformations also test a positive quarter-unit error budget,
saturation, one-family control, one-point sampling, and a mismatched printed
margin. These are local geometric models, not global Einstein solutions.

Local frames and area readouts require a separate ambient-geometric
interpretation. The shared component proves neither global chart gluing nor
a spacetime embedding, field equations, a metric-perturbation estimate,
normal evolution, or a caustic interpretation. Source-specific metrics,
printed normalizations and global incompleteness remain separate.

## Shared Route

A reference spacetime contains a selected closed trapped surface in one time
direction. A target spacetime is a controlled departure from that reference.
A paper-local stability calculation establishes that the selected target
surface remains closed and trapped.

`SelectedTrappedSurfaceStabilitySetupAt` is the exact pre-output boundary. It
requires equality with the context-owned model, the realized closed trapped
reference surface, and the realized controlled target, but neither the
stability calculation nor target trapping. `NonvacuousTrappedSurfaceStabilityAt`
is the model-native stopping point. It
requires validity, realized reference and target configurations, the closed
trapped reference surface, controlled departure, and the closed trapped target
surface directly at one model.

The established result is output-led: selected setup plus the actual closed
and trapped target surface. It stores no implication-valued calculation or
route contract. Named theorems reconstruct the paper-local calculation and
complete route from the retained output, while the route-to-result theorem
still checks the source-order derivation.

Penrose uses spherical collapse as the reference and controlled nonspherical
collapse as the target. Hawking uses a homogeneous flat-or-open universe and a
sufficiently large past-trapped sphere as the reference, with a
large-scale-similar perturbed universe and finite convergence margin as the
target.

## Structural Explanation

The explanation interface is proof-free at its boundary.
`TrappedSurfaceStabilityConstraint` retains the nine selected comparison
indices and no setup, calculation, or target-trapping proof.
`TrappedSurfaceStabilityPhenomenon` retains the same situated
reference-target comparison without asserting that it obtains. The ordinary
`DirectStructuralTrappedSurfaceStabilityExplanationAt` is earned only by the
complete raw route: exact selected setup plus the paper-local stability
calculation. Its necessity proof executes that calculation to obtain the
direct `NonvacuousTrappedSurfaceStabilityAt` phenomenon rather than consuming
an already established stability wrapper.

`TrappedSurfaceStabilityDerivationConstraint` adds a typed paper-local
derivation and its proposition-valued realization relation.
`DirectSourceStructuralTrappedSurfaceStabilityExplanationAt` requires both
that realized source derivation and the complete raw route. Forgetting the
source retains the ordinary explanation, while a separate countermodel keeps
completed stability and ordinary explanation true with the source relation
false. Thus the target trapped surface does not determine whether it came
from Penrose's controlled-collapse construction or Hawking's finite-margin
perturbation argument.

These explanation propositions stop at stable target trapping. They do not
consume the later focusing, compact-boundary, topology, or incompleteness
inputs.

When this component feeds `TrappedSurfaceIncompleteness`, its direct
source-sensitive stability explanation remains a separate child of
`SourceSensitiveStabilitySupportedDirectionalNullIncompletenessAt`. The
composition checks the exact target spacetime, trapped surface, direction,
description, and regime against the global-reductio model. Penrose supplies
his controlled nonspherical construction and original optical/topological
handoff. Hawking supplies the literal homogeneous large-sphere formula and
both strict convergence margins before transporting them to a separately
selected perturbed spacetime and its imported past-directed reductio. Neither
the completed stability child nor the completed global child can supply the
independent joining derivation.

## Grounding And Transfer

Both adapters ground only the exact selected realized setup in their theories
and represented spacetimes, then transfer every shared claim through named
theorems. Penrose supplies the spherical reference and controlled-collapse
setup. Hawking must additionally supply the large-sphere convergence
calculation because its closed past-trapped homogeneous sphere is an input to
the later perturbative stability calculation. Neither grounding theorem
consumes the target-trapping output. Both papers independently establish and
expose the direct nonvacuous proposition.

## Countermodels And Activity

An implication-valued stability calculation can hold when both setups are
absent; it cannot satisfy the direct nonvacuous proposition. Directional
countermodels show that the exact selected setup can be grounded while target
trapping and established stability are false, and that declared target
trapping cannot ground a model whose reference setup is absent. A separate
finite witness makes all nine selected physical indices and all five retained
relation families active. Changing any of those fourteen components destroys
`NonvacuousTrappedSurfaceStabilityAt` itself.
The source-sensitive countermodel additionally separates completed stability
and ordinary structural explanation from a realized paper derivation.

Earlier scalar diagnostics remain supplemental to those geometric controls.
Penrose keeps an
exact spherical solution with positive density and radius and zero spherical
field residual, while a genuinely nonspherical perturbation retains nonzero
field and trapping residuals. Hawking keeps two nonnegative reference
convergences and a quantitatively controlled perturbation, but a zero inward
margin permits the perturbed inward convergence to become negative. Neither
exact symmetry nor nonnegative convergence alone establishes stable target
trapping.

## Exclusions

The framework defines no common deformation norm, optical-scalar equation,
energy condition, topology obstruction, geodesic incompleteness, singularity,
black hole, or cosmic-censorship claim. Those later steps remain in the
paper-local arguments and `TrappedSurfaceIncompleteness.lean`.
