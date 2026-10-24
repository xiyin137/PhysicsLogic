# Hannay 1985 Formalization Target

## Primary Source

J. H. Hannay, *Angle Variable Holonomy in Adiabatic Excursion of an
Integrable Hamiltonian*, *Journal of Physics A: Mathematical and General*
**18** (1985), 221-230.

The original journal scan is archived as:

- `references/paradigm/classical-mechanics/hannay-1985/hannay-1985.pdf`
- DOI `10.1088/0305-4470/18/2/011`
- SHA-256
  `a710e726337c7fe280a77b9ee6292b364236454f66fc364efdcca8a21c83a055`

No author TeX is known. Source anchors use original journal pagination.

## Required Formal Content

`PhysicsLogic/Papers/Hannay1985.lean` must distinguish and connect:

1. bound one-freedom Hamiltonian motion and action-angle coordinates;
2. slow parameter change, angle averaging, and exact Liouville area
   conservation;
3. the paper's explicit qualification that the adiabatic principle is a
   physical assertion requiring further assumptions for a rigorous theorem;
4. exclusion of contour-topology change through a saddle point;
5. adiabatic conservation of action;
6. exact action and angle rate equations and their averaged adiabatic forms;
7. separation of the angle change into dynamical and extra geometrical parts;
8. dependence of the extra angle on the conserved action and parameter
   circuit, but not on initial angle or traversal duration;
9. the need for a closed excursion to compare the initial and final angle
   coordinatizations invariantly;
10. angle-origin dependence of the connection-like one-form and independence
    of its curvature two-form;
11. the paper's angle-curvature formula and general nonvanishing holonomy;
12. the generalized quadratic oscillator, its elliptical regime, and radial
    inverse-square curvature;
13. the rotating-hoop calculation, including its slow-rotation approximation,
    exact shape-dependent angle Delta theta = -8 pi^2 A/L^2, and separate
    circular-hoop check Delta theta = -2 pi;
14. the driven spinning-top example, exact axial-spin conservation, and
    solid-angle parallel-transport holonomy;
15. extension to integrable systems with any finite number of freedoms;
16. failure of that extension for generic mixed chaotic-and-torus dynamics;
17. the explicitly deferred semiclassical-limit question, the relation
    suggested in the paper, and its status as externally confirmed rather than
    derived there;
18. the reported WKB reinterpretation through an auxiliary phase plane.

## Shared-Layer Decision

Hannay 1985 and Berry 1984 independently demonstrate the narrow shared
`PhysicsLogic.Framework.AdiabaticHolonomy` pattern:

- a parameter-dependent family and a closed slow cycle;
- convention-dependent local continuation or connection data;
- a cycle invariant independent of traversal duration;
- angle-coordinate representatives related by angle-origin conventions and
  convention-indexed curvature values;
- a paper-specific bridge from the invariant to physical significance.

Quantum eigenstates, classical action-angle coordinates, spectral
denominators, Liouville conservation, integrability, and all example-specific
calculations remain outside the shared abstraction.

The shared proof-free model retains eight selected indices, the three maps of
the representation context, and all eleven relation families used by the
route. The shared context owns those eight selected indices. Hannay names the
exact model and proves by definitional equality that
its twenty-two semantic components are retained before route assembly.
The established shared route must also project to
`NonvacuousAdiabaticHolonomyAt`, so the slow closed excursion, selected
representative, both invariant routes, orbit condition, duration independence,
generally nonzero-angle significance, and physical curvature value hold
directly at one Hannay model rather than only through implication-valued
route contracts.

The ordinary raw-input adapter
`hannay_holonomy_route_realizes_structural_adiabatic_holonomy_explanation`
derives `DirectStructuralAdiabaticHolonomyExplanationAt` from the action
setup/result, closed-excursion setup, angle evolution, and
convention/curvature calculation. The source-sensitive adapter records the
raw pp. 221-225 derivation in
`HannayAdiabaticHolonomyDerivationObtains`: the action-invariance setup,
qualified physical principles, averaging calculation, closed-excursion setup,
angle evolution, and convention/curvature calculation. It stores neither the
derived action result nor `AngleHolonomyResult`. The adapter first derives the
qualified action result, then the shared route, and
`hannay_holonomy_source_derivation_realizes_source_structural_adiabatic_holonomy_explanation`
finally derives `DirectSourceStructuralAdiabaticHolonomyExplanationAt`
without consuming an established endpoint. The explained phenomenon retains
the extra angle, curvature, and generally nonzero-holonomy significance, while
the classical action-angle derivation remains Hannay-local.

The paper adapter separately proves the complete shared route-applicability
proposition from Hannay's action, closed-excursion, evolution, and curvature
inputs. The named
`angle_curvature_calculation_realizes_shared_representation_semantics`
theorem proves both curvature invariance under angle-origin convention and
the single-orbit premise required for physical representative independence;
the selected action-angle coordinate supplies representative existence.
The named
`nonzero_angle_holonomy_realizes_shared_significance_bridge` theorem exposes
the paper-local physical significance before route assembly. The final shared
realization theorem consumes the complete proposition. The output-led
established result retains the realized nonzero-angle significance and
reconstructs the implication-valued bridge from that output rather than
storing the bridge itself.
`hannay_routes_exhibit_nonvacuous_shared_adiabatic_holonomy` must delegate to
the shared projection from the established Hannay route.

The paper-local `toAdiabaticHolonomyInterpretation` further separates the
selected action-angle calculation from the classical adiabatic theory that
uses it and the represented bound classical system. The grounding theorem
`hannay_holonomy_model_inputs_establish_theory_model_grounding` takes the
paper-local action-invariance and closed-excursion setups, theory-use, and
world-representation propositions explicitly and delegates to the shared
setup-bounded grounding constructor. Its body uses no evolution or curvature
calculation, route applicability, established calculation, or generally
nonzero holonomy conclusion. The later combined theorem obtains the
interpretation inputs from the classical-system, bound-motion, and
action-angle premises while independently deriving the technical route.
`established_hannay_holonomy_realizes_every_shared_claim` exhaustively checks
the selected semantics, setup, calculation, significance bridge, route
applicability, physical significance, representative-independent curvature,
direct nonvacuous holonomy, and established-result claims.
`hannay_routes_transfer_every_shared_holonomy_claim` then transfers each of
those nine claims to both theory and world from the complete grounded route.

At the paper-local route level, every nonempty result step reconstructs its
exact selected propositions from its checked `ClaimsHold` map before applying
the matching paper-local theorem. Angle evolution and curvature consume the
action-invariance result from their own declared premise list. The oscillator,
hoop, top, and integrable-many-freedom calculations each consume the
angle-holonomy result from theirs, while their setups keep only their own
physical regimes. The final scope route reconstructs all six substantive
outputs and its local scope assessment from one declared premise map. Route
certificates establish predecessor availability only; they are not replayed
as semantic atoms.

The central equations are now value-level rather than formula-shaped labels.
`HannayAngleFormulaReadout` carries a positive-duration excursion,
normalized contour area and action, distinct exact and adiabatic real-valued
action and angle trajectories, rates tied to `HasDerivAt`, the two equation-(1)
time integrals, the equation-(6) contour average, the two equation-(7)
connection integrals, a selected local two-parameter curl for equation (8),
the separate traversal-frequency and angular-frequency normalizations, and
the equation-(9) double angle integral with its two action derivatives.
`SelectedAngleEvolutionFormulaPackageAt` attaches equations (1)-(7)
to the selected contour, action, angles, and frequency;
`SelectedCurvatureFormulaPackageAt` attaches equations (8)-(9) to the
selected curvature. The coordinate-free differential-form derivation and the
distributional phase-plane representation remain explicit imported mathematics
rather than being falsely proved by scalar notation. A positive-duration,
positive-area countermodel retains normalized action `I = A/(2 pi)` and the
dynamical-plus-geometric angle split while falsifying the local curl equation
(8), so a partial holonomy output does not supply this formula spine.

The rotating-hoop result is value-level rather than a formula-shaped label.
The framework carries selected real-valued area, perimeter, and angle data;
equation (21) is the equality Delta theta = -8 pi^2 A/L^2, while the
circular check uses the explicit geometry L^2 = 4 pi A to derive the
separate equality Delta theta = -2 pi. A positive area/perimeter countermodel
shows that the generic shape formula alone does not establish the circular
specialization.

Every local setup and the final scope assessment is an independent source
hypothesis. The qualified adiabatic-principle contract and every
implication-valued calculation contract are likewise supplied independently.
Only the result steps apply those contracts to the selected physical inputs
and inherited outputs recovered from `ClaimsHold`. The source-map audits pin
the exact predecessor graph, independent setup and contract boundaries, exact
result premise lists, and transitive predecessor consumption.

## Original nonzero action-angle model and independent illustrations

The original equations (1)-(9) now have a jointly inhabited, genuinely
nonzero witness. Its phase-plane area is `2 pi`, action is `1`, excursion
duration is `1`, dynamical angle is `1`, geometric angle is `1`, and total
angle is `2`. The exact and averaged action/angle rates are checked with real
derivatives; the actual double-angle integral is `4 pi^2 I^2`, and its two
action derivatives produce curvature `4 pi^2`.

The oscillator witness retains `H=(Xq^2+2Yqp+Zp^2)/2`, `X=4`, `Y=0`,
`Z=1`, the ellipticity condition `XZ-Y^2=4`, axis ratio `alpha=2`,
connection `-5/4`, signed full-rotation holonomy `-5 pi/2`, and curvature
`-1/32`.

The general and circular hoops are now provably distinct selected systems.
The noncircular witness has `(A,L)=(1,4)`, rotating-frame momentum `3`,
conserved action `5/pi`, extra distance `-pi`, and
`Delta theta=-pi^2/2`. Its circumference does not satisfy `L^2=4 pi A`.
The separate circular witness has `(A,L)=(pi,2 pi)`, conserved action `3`,
`L^2=4 pi A`, and `Delta theta=-2 pi`.

The spinning top has `omega=3`, duration `2`, dynamical angle `6`, enclosed
solid angle `1/2`, total angle `13/2`, unit-sphere curvature `1`, and no
gravity contribution. A second witness has `omega=0` but still retains
geometric angle `1/2`.

Twenty-four inhabited Hannay holonomy boundaries independently distinguish
open and retraced paths, gauge-dependent angles from gauge-invariant
curvature, dynamical from geometric rotation, elliptic from hyperbolic
oscillators, canonical momentum from action, noncircular from circular
hoops, and axial spin from parallel transport.

## Acceptance Criteria

- Every substantive claim and inference has an original-paper anchor.
- All seven routes terminate in checked Lean theorems and have exhaustive
  semantic realization.
- The adiabatic principle's epistemic qualification is explicit.
- Exact Liouville conservation is not conflated with adiabatic angle
  averaging.
- Equations (1)-(9) are retained as selected value-level relations with
  actual derivatives and integrals, not as opaque predicate names.
- Connection convention dependence is not conflated with curvature
  invariance.
- Curvature invariance within a convention orbit is not conflated with
  physical representative independence without orbit completeness.
- The generally nonzero closed-excursion angle is exposed as the paper-local
  realization of the shared significance bridge.
- The complete shared adiabatic-holonomy route is exposed separately from the
  established shared conclusion.
- The established Hannay route exposes the direct nonvacuous shared holonomy
  proposition.
- The selected calculation, containing classical theory, and represented
  bound system are distinct, with exhaustive checked theory/world transfer for
  all nine shared claims.
- Exact selected-model membership and the inhabited slow-cycle setup are
  retained in theory membership and world representation. Model entailment is
  claim-specific, and checked converses show both that exact selection without
  setup cannot ground and that grounding does not supply the technical route.
- The three illustrations remain separate routes with their own assumptions.
- Local setups and the final scope assessment remain independent source
  hypotheses rather than disguised consequences of earlier route outputs.
- The qualified adiabatic-principle contract and implication-valued
  calculation contracts remain independent hypotheses rather than fake
  derived nodes in the source graph.
- Every result step applies exactly its selected physical inputs, certified
  predecessor outputs, and independent contracts.
- Angle holonomy, all four descendants, and the final scope route recover
  inherited results from checked `ClaimsHold` premise maps; route
  certificates certify availability only, rather than restating results as
  setup conjuncts or free theorem parameters.
- Integrable-system scope and mixed-system failure remain explicit.
- The semiclassical relation is not presented as derived by this paper.
- Source, policy, build, formal-logic, and axiom audits pass.
