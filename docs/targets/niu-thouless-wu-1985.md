# Niu-Thouless-Wu 1985 Formalization Target

## Primary Source

Qian Niu, D. J. Thouless, and Yong-Shi Wu,
*Quantized Hall conductance as a topological invariant*,
*Physical Review B* **31** (1985), 3372-3377.

The original publisher-formatted paper and searchable extraction are archived
under:

- `references/paradigm/condensed-matter/niu-thouless-wu-1985/`

## Formal Scope

`PhysicsLogic/Papers/NiuThoulessWu1985.lean` captures:

1. the interacting, possibly disordered many-body system and bulk geometry;
2. gauge-covariant boundary twists and the transformed Hamiltonian;
3. the many-body Kubo formula and its twist-derivative curvature form;
4. the finite-gap and no-long-range-correlation assumptions;
5. boundary-condition insensitivity and equality of fixed-twist response with
   the twist average in the thermodynamic limit;
6. first-Chern-class integrality and integer conductance normalization for a
   nondegenerate ground state;
7. stability under potential variation while the gap stays open;
8. the separate degenerate-ground-space route to a fractional averaged value,
   with its own finite-gap, short-range-correlation, and thermodynamic-limit
   setup rather than an inherited nondegenerate integer result;
9. the discrete-symmetry-breaking and interaction-generated-gap requirements
   stated by the paper;
10. the parent-state counting scenario, including the authors' explicit
    statement that it is not a rigorous proof;
11. the relation to adiabatic charge transport, the additional approximation
    in the Laughlin comparison, mobility-gap scope, and exclusion of edge
    currents from the bulk calculation.

The original paper fixes the relevant anchors on journal p. 3374. Equation
(2.8) is the fixed-boundary-phase curvature formula. After separately assuming
a finite gap for every twist and boundary-condition insensitivity, Eq. (2.9)
equates the physical bulk conductance to its twist average. The next paragraph
identifies that integral with the first Chern class over the twist torus and
derives integer normalization for a nondegenerate ground state. The finite-
volume pointwise response is therefore not the selected shared response.
Section III reuses the boundary-averaging method under a distinct degenerate
ground-space setup; it does not inherit the Section II nondegenerate
conclusion. The Lean route graph keeps that distinction explicit.

## Value-Level Formula Boundary

The paper-local `HallTopologicalFormulaReadout` keeps the printed response
normalizations as selected values rather than replacing them by names:

- Eq. (2.1) retains
  `sigma(theta, phi) = i (e^2 hbar / A) S_2.1(theta, phi)` for the original
  many-body spectral sum.
- Eq. (2.6) retains
  `sigma(theta, phi) = i (e^2 / (A hbar)) S_2.6(theta, phi)` after the
  boundary-phase transformation.
- Eq. (2.8) retains
  `sigma(theta, phi) = i (e^2 / hbar) B(theta, phi)` for the antisymmetric
  twist-derivative bracket.
- Eq. (2.9) retains both twist ranges `0 <= theta, phi <= 2 pi`, the
  thermodynamic equality of fixed-twist and averaged response,
  `C = (1/(2 pi i)) integral [-B(theta, phi)] dtheta dphi`, and
  `sigma_bar = (e^2/h) C`.
- The paragraph after Eq. (2.9) retains `C = c` with `c` an integer
  first-Chern invariant, so the checked consequence gives
  `sigma_bar = (e^2/h) c`.
- Eq. (3.1) separately retains a finite `d`-element ground-state index set,
  each normalized curvature term, their finite sum `C_sum`, and
  `sigma_frac = (e^2/h) C_sum / d`.
- Only after the separate `1/p` parent-state construction identifies
  `d = p`, Eq. (3.12) retains the extended zone
  `0 <= theta <= 2 pi p`, its normalized integral `C_ext = c`,
  and `sigma_frac = (e^2/h) c/p`.

The original and transformed sums are now computed from actual
Hamiltonian-domain operators, complete orthonormal eigenstates, energies,
occupations, and squared energy differences. A strictly positive Fermi-gap
radius separates occupied and empty states; both sectors are inhabited and
the transition sum is convergent. Nondegeneracy selects a single occupied
ground-state index at each twist. The boundary-phase unitary identifies both
state vectors and operator actions. Its matrix elements preserve the spectral
sum, and the hbar rescaling derives the equation-(2.6) normalization.
The alpha/beta derivative family is tied on its common domain to the same
Hamiltonians at neighboring twists, with shifts `theta + L1 * deltaAlpha`
and `phi + L2 * deltaBeta`, positive side lengths, and `A = L1 * L2`.
An unrelated local operator family cannot meet this source condition.

The equation-(2.8) bracket uses actual derivatives of the selected transformed
ground-state section, with differentiability and equality to its spectral
ground vector stated explicitly. The perturbative equality between the
spectral sum and `A * B(theta, phi)` remains an exact mathematical input.
The response formula is derived from that input rather than separately
assumed. The printed second line of Eq. (2.8) labels its final derivative
alpha. The formalization uses the dimensionless theta/phi expression implied
by the first line and the explicit coordinate transformation.

Equation (2.9) reverses the derivative order of Eq. (2.8). The formalization
retains this sign, actual iterated interval integrals, and explicit
integrability. Actual averaging and `hbar = h/(2 pi)` derive the normalized
response. A nonzero constant-curvature probe detects the wrong orientation;
it is not claimed to construct a ground-state line bundle. Boundary
insensitivity, Chern integrality, and deformation-gap persistence remain
separate inputs. The fractional and extended-zone brackets retain their own
printed Chern orientation and their conditional source status; this change
does not construct the degenerate bundle or prove the parent-state scenario.

The five formula packages remain attached to their exact source stages, with
the Kubo and averaging packages now derived from the raw spectral and
integration inputs. The earlier named-output countermodel remains active.

The source map treats every setup, implication-valued calculation, and
nonrigorous-status declaration as an independent proposition-valued source
contract. Only substantive result steps compose physics facts: they recover
the exact Kubo, averaging, integer, deformation, fractional, parent-state,
or bulk-scope premises from `ClaimsHold` before applying the paper-local
theorem. Route certificates establish availability only and are not mined for
output witnesses. Each dependent route theorem consumes the exact transitive
`routedArgument.routeDependencyIds` bundle computed from the declared graph.
The raw `all_routes_are_semantically_realizable` theorem builds both the
nondegenerate and degenerate branches from fourteen source inputs, then
assembles the complete route; `route_semantic_realization_is_exhaustive` is
only its compatibility alias.

## Shared Framework Boundary

Together with TKNN 1982, this paper earns:

- `PhysicsLogic/Framework/TopologicalTransverseResponse.lean`

The shared response is the twist-averaged bulk response, not an arbitrary
pointwise finite-volume response. Twisted boundary conditions, thermodynamic
averaging, many-body ground-state degeneracy, symmetry breaking, fractional
normalization, parent states, and edge exclusions remain paper-local.

The adapter assigns the selected description, bulk system, twist torus,
ground sector, twist-averaged response, curvature integral, integer invariant,
conductance unit, and thermodynamic regime. It defines
`sharedTopologicalResponseModel` as the context-owned exact `selectedModel` and
then proves
`topological_response_model_retains_paper_semantics`. The named
`topological_response_model_inputs_establish_theory_model_grounding` theorem
uses the twisted-boundary family, selected ground sector, finite gap,
fixed-twist response selection, weak-field regime, theory use, representation
of the selected bulk Hall system, and conditional claim transfer. It does not
consume boundary averaging, the response-curvature identity, integrality,
normalization, or integer route. The later
grounded theorem combines those independent branches and transfers all seven
claims, including the thermodynamic twist-averaged response rather than a
pointwise finite-volume response.
`integer_result_exhibits_nonvacuous_shared_topological_transverse_response`
exposes the direct output-led proposition containing
the actual twist torus, gapped ground sector, thermodynamic averaged response,
curvature identity, first-Chern integrality, and integer normalization.

The deformation adapter separately maps the selected continuous potential
variation and actual open-gap condition to
`SharedGapPreservingStabilitySetup`. The paper-local
`DeformationStabilityCalculation` realizes the shared implication from the
established integer response and that setup to response stability.
`open_gap_inputs_establish_shared_gap_preserving_stability` consumes those
pieces, while `deformation_result_establishes_shared_gap_preserving_stability`
projects the completed paper-local result directly. The shared established
endpoint stores the open-gap deformation and stable-response output, not the
implication-valued calculation; a checked theorem reconstructs the route.

`deformation_result_realizes_protected_prediction_transfer` projects the
completed open-gap result to the neutral protected-transfer contract. It
retains the same thermodynamic twist-averaged response, integer witness, and
conductance unit across the selected potential deformation. The degenerate
fractional route, parent-state scenario, and edge-current discussion remain
outside this projection.

The adapter now retains NTW's derivational provenance explicitly.
`NTWTopologicalTransverseResponseDerivationObtains` requires the raw twisted-
boundary setup, many-body Kubo calculation, short-range/thermodynamic
averaging setup, boundary-insensitivity calculation, phase-return setup, and
first-Chern/integer-normalization calculation.
`many_body_twist_average_and_Chern_inputs_make_shared_topological_response_route_applicable`
executes those stages without consuming the shared established or nonvacuous
response. The raw route realizes both the ordinary and source-sensitive
structural explanation, while remaining distinct from TKNN's magnetic-band
phase-winding construction.

`many_body_Chern_and_open_gap_inputs_realize_source_protected_topological_response_transfer`
combines that source route with the explicit open-gap deformation setup and
paper-local stability calculation. It constructs the protected endpoint from
those raw inputs; the fractional-degenerate, parent-state, and edge-current
branches remain outside the theorem.

## Logical Cautions

- A finite gap does not alone establish boundary-twist insensitivity.
- Quantization of a twist average does not imply pointwise finite-volume
  quantization.
- The nondegenerate integer route cannot produce a fractional value.
- Ground-state degeneracy alone does not produce a topological Chern sum.
- Parent-state counting is not a rigorous derivation of the interacting
  ground space.
- A bulk result does not calculate edge currents.
- Allowing interactions and disorder does not prove that a gap exists.
- A conditional stability calculation does not supply the open-gap premise it
  consumes.

The seven checked paper-local countermodels are value-bearing. They retain a
finite twist gap and size/correlation scales with fixed-twist responses
`0,2` but integer average one, degree-one versus degree-three ground sectors,
Chern-sum and parent-state-derivation residuals, bulk response with a nonzero
edge-current residual, and a gapless interacting/disordered comparison. These
directly encode the original pp. 3373-3375 cautions; no proposition-pair
truth table replaces them.

## Printed-Formula Domain Audit

The topological-Hall countermodel retains positive charge, Planck, area, and
degeneracy scales together with `hbar = h/(2 pi)` while withholding the
printed Kubo/curvature formulas. No constant named-output predicate replaces
this distinction.

## Acceptance Criteria

- Every route terminates in a substantive Lean theorem.
- Every source-map atom has paper-local semantics.
- Every route has a checked semantic realization theorem.
- Every dependent route recovers its inherited result from the checked
  `ClaimsHold` premise map rather than extracting physics from a route
  certificate; the fractional route remains independent of the
  nondegenerate integer route.
- The Kubo, averaging, integer, generic fractional, and parent-state result
  steps each recover a source-mapped value-level formula package from their
  exact stage premises before applying the paper-local theorem.
- The printed Eq. (2.1), (2.6), (2.8), (2.9), (3.1), and (3.12)
  normalizations remain proposition-valued Lean data, with checked
  consequences for integer response and the denominator-one parent-state
  reduction.
- The source map proves the immediate graph and exact transitive dependency
  closure. Dependent routes consume only their computed `routeDependencyIds`
  bundles, while exhaustive coverage begins from raw source contracts rather
  than completed route certificates.
- The parent-state route retains expectational and open status.
- The shared adapter selects the thermodynamic twist-averaged bulk response.
- The shared model retains and audits all nine selected indices and all eleven
  route-used relation families.
- Route applicability consumes equality to the context-owned selected model;
  direct mutation theorems reject every index and relation-family change from
  exact semantics.
- The established integer result is output-led and directly contains the
  nonvacuous proposition;
  a finite witness makes all nine selected indices and eleven route relations
  active, and a vacuity countermodel blocks implication-valued calculations
  without the selected gapped family.
- The shared deformation-stability setup, calculation, output-led result, and
  direct nonvacuous endpoint are exposed by named paper-local adapters.
- The raw many-body Kubo, boundary-insensitivity, twist-average, and
  first-Chern stages realize a typed source-sensitive structural explanation
  without an established-result shortcut.
- Source-sensitive protected transfer consumes that raw route plus the
  explicit open-gap deformation setup and stability calculation.
- The complete technical route and theory/model/world grounding remain
  distinct, and the grounded result transfers every shared claim only after
  route-independent grounding is established.
- Source, policy, build, formal-logic, and axiom audits pass.
