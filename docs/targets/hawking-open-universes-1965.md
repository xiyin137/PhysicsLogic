# Hawking 1965 Open-Universe Formalization Target

## Primary Source

S. W. Hawking, *Occurrence of Singularities in Open Universes*,
*Physical Review Letters* **15** (1965), 689-690.

The original APS article is archived as:

- `references/paradigm/spacetime/hawking-open-universes-1965/hawking-open-universes-1965.pdf`
- DOI `10.1103/PhysRevLett.15.689`
- SHA-256
  `348e95f414176a7bd8ca66bf4c595fcbe9f808669b82ed724cd132bf0e78cb0f`

## Required Formal Content

`PhysicsLogic/Papers/HawkingOpenUniverses1965.lean` must distinguish:

1. observed expansion and the exact-symmetry limitations of earlier
   cosmological singularity results;
2. the expanding Robertson-Walker model with spatial curvature `K = 0` or
   `K = -1`;
3. use of a noncompact covering space when necessary;
4. the literal p. 689 convergence chain
   `P = 2 Rdot/R +/- 2 sqrt(1-K r^2)/(rR)`, together with
   `3(K+Rdot^2)/R^2 = mu` and the density-rewritten branches, while
   distinguishing the printed scalar `P` from the normalized screen and
   half-area convergence `rho = P/2` calculated from the local metric;
5. the `mu > 0`, `K = 0` or `K = -1`, sufficiently-large-`r`
   conditions giving both branches strict positivity by a finite
   convergence margin;
6. the resulting closed past-trapped surface;
7. normal-energy, time-orientation, and noncompact global conditions;
8. the imported Penrose focusing, compact-boundary, and topology route;
9. past null geodesic incompleteness of the homogeneous model;
10. preservation of the convergence margin and trapped surface under a
    sufficiently small perturbation;
11. past incompleteness without exact local symmetry;
12. the proposed weaker matter-flow and global conditions;
13. the paper's physical-singularity interpretation;
14. the explicit open status of closed universes, future incompleteness, and
    curvature-divergence claims.

## Source-Valued Physical Content

The selected model retains the actual equation-(1) Robertson-Walker metric:

`ds^2 = dt^2 - R^2 [dr^2/(1-Kr^2) + r^2(dtheta^2 + sin^2(theta)dphi^2)]`.

Its four metric coefficients, positive scale factor and radius, radial
denominator, and all three printed curvature choices `K = -1, 0, +1` are
Lean propositions, not descriptive labels. The actual singularity argument
then separately restricts its selected scope to `K = 0` or `K = -1`; a
positive-curvature witness realizes the metric while falsifying that proved
scope. For the negatively curved compact-quotient case, the
selected data retain a nontrivial fundamental-group generator, a bounded
quotient coordinate, a positive deck-translation step, its unbounded covering
orbit, and explicit descent of the finite past-affine obstruction. Lean proves
that the deck orbit makes the cover noncompact while the original quotient
remains compact.

The source metric determines the two past normals, their angular area
integral, and actual normal-area derivatives. The spatially outward past
normal takes the minus convergence term. With positive scale derivative,
the Friedmann relation gives the exact trapping threshold `mu*(R*r)^2 > 3`;
for positive density and flat/open curvature this holds at every
`r > sqrt(3/mu)/R`. The expanding branch is not inferred from a square.
On a regular polar chart, explicit local connection components and the
normalized complex screen give `rho = P/2`. Both conventions are retained;
this comparison is not an author-approved erratum or a global connection
construction.

Perturbation stability retains an actual `delta > 0`, `0 <= epsilon < delta`,
both reference convergences bounded below by `delta`, and separate
inward/outward deviation bounds at every target surface point, through an
explicit reference-point map. Every convergence is differentiated from the
selected area curve. Lean derives the reduced bound `delta-epsilon > 0`.
Hawking's weaker conditions independently retain the
unique timelike Ricci-eigenvector matter flow, absence of closed timelike
lines in the cover, complete connected noncompact spatial surface, pointwise
`rho >= rho_min > 0`, and uniform bound on the normal-flow scalar product.

The independent fidelity certificate has **24 inhabited physical boundaries**.
They separate flat from hyperbolic curvature, compact quotients from
noncompact covers, positive from zero deck translation, covering obstruction
from descent, positive density and one-sided convergence from trapping,
strict from saturated perturbation bounds, independent null-family controls,
density from flow-tilt bounds, causality from spatial noncompactness,
noncompactness from Cauchy completeness, past
incompleteness from future incompleteness and curvature divergence, and the
proved flat/open result from the deferred `K = +1` case.
The geometry cases additionally distinguish literal printed from normalized
screen convergence, Friedmann data from the expanding branch, zero-density
open expansion from trapping, point sampling from whole-surface control,
and quantitative bounds with inconsistent normalizations. A point-dependent
positive area deformation proves that strict trapping need not be homogeneous.

## Shared-Framework Test

Hawking's cosmological construction is an independent paper client of
`Framework/TrappedSurfaceIncompleteness.lean`, but not an independent
derivation of Penrose's global theorem. It calculates a past-trapped surface
rather than a future-trapped collapse surface, then explicitly imports and
applies Penrose's focusing, compact-boundary, and topology inference in the
opposite time direction.

The finite-margin perturbation argument also realizes
`Framework/TrappedSurfaceStability.lean`. The homogeneous large sphere is the
reference trapped surface, the nonsymmetric nearby universe is the controlled
target, and the actual pointwise margin calculation establishes target trapping.
The existing framework now contains a proof-free oriented normal-area
component independently used by Penrose's future collapse geometry and
Hawking's past cosmological geometry. It derives area derivatives, a uniform
margin from compactness and continuity, and persistence under a strict
pointwise error budget. A separate framework-only flat-spacetime consumer
computes its own normal curves and Jacobi area density; ingoing focusing
and closed spacelike geometry do not supply both-family trapping.

The Robertson-Walker metric, printed optical convergence formula,
covering-space argument, matter flow, perturbation estimate, and cosmological
interpretation remain paper-local. Local metric and area differentiation and
the density-radius threshold are proved. Ambient realization, Friedmann
evolution, a bound supplied by physical perturbation theory, and the global
incompleteness argument remain separate obligations. Component readouts
do not assert a constructed ambient Lorentzian manifold or Einstein solution.

## Acceptance Criteria

- Every substantive claim and step is anchored to the original Letter.
- Every route has an exhaustive semantic realization theorem.
- `SourceMap.lean` keeps the Robertson-Walker convergence calculation, the
  imported Penrose focusing/boundary/topology laws, the perturbation estimate,
  and the interpretive bridges as independent source contracts. Their outputs
  appear only in result steps that name the exact checked premises.
- The finite convergence margin is inherited from the homogeneous
  past-trapped-surface route; the perturbation route introduces only its local
  smallness, similarity, and broken-symmetry inputs before deriving the full
  robustness setup.
- `Coverage.lean` reconstructs every ordinary result from `ClaimsHold`, keeps
  both temporary-completeness reductios explicit, and builds the exhaustive
  route family from raw paper-local inputs rather than completed route
  certificates.
- Expansion alone does not imply a past-trapped surface.
- The large-sphere optical calculation remains explicit.
- `SelectedRobertsonWalkerMetricFormulaAt` retains every equation-(1)
  coefficient and the exact flat/open curvature domain.
- `SelectedHyperbolicCoveringAlternativeAt` retains the compact `K = -1`
  quotient, nontrivial deck orbit, genuinely noncompact cover, and explicit
  descent of finite past incompleteness.
- `SelectedFiniteConvergenceMarginAt` retains `0 <= epsilon < delta` and
  separately controls both past-directed null families at every surface
  point; their actual target convergence is at least `delta-epsilon`.
- `SelectedMatterFlowGlobalConditionsAt` retains the original unique
  timelike Ricci eigenflow, causal cover, complete connected noncompact surface,
  pointwise positive density lower bound, and uniform flow-tilt bound.
- Twenty-four independently realized fidelity boundaries exclude the physically
  incorrect converses and stronger singularity conclusions.
- `PrintedLargeSphereConvergenceFormulaAt` retains real-valued scale factor,
  derivative, comoving radius, curvature index, density, both null
  convergences, and the finite margin. It states both printed p. 689 rho
  forms and the Friedmann-density relation rather than relabeling them.
- `large_sphere_calculation_retains_printed_convergence_formula` derives
  the literal formula from actual normal-area geometry, and the
  source route exports it alongside the trapped-surface result.
- The raw large-sphere calculation supplies geometric representation,
  differentiability, positive expansion and density, Friedmann data, the
  radius inequality, and the half-printed margin value. It supplies neither
  a completed optical formula nor trapping or positive-margin predicates.
- The older free-scalar diagnostic only tests independently assigned values;
  it is not the geometry-based fidelity witness. The current fidelity
  certificate uses actual normalized screen and normal-area calculations.
- Point-dependent area deformations preserve the selected metric and normals
  while computing their changed derivatives. Saturated bounds, control of
  one family or one point, and comparison to an unnormalized printed margin
  each admit actual local geometric failures of trapping.
- The Hawking inputs first construct the complete shared
  `TrappedSurfaceIncompletenessRouteApplicableAt` proposition before the
  reductio theorem is invoked.
- `hawking_inputs_realize_structural_incompleteness_explanation` consumes that
  complete route directly and realizes the typed past-null-incompleteness
  structural explanation without consuming the paper's established or
  nonvacuous terminal theorem.
- `large_sphere_calculation_realizes_selected_past_trapped_surface_setup`
  derives the shared trapped-surface input from Hawking's own flat/open
  cosmological and optical-convergence calculation.
- `hawking_large_sphere_source_inputs_make_shared_incompleteness_route_applicable`
  combines that derived trapping input with separately named imported Penrose
  focusing, compact-boundary, and topology contracts.
- `hawking_large_sphere_and_imported_penrose_route_realize_source_structural_incompleteness_explanation`
  realizes a typed Hawking source that explicitly records reuse rather than
  reclassifying the imported theorem as Hawking's derivation.
- The adapter records Hawking as an independent paper client of the shared
  route while preserving that the global theorem is imported from Penrose,
  not rederived in the 1965 open-universe Letter.
- The output-led established shared result retains the exact selected global
  and past-trapped-surface setup, focusing law, compactness law, topology
  obstruction, and past-directed incompleteness; a checked theorem
  reconstructs the exact route.
- The established shared result realizes all eight canonical claims through
  `ClaimHoldsAt`: exact selected semantics, global causal setup, trapping,
  focusing under completeness, compact boundary under completeness, topology
  obstruction, directional null incompleteness, and the direct nonvacuous
  setup-and-incompleteness endpoint.
- `hawking_route_exhibits_nonvacuous_shared_directional_null_incompleteness`
  projects the established reductio to actual global setup, actual past
  trapping, the retained conditional laws, and rejected past completeness at
  one selected model without treating the discharged complete branch as
  actual.
- Implication-valued reductio bridges do not count as applicable without the
  global causal and past-trapped-surface setup.
- The finite framework audit makes six realized indices and nine realized
  relation families directly affect incompleteness, while separately proving
  that the boundary index and three discharged-branch relations are retained
  conditional data rather than individually direct facts.
- Robustness requires strict finite convergence margin and a smallness
  condition; nonnegative convergence alone is insufficient.
- The corresponding countermodel keeps both reference convergences
  nonnegative and the perturbation quantitatively controlled, but its
  zero-margin inward branch becomes negative after perturbation.
- The homogeneous reference, controlled perturbation, and margin calculation
  construct the complete shared trapped-surface-stability route.
- Shared stability concludes only that the perturbed surface remains closed
  and trapped; the imported focusing and global obstruction remain separate.
- The shared stability model retains exactly nine selected indices and five
  route-used relation families, with a checked paper-local equality
  certificate consumed by applicability.
- `finite_margin_perturbation_exhibits_nonvacuous_shared_trapped_surface_stability`
  delegates to the shared projection, so validity, reference trapping,
  controlled departure, and target trapping hold directly at one selected
  model.
- `hawking_inputs_realize_structural_trapped_surface_stability_explanation`
  executes the homogeneous-reference, large-sphere, finite-margin
  perturbation route as an ordinary explanation without consuming established
  stability or the later past-incompleteness argument.
- `finite_margin_perturbation_source_inputs_realize_source_structural_trapped_surface_stability_explanation`
  retains Hawking's typed finite-convergence-margin perturbation derivation,
  exposes its source relation, and entails the ordinary stability explanation
  when provenance is forgotten.
- The source relation uses only the expanding-universe setup, large-sphere
  past-convergence calculation, perturbation robustness setup, and robustness
  calculation; completed target trapping or imported Penrose incompleteness
  cannot manufacture Hawking provenance.
- `hawking_stability_model_inputs_establish_theory_model_grounding` uses the
  expanding model, the large-sphere convergence calculation establishing the
  reference trapped surface, and the finite-margin perturbation setup, but
  neither the target trapping conclusion nor the later perturbative stability
  calculation.
- The nine shared stability claims transfer exhaustively, and both the
  exact-model audit and the direct nonvacuous audit detect changes to all
  fourteen retained components.
- `established_hawking_stability_is_admissible_for_incompleteness_trapping`
  explicitly maps the exact realized lower setup and target output to the
  perturbed past-trapped-surface setup.
- `finite_margin_stability_composes_into_shared_incompleteness` constructs
  stable perturbed trapping first and then consumes the imported focusing,
  compact-boundary, and topology calculations separately.
- `finite_margin_stability_exhibits_nonvacuous_stability_supported_incompleteness`
  retains the direct finite-margin stability child, established stability
  result, admissibility bridge, perturbed trapped-surface setup, and direct
  past-incompleteness endpoint together.
- `hawkingPerturbedDirectionalNullIncompletenessDerivationObtains` defines
  a separate source relation on the perturbed spacetime, Cauchy surface,
  large sphere, and past boundary. It retains the finite-margin perturbation
  setup and the independently imported perturbed focusing, compact-boundary,
  and topology contracts; the homogeneous-universe source cannot stand in
  for this different selected model.
- `finite_margin_perturbed_source_inputs_realize_source_structural_incompleteness_explanation`
  constructs the actual perturbed past-trapped sphere and runs its selected
  imported reductio without consuming a completed incompleteness endpoint.
- `hawkingStabilityIncompletenessHandoffDerivationObtains` retains the literal
  homogeneous p. 689 convergence and Friedmann formulas, both distinct
  positive past-null branches, both preserved perturbed branches, the strict
  positive margin, perturbation smallness, absence of exact local symmetry,
  and every imported perturbed global contract.
- `large_sphere_finite_margin_and_perturbed_penrose_reductio_realize_source_sensitive_incompleteness`
  joins the independently sourced stability and perturbed reductio only
  after matching their exact target spacetime, trapped sphere, direction,
  description, and regime. Independent clients recover the literal formula,
  both original and perturbed convergence branches, broken local symmetry,
  and past incompleteness of the perturbed universe.
- `finite_margin_stability_preserves_past_incompleteness_under_irregularities`
  carries that composed route through the paper's local-irregularity
  interpretation.
- `grounded_hawking_stability_transfers_every_shared_claim` transfers the
  complete finite-margin stability result and reconstructed route through
  explicit theory/world grounding.
- Past and future incompleteness remain distinct.
- The directional countermodel realizes that distinction with finite past
  affine length and an extension obstruction while future affine reach is
  unbounded, not with a direction truth table.
- The weaker global conditions are not definitionally identified with the
  original Cauchy assumption.
- Physical-singularity terminology does not silently become a
  curvature-divergence theorem.
- The shared component is consumed through a checked adapter.
- The homogeneous calculation and perturbed robustness extension use
  distinct named nineteen-component incompleteness models, each with a
  checked exact-retention certificate.
- Every established result realizes eight shared claims, including exact
  selected semantics.
- The expanding flat/open model and large-sphere optical calculation
  explicitly ground the shared calculation in a Hawking theory role and the
  selected represented homogeneous universe.
- `hawking_inputs_realize_selected_incompleteness_setup` proves that the
  selected homogeneous model, global causal hypotheses, and past-trapped
  sphere are exactly the setup admitted by shared grounding.
- `incompleteness_model_inputs_establish_theory_model_grounding` uses only
  that cosmological setup, the selected global/past-trapped-sphere
  representation, exact selected setup, and conditional claim transfer. It
  does not consume imported focusing, compact-boundary, topology-obstruction,
  route-applicability, or incompleteness premises.
- The framework countermodels admit complete theory/model/world grounding
  while topology and the complete route are false, and separately reject
  grounding for direct incompleteness outputs on a non-selected direction.
- A past-trapped partial route lacking the topology obstruction does not
  realize structural explanation, and past null incompleteness without the
  trapped-surface reductio does not explain itself.
- The final grounded Hawking result combines the independent grounding
  certificate with the separately established past-directed reductio.
- Theory/world transfer retains every imported reductio step and past null
  incompleteness without adding future-incompleteness or curvature claims.
- The grounded Hawking adapter transfers every canonical shared claim to the
  selected theory and represented homogeneous universe.
- Source, policy, build, formal-logic, and axiom audits pass.
