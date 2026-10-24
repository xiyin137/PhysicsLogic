# Penrose 1965 Singularity Formalization Target

## Primary Source

Roger Penrose, *Gravitational Collapse and Space-Time Singularities*,
*Physical Review Letters* **14** (1965), 57-59.

The original APS article is archived as:

- `references/paradigm/spacetime/penrose-singularity-1965/penrose-singularity-1965.pdf`
- DOI `10.1103/PhysRevLett.14.57`
- SHA-256
  `ce054908ed51850d0b4b6fdfeb03d14e9faaca160a58ec35e135cbf120cd8bc6`

## Required Formal Content

`PhysicsLogic/Papers/Penrose1965.lean` must distinguish and connect:

1. the limitation of exact spherical and highly symmetric collapse models;
2. a nonspherical collapse model governed by field equations, equations of
   state, and nonnegative local energy;
3. the printed Schwarzschild metric and computed reference area/expansions,
   with `r < 2m` restricted to that spherical reference; the general target
   is a represented nonempty compact spacelike two-surface with both future
   null expansions strictly negative at every point, derived from a strict
   relative bound on the actual area expansions;
4. regular time-oriented spacetime structure and a noncompact Cauchy
   hypersurface;
5. the null-energy condition as a separate physical premise;
6. temporary future null completeness;
7. selection of the orthogonal future null geodesic congruences and their
   positive cross-sectional-area profile;
8. the literal p. 59 optical-scalar chain for the square-root area,
   `[(A^(1/2))']' = -(A^(1/2) rho)' =
   -A^(1/2)(|sigma|^2 + Phi) <= 0`, with
   `Phi = -1/2 R_{mu nu} l^mu l^nu >= 0`, regular affine-parameter
   domain, initial `rho > 0`, and the underlying area/convergence
   transport `(A^(1/2))' = -A^(1/2) rho`;
9. finite-affine area collapse under temporary completeness;
10. the separate interpretation of area collapse as a caustic and focusing,
    without identifying the caustic itself with geodesic incompleteness;
11. the all-normal optical derivation, with profiles indexed by surface point
    and both normal families, transverse continuity on the compact surface,
    a derived positive uniform convergence margin, and one common finite
    bound on represented zeros and interpreted caustics;
12. the causal-boundary calculation giving compactness under completeness;
13. the explicit interpolation from boundary `s=1` to Cauchy surface `s=0`,
    signed degree `n_plus-n_minus=1`, degree transport, bounded compact
    projection image, unbounded Cauchy coordinates, and their contradiction;
14. discharge of future null completeness;
15. the separate physical alternatives involving negative energy,
    field-equation failure, incompleteness, or breakdown of spacetime;
16. the explicit absence of a curvature-divergence, black-hole-existence, or
    visible-singularity theorem in this Letter.

## Shared-Framework Test

Penrose 1965 derives the narrow route, while Hawking 1965 independently
requires it as an imported theorem after constructing a cosmological
past-trapped sphere:

- a global causal setup with a noncompact Cauchy hypersurface and null-energy
  condition;
- a closed surface trapped in a selected time direction;
- finite focusing and compact causal boundary under temporary directional
  null completeness;
- a noncompact-Cauchy topology obstruction;
- directional null geodesic incompleteness.

This earns `Framework/TrappedSurfaceIncompleteness.lean`. Lorentzian geometry,
Einstein equations, energy tensors, trapped-surface calculations, affine
parameters, causal boundaries, curvature singularities, black holes, and
cosmic censorship remain paper-local or outside the component.

The two papers also independently require a lower robustness route: a
reference spacetime contains a closed trapped surface, a target collapse or
cosmology is a controlled departure, and a separate stability calculation
establishes a closed trapped surface in the target. This earns
`Framework/TrappedSurfaceStability.lean`. Penrose's qualitative control of
nonspherical departures remains distinct from Hawking's finite convergence
margin.

Raychaudhuri 1955 and Penrose 1965 independently require a still narrower
local focusing route: a selected congruence has a positive transverse profile
that is initially contracting, a paper-local evolution calculation gives
nonpositive second variation, a separate finite-parameter calculation gives
profile collapse, and an explicit interpretation identifies that collapse
with congruence focusing. This earns
`Framework/CongruenceFocusing.lean`.

Initial contraction and nonpositive second variation are now actual
derivative definitions. The optical calculation derives them from its
formula rather than supplying independent label implications. Under explicit
continuous area extension, nonnegative area, and optical regularity wherever
area is positive, the actual scalar theorem finds an area zero within
`1/rho(initial)` affine time. The extension and the interpretation of a real
zero as the selected geometric caustic remain separate obligations.

Penrose instantiates the route with a null congruence, cross-sectional area,
affine parameter, optical-scalar dynamics, and a caustic. Raychaudhuri
instantiates it with a timelike matter congruence, local spatial volume,
proper time, and finite-past volume collapse. Those physical meanings remain
paper-local. Hawking 1965 imports Penrose's global theorem and is not counted
as an independent local realization.

The Penrose context owns the eight paper-local selections and builds its
unique shared focusing `selectedModel`, retaining all ten route-used
relations. A checked `focusing_model_retains_paper_semantics` theorem is
consumed by applicability,
while `penrose_focusing_model_inputs_establish_theory_model_grounding` uses
only the shared null-congruence setup, geodesicity, surface orthogonality, and
paper-local theory/world bridges. The optical-scalar equation, evolution,
finite affine collapse, and caustic interpretation remain in the technical
route. Model use, representation, and entailment retain the exact shared
semantics.

## Acceptance Criteria

- Every substantive claim and inference is anchored to the original Letter.
- Every route has a semantic realization theorem.
- `all_routes_are_semantically_realizable` reconstructs the symmetry,
  trapped-surface, global reductio, physical-alternatives, and scope routes
  from raw paper-local inputs; predecessor certificates provide inherited
  availability only.
- ordinary result steps recover their selected meanings through checked
  `ClaimsHold` premise maps, while the central incompleteness route retains
  its explicit route-local reductio hypothesis and manually certifies the
  discharged negated output.
- The family-level focusing step consumes global setup, trapping, temporary
  completeness, every-normal setup and optical evolution, continuation,
  caustic interpretation, and uniformity inputs. These eight raw premises
  are recovered from `ClaimsHold` and used by the all-normal derivation.
  The separately checked selected focusing result is not sufficient for the
  family-level conclusion and is absent from its transitive dependency ledger.
- The collapse calculation supplies represented regular geometry and
  `|theta_target-theta_ref| <= delta*(-theta_ref)` at every point and in
  both families, with `0 <= delta < 1`. The reference mass, radius, and
  inside condition derive a negative reference expansion; the bound derives
  target trappedness. A metric-norm estimate producing this sufficient
  relative bound remains an explicit source reconstruction, not a proved
  collapse solution or a quantitative formula printed by Penrose.
- The source atom retains actual null, future, and orthogonal normals, a
  spacelike tangent plane, and area curves whose derivatives have those
  normals. The expansions are derivatives divided by positive common initial
  area; convergence is `rho=-theta/2`. No independent expansion or rho
  scalar fields survive, and one converging family is insufficient.
- Every optical profile has the same affine origin and agrees locally with
  its own normal-area curve. Derivative uniqueness identifies optical and
  geometric rho, so initial positivity is derived. Equal initial area alone
  does not identify the curve. Nonpositive second variation follows from the
  optical equalities and shear/Ricci signs, not an additional sign input.
- The topology source atom retains the signed degree calculation and its
  transport. Lean proves the contradiction between its compact projected
  image and a noncompact Cauchy surface, then derives the neutral shared
  topology obstruction from that original mechanism.
- Symmetry assessment, trapped-surface construction, null-congruence
  selection, optical-scalar evolution, finite-affine collapse, caustic and
  family interpretations, compact-boundary bridge, topology obstruction, and
  physical-alternatives assessment remain independent proposition-valued
  hypotheses. Result steps apply them to the selected setup and certified
  predecessor outputs rather than falsely deriving the contracts from those
  outputs.
- The compact-boundary theorem is a separate proposition-valued bridge from
  its boundary result: the source map first supplies the bridge, then applies
  it to global setup, trapping, temporary completeness, and finite focusing.
- The spherical reference, controlled nonspherical target, and construction
  calculation realize the complete shared trapped-surface-stability route.
- The established stability result concludes target trapping only; it does
  not silently include focusing or incompleteness.
- The shared stability model retains exactly nine selected indices and five
  route-used relation families, with a checked paper-local equality
  certificate consumed by applicability.
- `controlled_nonspherical_collapse_exhibits_nonvacuous_shared_trapped_surface_stability`
  delegates to the shared projection, so validity, reference trapping,
  controlled departure, and target trapping hold directly at one selected
  model.
- `penrose_inputs_realize_structural_trapped_surface_stability_explanation`
  executes the spherical-reference, collapse, and trapped-surface-construction
  route as an ordinary explanation without consuming established stability or
  the later incompleteness argument.
- `controlled_nonspherical_collapse_source_inputs_realize_source_structural_trapped_surface_stability_explanation`
  retains Penrose's typed controlled-nonspherical-collapse construction,
  exposes its source relation, and entails the ordinary stability explanation
  when provenance is forgotten.
- The source relation uses only the spherical reference, governed collapse,
  and trapped-surface construction inputs; completed target trapping,
  focusing, and incompleteness cannot manufacture Penrose provenance.
- `penrose_stability_model_inputs_establish_theory_model_grounding` uses the
  spherical-reference and governed nonspherical-target setup but neither the
  target-trapping conclusion nor the paper-local stability calculation.
- The nine shared stability claims transfer exhaustively, and both the
  exact-model audit and the direct nonvacuous audit detect changes to all
  fourteen retained components.
- `established_penrose_stability_is_admissible_for_incompleteness_trapping`
  explicitly maps the exact realized lower setup and target output
  to the upper trapped-surface setup.
- `controlled_nonspherical_stability_composes_into_shared_incompleteness`
  constructs stability first and then retains the global, focusing,
  compact-boundary, and topology inputs as separate hypotheses.
- `controlled_nonspherical_stability_exhibits_nonvacuous_stability_supported_incompleteness`
  retains the direct nonvacuous stability child, established output-led result,
  admissibility bridge, actual trapped-surface setup, and direct future
  incompleteness endpoint together rather than leaving stable trapping only
  in theorem ancestry.
- `penroseStabilityIncompletenessHandoffDerivationObtains` separately retains
  the controlled-collapse stability derivation, original future-directed
  global derivation, literal p. 59 optical-scalar formula, actual
  nonspherical trapped-surface construction, and conditional focusing,
  compact-boundary, and noncompact-Cauchy degree contracts.
- `controlled_future_collapse_and_optical_degree_reductio_realize_source_sensitive_incompleteness`
  combines those distinct child explanations only after checking exact
  target spacetime, trapped surface, future direction, description, and
  regime. Downstream clients recover the printed optical formula and future
  incompleteness without claiming actual completeness-branch compactness,
  curvature blow-up, or black-hole existence.
- `grounded_penrose_stability_transfers_every_shared_claim` transfers every
  reference, controlled-target, calculation, and target-trapping claim.
- Focusing, compact-boundary, and topology steps remain separate.
- Null-congruence selection, optical-scalar evolution, finite-affine area
  collapse, caustic interpretation, shared congruence focusing, and
  transverse continuity with typed affine representation remain separate
  formal claims. No premise supplies a finished all-generators conclusion.
- The optical-scalar route retains real-valued affine data for the null
  cross-sectional area, its square root, convergence, shear modulus squared,
  and Ricci contraction. `PrintedOpticalScalarFocusingFormulaAt` states the
  original p. 59 equality chain and source signs on an explicit regular
  generator domain; it is not a renamed opaque optical-equation predicate.
- `optical_scalar_evolution_retains_every_normal_focusing_formula` derives
  that literal formula for every point and normal family after trapping and
  null-energy setup are supplied. The global route exposes the quantified
  formula as a source-mapped output. Initial contraction and nonpositive
  second variation are deduced from the matched geometry and source optical
  equalities, not supplied as extra sign bridges.
- `optical_scalar_setup_with_one_equality_does_not_supply_full_focusing_formula`
  retains positive area, the focusing signs, initial convergence, and the
  first displayed equality while showing that the remaining equality is an
  independent imported input.
- The grounded focusing adapter transfers every retained local focusing claim
  to null optical-scalar theory and the represented trapped-surface
  congruence.
- The optical-scalar inputs construct the output-led established result and
  `NonvacuousFiniteParameterCongruenceFocusingAt`, so null-congruence setup,
  contraction, nonpositive area evolution, finite affine separation, area
  collapse, and focusing hold directly at the selected model rather than only
  through implication-valued calculations; the complete route is
  reconstructed from those witnesses.
- `trapped_surface_source_inputs_realize_structural_congruence_focusing`
  executes that route as an ordinary explanation without requiring
  provenance. The stronger
  `trapped_surface_source_inputs_realize_source_structural_congruence_focusing`
  retains Penrose's typed trapped-surface optical-scalar derivation, exposes
  it, and entails the ordinary explanation when provenance is forgotten.
- The shared focusing model's eight indices and ten relations are retained
  exactly; changing any one fails the original context's selected semantics
  and is covered by the framework mutation audit, including model entailment;
  the separate direct mutation audit also shows that each change destroys
  nonvacuous focusing itself.
- The aggregate focusing-under-completeness result derives one positive
  uniform margin from compactness and transverse continuity. Each normal's
  area zero follows from its optical equations and analytic continuation;
  typed affine representation and caustic interpretation allow that normal's
  shared focusing result to be applied. The common bound uses
  `1/rho_(p,b) <= 1/delta`. Ambient embedding and the construction of the
  compact causal boundary remain distinct obligations.
- Pointwise differentiability along the normal curves does not supply
  transverse continuity across the surface. The discontinuous compact-sphere
  control has no positive uniform convergence margin. Its unbounded inverse
  estimates do not claim unbounded actual caustic times. A separate pair of
  continuous profiles matches both actual initial curves but only one
  vanishes, showing why every-normal optical dynamics is required.
- The Penrose inputs first construct the complete shared
  `TrappedSurfaceIncompletenessRouteApplicableAt` proposition before the
  reductio theorem is invoked.
- `penrose_inputs_realize_structural_incompleteness_explanation` consumes that
  complete route directly and realizes the typed future-null-incompleteness
  structural explanation without consuming the paper's established or
  nonvacuous terminal theorem.
- `penrose_original_source_inputs_make_shared_incompleteness_route_applicable`
  rebuilds finite focusing from the granular orthogonal-congruence,
  optical-scalar, finite-affine-collapse, caustic, compact-boundary, and
  topology inputs before any terminal incompleteness result exists.
- `penrose_original_reductio_realizes_source_structural_incompleteness_explanation`
  realizes the typed original-Penrose derivation and cannot consume the
  established, nonvacuous, or ordinary explanation endpoint.
- The source-sensitive countermodel proves that a complete reductio and
  directional incompleteness do not reconstruct Penrose's derivation token.
- The structural constraint retains the selected Cauchy surface, trapped
  surface, causal boundary, direction, and regime, while the distinct
  phenomenon retains only spacetime, future direction, and regime.
- The output-led established shared result retains the exact selected global
  and trapped-surface setup, all three conditional reductio outputs, and the
  incompleteness conclusion; a checked theorem reconstructs the exact route.
- The established shared result realizes all eight canonical claims through
  `ClaimHoldsAt`: exact selected semantics, global causal setup, trapping,
  focusing under completeness, compact boundary under completeness, topology
  obstruction, directional null incompleteness, and the direct nonvacuous
  setup-and-incompleteness endpoint.
- `penrose_route_exhibits_nonvacuous_shared_directional_null_incompleteness`
  projects the established reductio to actual global setup, actual trapping,
  the retained conditional laws, and rejected future completeness at one
  selected model without asserting the discharged complete branch.
- The named Penrose incompleteness model retains all seven selected physical
  objects and twelve route-used relations, with a checked retention
  certificate.
- Implication-valued reductio bridges do not count as applicable without the
  global causal and trapped-surface setup.
- The finite framework audit makes six realized indices and nine realized
  relation families directly affect incompleteness, while separately proving
  that the boundary index and three discharged-branch relations are retained
  conditional data rather than individually direct facts.
- Established stability in an incompatible context does not supply upper
  trapping or global incompleteness.
- The smooth projection construction and degree-invariance theorem remain
  explicit imported geometric inputs; their degree-one compactness
  contradiction is proved in Lean.
- Null completeness is rejected only after all retained assumptions and
  calculation bridges are supplied.
- Future null incompleteness is not identified with curvature divergence,
  black-hole existence, or visible singularities.
- The paper-local countermodels use a genuine nonspherical perturbation with
  unresolved field/trapping residuals and a finite-affine incomplete model
  with bounded sampled curvature and no positive-area horizon solution;
  neither distinction is represented by an enum label.
- All 23 paper-specific fidelity boundaries have independently
  inhabited physical countermodels, including the difference between a
  finite caustic and an inextendible null geodesic.
- The physical-alternatives discussion remains separate from the geometric
  theorem route.
- The shared framework is substantively consumed by both 1965 papers.
- The governed nonspherical-collapse setup and trapped-surface calculation
  explicitly ground the shared calculation in a Penrose theory role and the
  selected represented collapse spacetime.
- `penrose_inputs_realize_selected_incompleteness_setup` proves that the
  selected model, global causal hypotheses, and future-trapped surface are
  exactly the setup admitted by shared grounding.
- `incompleteness_model_inputs_establish_theory_model_grounding` uses only
  that governed setup, the selected global/trapped-surface representation,
  exact selected setup, and conditional claim transfer. It does not consume
  focusing, compact-boundary, topology-obstruction, route-applicability, or
  incompleteness premises.
- The framework countermodels admit complete theory/model/world grounding
  while topology and the complete route are false, and separately reject
  grounding for direct incompleteness outputs on a non-selected direction.
- A partial trapped-surface route lacking the topology obstruction does not
  realize structural explanation, and future null incompleteness without the
  trapped-surface reductio does not explain itself.
- The final grounded Penrose result combines the independent grounding
  certificate with the separately established future-directed reductio.
- Theory/world transfer retains every reductio step and future null
  incompleteness without adding curvature-divergence or black-hole claims.
- The grounded Penrose adapter transfers every canonical shared claim to the
  selected theory and represented collapse spacetime.
- Source, policy, build, formal-logic, and axiom audits pass.
