# Raychaudhuri 1955 Relativistic Cosmology Formalization Target

## Primary Source

Amal Kumar Raychaudhuri, *Relativistic Cosmology. I*, *Physical Review*
**98** (1955), 1123-1126.

The original APS article and checked OCR reading aid are archived under:

- `references/paradigm/spacetime/raychaudhuri-relativistic-cosmology-1955/`
- DOI `10.1103/PhysRev.98.1123`
- original PDF SHA-256
  `7f168da93e253f5a472d784b2aef7b7751b45e5dd82aaef752505df823a2d779`

No author TeX source is available.

## Required Formal Content

`PhysicsLogic/Papers/Raychaudhuri1955.lean` must distinguish and connect:

1. Einstein-gravity matter worldlines forming a timelike geodesic
   congruence with dust stress-energy, without homogeneity or
   spatial-symmetry assumptions;
2. the local spatial-volume profile, general expansion equation, density
   conservation law, and the fact that the general equation is not
   integrable without further assumptions; equation (11) must expose the
   normalized volume second derivative and the signed combination
   `(Lambda - 4 pi rho - phi^2 + 2 omega^2) / 3`, rather than remain a
   label-only calculation predicate;
3. nonnegative anisotropy, its vanishing exactly for locally isotropic
   expansion, vanishing rotation exactly for a normal congruence, the
   identification of rotation with spin, and the attractive/repulsive
   source-term interpretation;
4. the nonspinning comparison showing that anisotropy cannot lengthen the
   time scale at fixed comparison data, including the equality condition;
5. the separate observational argument that anisotropic models loosen the
   bound on the cosmological constant, so longer time scales can come from
   additional Lambda freedom rather than anisotropy itself;
6. the zero-cosmological-constant, nonspinning route from past contraction
   and nonpositive volume evolution to finite-past volume collapse; the
   zero-Lambda, nonnegative-density, nonnegative-anisotropy, and zero-rotation
   predicates must be definitions over the same real-valued equation-(11)
   terms rather than disconnected paper labels;
7. the separate interpretations of volume collapse as congruence focusing
   and as the paper's initial singularity;
8. the local density-cosmological-constant balance required for static
   behavior, the global Einstein-static classification, and why the empty
   de Sitter qualification lies outside the geodesic matter setup;
9. the spatial-curvature calculation yielding local spatial isotropy from
   vanishing rotation and locally isotropic expansion;
10. the scoped conclusion that anisotropy alone does not resolve the cited
   cosmological difficulties, without claiming a rotating solution or
   curvature-divergence theorem.

## Shared Framework Boundary

Together with Penrose 1965, Raychaudhuri independently earns:

- `PhysicsLogic/Framework/CongruenceFocusing.lean`

The shared route retains only selected congruence and transverse-profile
setup, initial contraction, nonpositive second variation, a finite-parameter
collapse calculation, and an explicit collapse-to-focusing interpretation.
Timelike matter, local volume, density, anisotropy, rotation, cosmological
constant, proper time, and initial-singularity language remain paper-local.

The actual scalar refinement uses `G(assignedTime - elapsed)`, so positive
present expansion becomes negative past-directed slope by the chain rule.
The readout's second derivative is tied to the actual derivative on the
positive-G region. Equation (14), zero Lambda, nonnegative density and
anisotropy, and continuous extension to the contraction bound yield an actual
finite-past `G = 0`, hence `G^3 = 0`. This does not itself establish
curvature divergence or replace the source's singularity interpretation.
Equations (13)-(15) are restricted to positive G, with a positive reference
G also required in the first integral. They are not imposed at a zero-volume
boundary. A positive conserved-mass example satisfies `rho G^3 = C` throughout
its regular region but rejects that equation at the boundary value G = 0.

The comparison, Lambda-freedom, finite-past focusing, static, and
local-isotropy routes keep
only their branch-local specializations in their setup propositions. Each
route names the established general expansion dynamics as a separate
predecessor input; the expansion theorem is not hidden inside downstream
setup bundles or silently reconstructed from duplicated assumptions. In
semantic coverage, route certificates establish only dependency availability:
each result step recovers the selected predecessor, branch-local setup, and
calculation or interpretation contracts from its own `ClaimsHold` map before
applying the paper-local theorem.

Coverage uses one dependency-aware route-certification path for both root and
dependent branches. Raw paper-local inputs construct the complete declared
route list through `all_routes_are_semantically_realizable`; the per-route
exhaustiveness theorem projects from that construction instead of accepting
finished route certificates as assumptions.

The Raychaudhuri context owns the eight paper-local selections and builds its
unique shared `selectedModel`, retaining all ten route-used relations. The
checked `focusing_model_retains_paper_semantics` theorem is consumed by
applicability,
while `raychaudhuri_focusing_model_inputs_establish_theory_model_grounding`
uses only the shared congruence setup, governing equations, timelike character,
geodesicity, and paper-local theory/world bridges. Contraction, evolution,
finite collapse, and focusing remain in the technical route. Model use,
representation, and entailment retain the exact shared semantics.

## Value-Level Countermodel Audit

The ten checked witnesses retain the physical distinctions used by the
original argument. The named time comparison has two distinct times,
positive `G_A = G_B = 1`, and a nonnegative interval, but has
`rho G^3 = 1 != C = 0`. The general congruence witness has one timelike and
geodesic worldline, one local section, positive local volume, and normalized
volume acceleration one while the equation-(11) right-hand side is zero.
Its zero-Lambda, zero-spin, nonnegative-source specialization still has zero
past-contraction magnitude.

The finite-past witness has positive initial volume, a finite positive
parameter interval, and final volume zero, but no curvature-divergence
witness. The nonspinning comparison fixes density and expansion and has
`G_A = 2`, `G_B = 1`, while its minimum intermediate volume is zero. A
separate Lambda witness increases the allowed Lambda from zero to one and the
time scale from one to two, while the fixed-Lambda isotropic and anisotropic
time scales remain equal. The static witness has one locally static region and
`Lambda = 4 pi rho`, but no globally static region. Finally, the isotropic
expansion witness has zero rotation, zero anisotropy, and one expanding
region, but no contracted-curvature or isotropic-geometry calculation. No
proposition pair or `Unit`-carrier truth table replaces these value-level
distinctions.

## Acceptance Criteria

- Every substantive route terminates in a checked Lean theorem.
- Expansion dynamics, time-scale comparison, observational Lambda freedom,
  finite-past focusing, static assessment, local spatial isotropy, and scope
  remain distinct routes.
- Downstream branch setups are local, while their calculations and conclusions
  explicitly depend on the selected general expansion-dynamics premise.
- Implication-valued calculations and interpretations are independent source
  hypotheses; result steps recover and apply them from exact `ClaimsHold`
  premise lists rather than certificate-derived outputs.
- Coordinate calculations, integrations, and curvature identities remain
  explicit theorem hypotheses.
- The imported equation-(11) calculation retains explicit real-valued
  magnitudes for the normalized volume second derivative, cosmological
  constant, density, anisotropy squared, and rotation squared; the sign
  pattern is checked separately from the deferred coordinate derivation.
- The zero-Lambda nonspinning specialization has a checked theorem that the
  equation-(11) right-hand side is nonpositive under nonnegative density
  and anisotropy-squared values.
- The finite-past route realizes every shared congruence-focusing claim and
  separately establishes theory/model/world grounding.
- The source-map normalization step from the finite-past result to shared
  focusing is witnessed by
  `finite_past_singularity_realizes_shared_congruence_focusing`; it consumes
  the established finite-past premise rather than replaying raw setup,
  evolution, and collapse inputs.
- The finite-past inputs construct the output-led established result and its
  direct
  `NonvacuousFiniteParameterCongruenceFocusingAt` proposition, so valid
  positive-profile setup, contraction, nonpositive evolution, finite
  separation, profile collapse, and focusing hold together at the selected
  model rather than only behind implication-valued calculations; the complete
  route is reconstructed from those witnesses.
- `zero_lambda_source_inputs_realize_structural_congruence_focusing` executes
  that route as an ordinary explanation without requiring provenance. The
  stronger
  `zero_lambda_source_inputs_realize_source_structural_congruence_focusing`
  retains Raychaudhuri's typed zero-Lambda timelike-volume derivation, exposes
  it, and entails the ordinary explanation when provenance is forgotten.
- The shared model's eight indices and ten relations are retained exactly;
  changing any one fails the original context's selected semantics and is
  covered by the framework mutation audit, including model entailment; the
  separate direct mutation audit also shows that each change destroys
  nonvacuous focusing itself.
- The grounded focusing adapter transfers every retained shared claim to the
  local relativistic-cosmology theory and represented matter cloud.
- Vanishing local volume is not silently promoted to curvature divergence.
- Nonnegative density and anisotropy alone are not silently promoted to
  nonpositive evolution while a positive rotation term remains available.
- Local static balance is not promoted to global staticity, isotropic
  expansion is not promoted to spatial isotropy without the curvature bridge,
  and a larger Lambda is not attributed to anisotropy.
- Source-map atoms have exhaustive paper-local semantics and every route has
  a semantic realization theorem.
- Raw paper-local inputs certify every source-ordered route before the
  exhaustive theorem projects individual route identifiers; no completed
  route certificate is an input to exhaustiveness.
- Coverage policy rejects premise-ignoring `certifyStep`,
  `atomOutputOfRoute`, and
  `formula_eval_of_route_certificate`, and checks each nontrivial route's
  selected premise set and paper-local bridge.
- Source, policy, build, formal-logic, and axiom audits pass.

## Non-Goals

- proving the coordinate or integration calculations;
- formalizing Lorentzian differential geometry;
- asserting that rotation supplies a viable nonsingular cosmology;
- identifying the paper's volume-collapse conclusion with later singularity
  theorems.
