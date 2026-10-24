# Scalar Correlator Composition

`PhysicsLogic/Framework/ScalarCorrelatorComposition.lean` is earned by the
independent scalar-correlator routes in Gubser-Klebanov-Polyakov 1998 and
Witten 1998.

The component composes two previously earned results:

- a full boundary generating-functional dictionary, including the explicit
  differentiation bridge from boundary correlators to on-shell bulk
  derivatives;
- a physical-branch bulk-scalar/boundary-operator dictionary, including the
  scalar mass-dimension relation.

Composition additionally requires exact paper-local links from the selected
source to the selected field and operator and from the selected bulk
configuration to that field. Each paper packages those links together with
the two selected child setups as
`SelectedScalarCorrelatorCompositionSetupAt`. This setup certificate contains
no proposal, child result, wave calculation, differentiation bridge, or
two-point calculation. A separate calculation bridge must then realize the
paper's scalar two-point power law at the established operator dimension. The
technical route consumes the setup certificate, both child results, and that
calculation bridge. It also requires an inhabited variation type through the
selected boundary setup: a family of universally quantified derivative
equalities over no variations is not an actual correlator calculation.

The scaling relation receives the complete selected boundary-correlator map
as an argument. It is therefore not a disconnected exponent label: each
paper must explicitly identify that represented correlator family with its
scalar two-point calculation.

The two calculations are deliberately not identified. GKP uses the boundary
flux of a minimally coupled massless scalar and records decay power `8` at
dimension `4`. Witten solves the massive scalar equation, evaluates the
on-shell action, and obtains a position-space power `-2 Delta` for the larger
physical root. Their Green functions, boundary conditions, actions,
normalizations, and explicit correlator representations remain paper-local.

The proof-free model retains both complete child models and four relation
families: source-to-field, source-to-operator, bulk-to-field, and the
paper-local two-point statement. Exact selected semantics therefore cannot
silently exchange either child model or any compatibility relation. The
output-led `EstablishedScalarCorrelatorCompositionAt` retains the selected
composite setup plus `NonvacuousScalarCorrelatorCompositionAt`. The latter
directly requires the inhabited boundary dictionary, direct scalar
dictionary, all three links, and the realized dimension-indexed two-point
statement at one model. It stores no child route or calculation bridge;
framework accessors reconstruct the complete route from the retained outputs.
A finite model realizes that endpoint, and a six-family mutation audit shows
that changing either child dictionary or any added relation destroys it.

The complete route now also projects to the mature structural-explanation
interface in `Paradigm/ExplanationModes.lean`. The proof-free
`ScalarCorrelatorCompositionConstraint` retains both child calculation models
and the source/field/operator compatibility relations but no two-point output.
The distinct `DimensionIndexedScalarTwoPointPhenomenon` retains the selected
boundary-correlator map, source, operator, and operator dimension.
`applicable_composition_realizes_structural_scalar_correlator_explanation`
requires the exact setup, both child dictionaries, and the paper-local
two-point calculation before the constraint can necessitate that phenomenon.
GKP and Witten derive the projection independently through their complete
routes.

The source-sensitive refinement adds
`ScalarCorrelatorCompositionDerivationConstraint`, which retains the same
proof-free composition constraint together with one typed paper-local
derivation and its proposition-valued realization relation. GKP's token keeps
the minimum-action dictionary, massless boundary-flux calculation,
dimension-four branch, and quadratic two-point scope. Witten's distinct token
keeps the partition-function saddle, massive larger-root and source-weight
calculation, and Green-function/on-shell two-point result. Their adapters
reconstruct the raw shared route from those inputs before invoking
`source_derivation_and_applicable_composition_realize_source_structural_scalar_correlator_explanation`;
neither consumes the established composition or ordinary explanation. The
source-sensitive explanation exposes its retained derivation and entails the
ordinary structural explanation after forgetting provenance.

A finite converse model retains an inhabited exact setup and declares the
selected dimension-indexed two-point statement while making the boundary and
on-shell functionals unequal. The phenomenon obtains, but neither composition
applicability nor structural explanation follows. This is structural rather
than causal or mechanistic explanation, and it supplies neither derivational
reduction nor full AdS/CFT duality.

A second finite countermodel has the completed route and ordinary structural
explanation while its source relation is false. It therefore cannot realize
`RouteSourceStructuralScalarCorrelatorExplanationAt`: a common two-point
output does not identify GKP's massless-flux derivation with Witten's massive
Green-function derivation.

Theory/model/world grounding requires the setup-only composite certificate,
including both selected child setups and the three compatibility links, but
is independent of the functional proposal, both child results, scalar wave
calculation, differentiation bridge, two-point calculation, and completed
composition. Countermodels show that either child result alone, both child
results without compatibility and scaling, or semantic grounding without the
technical routes cannot establish the composed conclusion. A separate
empty-variation countermodel satisfies the child contracts and the
implication-valued two-point bridge while failing both route applicability and
the direct nonvacuous endpoint. Another model has all direct composition
outputs but lacks the selected setup and therefore cannot be grounded.

Primary anchors are GKP v1, section 3, especially the proposed `W = K = S`
dictionary and the minimally coupled scalar calculation, and Witten v1,
sections 2.1, 2.2, and 2.5, especially equations (2.10), (2.16), and
(2.40)-(2.41). The original v1 TeX and stable PDFs are archived under
`references/`.
