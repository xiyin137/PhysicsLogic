# Trapped-Surface Incompleteness

`PhysicsLogic/Framework/TrappedSurfaceIncompleteness.lean` captures the narrow
global reductio derived by Penrose 1965 and explicitly reused by Hawking 1965.
It is neutral between future-directed gravitational collapse and
past-directed open-universe cosmology while preserving their different source
roles.

## Shared route

The route selects a physical description, spacetime, Cauchy hypersurface,
closed trapped surface, causal boundary, time direction, and regime. It keeps
the following propositions distinct:

1. regular global causal setup with a noncompact Cauchy hypersurface and the
   selected energy condition;
2. trapping of the selected closed surface in the selected direction;
3. finite focusing under temporary directional null completeness;
4. compactness of the associated causal boundary under completeness;
5. incompatibility of that compact boundary with the noncompact Cauchy
   topology;
6. directional null geodesic incompleteness obtained by discharging temporary
   completeness.

The proof-free calculation model retains those seven selected objects and all
twelve relation families consumed by the route. Its nineteen components are
part of the semantics, rather than ambient context that may vary unnoticed.
The canonical claim interpretation has eight cases, including exact selected
model semantics and the direct nonvacuous directional-incompleteness endpoint.

The output-led established result retains the exact selected global and
trapped-surface setup, the three conditional reductio laws, and the derived
directional conclusion. It does not store the applicable route; a checked
theorem reconstructs that route from the retained setup and outputs. It also
projects to
`NonvacuousDirectionalNullIncompletenessAt`: actual global causal setup,
actual trapped surface, the three conditional reductio laws, and rejected
directional completeness all belong to one model. The focusing,
compact-boundary, and topology clauses remain conditional because the papers
discharge completeness; the endpoint does not misreport the impossible
complete branch as an actual spacetime.

## Structural-explanation projection

The framework projects this route to `Paradigm/ExplanationModes` without
turning the terminal conclusion into its own explanation. The proof-free
`TrappedSurfaceReductioConstraint` retains the description, spacetime, Cauchy
hypersurface, trapped surface, causal boundary, time direction, and regime.
The distinct `DirectionalNullIncompletenessPhenomenon` retains only the
spacetime, direction, and regime. This type and field asymmetry is physical:
the explanatory structure contains global, trapping, focusing, boundary, and
topology information that the phenomenon itself does not.

`toStructuralExplanationContext` says that the constraint is satisfied only
by the exact selected model, constraint, regime, and complete
`TrappedSurfaceIncompletenessRouteApplicableAt`. The phenomenon obtains only
when that same selected model rejects directional null completeness. The
generic
`applicable_route_realizes_structural_directional_null_incompleteness`
theorem runs the focusing, compact-boundary, and topology reductio directly;
it does not consume `EstablishedTrappedSurfaceIncompletenessAt` or a
nonvacuous terminal wrapper. The Penrose adapter supplies the future-directed
route from the source inputs on journal pp. 57-58. The Hawking adapter supplies
the past-directed cosmological route from the large-sphere construction and
the imported Penrose global argument on journal pp. 689-690.

Two finite countermodels delimit the claim. Trapping, focusing, and compact
boundary without the topology obstruction do not realize the structural
explanation. Conversely, directional null incompleteness can obtain while
trapping and the entire reductio route are absent, so occurrence does not
explain itself.

## Source-sensitive projection

`TrappedSurfaceIncompletenessSourceConstraint` retains the exact model, a
typed paper-local derivation, and the proposition that this derivation
obtains. Penrose realizes his token from the original future-trapped-surface
route: orthogonal-null-congruence selection, optical-scalar evolution,
finite-affine area collapse, caustic interpretation, compact causal boundary,
and the degree obstruction against a noncompact Cauchy hypersurface. Hawking
realizes a different token from his flat/open cosmological model and
large-sphere past-convergence calculation together with explicitly imported
Penrose focusing, compact-boundary, and topology contracts.

The generic source theorem consumes a realized token and the raw applicable
reductio. It accepts no established or nonvacuous incompleteness endpoint and
no ordinary structural explanation. The accessor recovers the source relation,
while `source_structural_incompleteness_explanation_entails_ordinary_explanation`
forgets only that provenance and retains the same reductio route and
directional phenomenon. A converse finite model retains the complete route,
established result, ordinary explanation, and directional phenomenon while
assigning an always-false source relation. It therefore has no
source-sensitive explanation. Reaching the same directional
null-incompleteness conclusion does not erase whether the route was Penrose's
original derivation or Hawking's source-explicit reuse.

## Grounding boundary

The calculation model is not itself a theory or a represented world.
`toTheoryModelContext` makes model membership require the exact selected
model, its actual global-causal and trapped-surface setup, and an explicit
paper-local theory-use bridge. World representation requires the same
selected setup plus an explicit paper-local representation bridge.

Neither relation assumes focusing, boundary compactness, topology
obstruction, route applicability, or incompleteness. The generic
`theory_model_inputs_establish_grounding` theorem constructs the grounding
certificate from these selected-setup inputs and conditional claim transfer,
and a projection recovers that setup from any grounding certificate. A typed
countermodel proves that grounding may hold while the topology step, and
therefore the complete route, is false. A directional countermodel separately
realizes every direct reductio output on a non-selected model and proves that
those outputs cannot ground it.

Penrose supplies the theory and representation bridges from governed
nonspherical collapse, a constructed future-trapped surface, and a regular
represented collapse spacetime. Hawking supplies them from an expanding flat
or open cosmology, a sufficiently large past-trapped sphere, and a regular
represented homogeneous universe. Each paper establishes its reductio
separately and combines it with grounding only in the final grounded theorem.
Their named `penrose_inputs_realize_selected_incompleteness_setup` and
`hawking_inputs_realize_selected_incompleteness_setup` adapters expose the
precise physical setup used by grounding.
Penrose exposes one named retained model. Hawking exposes distinct named
homogeneous and perturbed models so its main and robustness routes cannot be
silently conflated.

## Conditional stability input

`TrappedSurfaceStability` can supply the upper trapped-surface setup only
through `EstablishedStabilityAdmissibleForIncompletenessTrappingAt`. This
paper-local bridge consumes the exact realized lower setup and its target
trapping output. It does not supply global causality, focusing, boundary
compactness, topology, or incompleteness. The generic direct endpoint remains
stability-agnostic, because a paper may earn trapping without a robustness
route. Penrose's and Hawking's source-order compositions instead expose
`NonvacuousStabilitySupportedDirectionalNullIncompletenessAt`. This stronger
proposition retains the direct nonvacuous stability child, exact output-led
established stability result, paper-local admissibility bridge, actual upper trapped
surface, and direct directional-incompleteness endpoint together.

The stronger
`SourceSensitiveStabilitySupportedDirectionalNullIncompletenessAt` retains
both exact selected models and verifies equality of their description, target
spacetime, target surface, time direction, and regime. It separately requires
the inhabited stability-supported result, the source-sensitive stability
explanation, the source-sensitive directional reductio, and a third
paper-local joining derivation. Individual projections recover each of the
three historical derivations. Its physical projection retains reference and
target trapping, controlled departure, the noncompact Cauchy and null-energy
hypotheses, all three conditional reductio laws, and only the selected
directional failure of null completeness.

Penrose's joining source retains controlled nonspherical collapse, his
literal optical-scalar equality chain, conditional finite-affine focusing,
the conditional compact boundary, and the noncompact-Cauchy degree
obstruction. Hawking requires a newly distinct source-sensitive reductio on
the **perturbed** spacetime. His joining source retains the literal
homogeneous large-sphere formula, both positive past-null convergence
branches, both perturbatively preserved branches, strict smallness relative
to the positive margin, absence of exact local symmetry, and the imported
perturbed global reductio. The homogeneous-source theorem cannot be
substituted for the perturbed target.

A physical missing-handoff countermodel retains the distinct collapse and
open-cosmology geometries, future and past directions, direct versus
covering-space global routes, Penrose's negative optical second derivative,
Hawking's unequal `3/2` and `13/2` null convergences, and his `1/4`
perturbation. It realizes inhabited composed stability and both independent
source-sensitive child explanations but rejects the source-sensitive
composition when the joining derivation is absent.

## Exclusions

The component does not define Lorentzian manifolds, Einstein equations,
energy tensors, affine parameters, curvature singularities, black holes, or
cosmic censorship. Those meanings remain paper-local or are mathematical
realization obligations. Countermodels block trapping-to-focusing,
focusing-to-topology, future-to-past incompleteness, completed-route-to-
grounding, grounding-to-route, and theory/world-claims-to-route converses.
They also block partial-reductio-to-explanation and
incompleteness-to-explanation converses.
The paper-local scope witnesses also keep actual affine and curvature data:
Penrose realizes finite future affine length with an extension obstruction,
uniformly bounded sampled curvature, and no positive-area horizon solution;
Hawking realizes finite past affine length with an extension obstruction and
unbounded future affine reach. Direction and curvature/horizon scope are
therefore not encoded by conclusion labels.
An exhaustive mutation countermodel changes each of the seven selected
objects and twelve relations in turn and refutes exact selected semantics.
Implication-valued reductio bridges can all hold while global setup is false,
but they cannot exhibit the nonvacuous endpoint. A separate finite model
realizes the actual setup-and-incompleteness side: changing any of its six
realized selected indices or nine realized relation families destroys that
endpoint. The boundary index and the focusing, causal-boundary, and
boundary-compactness relations remain exact retained data, but a checked
theorem shows why changing one of them alone need not alter the realized
endpoint after completeness has been discharged. A finite composed witness
realizes stability-supported incompleteness, while a complementary
countermodel realizes generic directional incompleteness with a vacuous
stability child and proves that this is not stability-supported.
