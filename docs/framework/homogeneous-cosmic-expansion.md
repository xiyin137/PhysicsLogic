# Homogeneous Cosmic Expansion

`PhysicsLogic/Framework/HomogeneousCosmicExpansion.lean` is independently
earned by Friedmann 1922 and Lemaitre 1927.

## Actual Fluid Histories

The neutral route below remains independent of a particular field equation.
A separately audited `HomogeneousFluidHistory` component now realizes the
closed homogeneous field equations used by both original clients. With
`v=deriv R`, `a=deriv v`, and effective source coupling `g`, it defines

```text
C = 3 v^2 + 3 c^2 - (lambda + g rho) R^2
S = 2 R a + v^2 + c^2 - (lambda - g p) R^2
E = R deriv(rho) + 3 v (rho + p)
```

`C=0` in a neighborhood of a regular positive-radius point implies
`3 v S = g R^2 E`. Thus the field equations imply energy conservation,
including at a turning point; conservation and `v != 0` imply the spatial
equation. Cancelling `v` at zero is invalid; separate continuation arguments
are not excluded. Pointwise constraint satisfaction is not a differentiable
identity. No existence or uniqueness theorem is imported into this claim.

Friedmann supplies `g=kappa c^2` and dust pressure zero. Lemaitre supplies
`c=1` in length-valued proper time, `g=kappa`, and the actual radiation
pressure before his selected astronomical specialization. Both main routes
derive a positive `NonvacuousHomogeneousFluidEvolutionAt` result. The separate
coasting-fluid consumer uses the public equations without paper imports or
production countermodels. Its negative pressure is an independent effective
fluid test, not an assertion about either original paper's source matter.

## Shared Route

The proof-free selected model contains a cosmos, spatial geometry, matter
description, two times, two radii, and one regime. It also retains the nine
paper-local relation families that give those indices physical meaning:
homogeneous geometry, uniform matter, field-equation applicability, spatial-
scale representation, time ordering, radius evolution, selected
nonstationary-history membership, radius increase, and homogeneous
expansion.

The shared context owns all eight selected physical values and uses `modelAt`
only as the constructor behind its unique `selectedModel`.
`SelectedHomogeneousCosmicExpansionSemanticsAt` states that the supplied model
equals that context-selected model; a candidate cannot certify changed
cosmological indices by rebuilding itself. The route requires that exact
semantics proposition together with:

1. homogeneous spatial geometry;
2. uniform matter;
3. applicability of relativistic field equations;
4. both radii representing spatial scale at their selected times;
5. an explicit paper-local calculation producing a radius-evolution
   relation;
6. a separate paper-local calculation establishing that both selected
   radius-time points lie on one nonstationary solution and that the later
   radius is larger;
7. a paper-local interpretation of that increase as homogeneous cosmic
   expansion.

The established result is output-led: it retains exact selected semantics and
the direct nonvacuous physical result, not the implication-valued calculation
contracts. `established_expansion_exposes_complete_route` reconstructs those
contracts from the inhabited setup and outputs when route-level reasoning is
needed. These ingredients are exposed as eighteen exhaustive shared claims.
In particular,
`NonvacuousHomogeneousCosmicExpansionAt` states the realized stopping point
directly on one model: homogeneous setup, radius evolution, one selected
nonstationary history through both radius-time points, increase, and the
physical expansion interpretation must all hold together. It does not reuse
the implication-valued calculation contracts.

## Dynamics Projection

`toRadiusHistoryDynamics` exposes the selected solution as a neutral
`Paradigm.Dynamics.Dynamics` on spatial radii. Its evolution parameter is the
ordered pair of physical endpoint times. An evolution requires the obtained
radius equation, endpoint ordering, and a solution history through the two
radius-time points. It deliberately does not require increase or interpret
the history as cosmic expansion.

Every nonvacuous or established expansion therefore exhibits one actual
`HasForwardEvolutionAt` witness, with the selected later radius as its final
state. This is an existence result only. It supplies neither global forward
totality nor uniqueness of the continuation.

## Structural Explanation Projection

`HomogeneousExpansionStructuralConstraint` and
`SelectedHomogeneousExpansionPhenomenon` are distinct proof-free types. The
constraint retains the selected cosmos, geometry, matter, endpoint times,
endpoint radii, and regime, but contains no evolution, branch, increase, or
expansion conclusion. The phenomenon selects the same physical indices; its
obtaining proposition requires one nonstationary history through the
endpoints, radius increase, and the physical homogeneous-expansion
interpretation.

Satisfaction in `toStructuralExplanationContext` requires the exact selected
model and the complete source-ordered technical route. The generic necessity
proof applies the field-equation calculation, increasing-branch calculation,
and interpretation in order. It does not consume
`EstablishedHomogeneousCosmicExpansionAt` or
`NonvacuousHomogeneousCosmicExpansionAt`. Thus the result is a structural
explanation of why the selected expanding history follows from the retained
homogeneous relativistic route, not a causal explanation of why the universe
began or continues to expand.

## Source-Sensitive Provenance

`HomogeneousCosmicExpansionSourceConstraint` extends the proof-free
constraint vocabulary with a typed derivation token and a proposition-valued
`derivationObtains` relation. It stores no proof, route output, or expansion
conclusion. Satisfaction in `toSourceStructuralExplanationContext` requires
both the ordinary applicable physical route and a separate realization of the
selected source token. The generic theorem
`source_derivation_and_applicable_route_realize_structural_homogeneous_expansion_explanation`
then derives the same selected expansion phenomenon without consuming an
established or nonvacuous endpoint. The resulting explanation exposes its
derivation relation and conservatively entails the ordinary homogeneous-
expansion explanation after forgetting only that provenance.

This additional index matters even when two papers realize the same physical
route. `FriedmannHomogeneousExpansionDerivationObtains` requires the
variable-curvature setup, branch split, nonstationary reduction, root and
monotone-world calculations, and the explicitly reconstructed expansion
bridge. `LemaitreHomogeneousExpansionDerivationObtains` instead requires the
homogeneity-preserving variable-radius setup, field/conservation calculation,
and constant-mass calculation that returns Lemaitre's explicit expansion
interpretation. The source-sensitive explanations therefore share an
explanandum without identifying their derivations or erasing the difference
between reconstructed and explicit historical interpretation.

## Grounding

Generic theory and world membership require the exact context-selected model
and its homogeneous relativistic setup: homogeneous geometry and matter,
field-equation applicability, both radius-as-spatial-scale assignments, and
ordered times. The generic grounding constructor also consumes explicit
paper-local theory use, world representation, and conditional claim
transfers. It does not consume radius evolution, branch selection, the
expansion interpretation, any calculation contract, or the established
result. The resulting `theoryEntails` and `trueIn` judgments retain the
theory-use and world-representation evidence rather than returning bare
paper-local claims.

## Independent Realizations

Friedmann realizes the route through homogeneous curvature, the independently
certified stationary/nonstationary split, nonstationary field-equation
reduction, root classification, and an established monotone-world assessment
selecting one radius history containing the two selected points. His original
pp. 383-385 directly establish an
increasing homogeneous curvature radius; the shared expansion predicate is
an explicit reconstructed interpretation of that physical scale change, not
later expansion-of-space wording attributed to Friedmann. His Einstein and de
Sitter matter contrast, density and mass relations, parameter-conditioned
root regimes and forbidden intervals, second monotone class and distinct
creation duration, periodic amplitude and critical-period behavior, temporal
readings, cosmological-constant scope, tentative future guidance, and period
illustration remain local.
His adapters assign all eight Friedmann values to the shared context, use its
unique `selectedModel`, prove that it retains all nine Friedmann relation
families, and reject a different model at the theory-use and world-
representation bridges.
`friedmann_source_inputs_realize_structural_homogeneous_expansion_explanation`
starts before the paper-local monotone-world result. It executes the branch
split, nonstationary reduction, root classification, and monotone calculation
in source order, then applies the separate reconstructed interpretation to the
calculated history and increase. It accepts neither
`EstablishedMonotoneWorldAssessment` nor a terminal shared expansion result.
The older monotone-result adapter remains a compatibility path that constructs
the applicable route, structural explanation, output-led established result,
and direct nonvacuous proposition from the completed paper result.
`friedmann_source_inputs_make_shared_homogeneous_expansion_route_applicable`
isolates that raw route, and
`friedmann_source_inputs_realize_source_structural_homogeneous_expansion_explanation`
combines it with the distinct reconstructed-interpretation source token.

Lemaitre realizes the route through a homogeneity-preserving variable-radius
slicing, variable-radius field equations, energy conservation, and the
constant-total-mass expanding solution containing both selected radius-time
points. His pressure bookkeeping, asymptotic
radius, redshift, velocity-distance approximation, 42-nebula calibration,
and radiation-pressure suggestion remain local.
His adapters independently assign the Lemaitre values, construct the
context's unique `selectedModel`, and certify it before using it in the
shared route. The constant-mass result retains a source-anchored bridge from
the selected radius history and its increase to homogeneous expansion,
distinct from the later nebular-recession interpretation; the adapter applies
that bridge directly to the constant-mass result's selected history and
increase rather than treating expansion as a stored sibling conclusion. It
first constructs the applicable route, then derives both its structural
explanation and the same direct nonvacuous shared expansion proposition. The
paper's radiation-pressure suggestion is not an input to either theorem.
`lemaitre_source_inputs_realize_structural_homogeneous_expansion_explanation`
starts earlier still: it executes the variable-radius field/conservation
calculation and the constant-mass expansion calculation from the selected
setup, then applies the returned history-indexed interpretation bridge. It
accepts neither `EstablishedConstantMassExpansion` nor a shared terminal
endpoint. The constant-mass-result adapter remains available for compatibility.
`lemaitre_source_inputs_make_shared_homogeneous_expansion_route_applicable`
isolates the raw route, while
`lemaitre_source_inputs_realize_source_structural_homogeneous_expansion_explanation`
requires the separate Lemaitre derivation token whose realization includes the
explicit expansion bridge returned by the constant-mass calculation.

## Logical Cautions

- Homogeneous geometry and matter do not perform the radius calculation.
- A radius-evolution relation and an arbitrarily increasing pair do not show
  that the selected radii belong to one solution of that relation.
- An increasing parameter does not become cosmic expansion without a spatial
  scale representation and interpretation bridge.
- Lemaitre additionally checks strict growth of the source-selected numerical
  radii before deriving positive spectral redshift and recession from his
  exact period/radius equation; those source-specific optical consequences do
  not follow from the shared expansion framework alone.
- An equation-backed forward radius history does not imply radius increase or
  a physical expansion interpretation.
- An established selected expansion can coexist with a second continuation
  from the same radius and time interval; the shared result is not a
  determinism or well-posedness theorem.
- A structurally explained selected expansion can likewise coexist with
  forward branching; structural explanation does not add uniqueness.
- A model may declare the selected history, increase, and expansion outputs
  while the homogeneous relativistic setup is false. The phenomenon then
  obtains but its route-bounded structural explanation does not.
- A completed expansion, its applicable route, and the explained phenomenon
  do not manufacture a paper-local derivation. With a false selected
  `derivationObtains` relation, the source-sensitive explanation is false.
- Structural derivation of the selected expansion is not a physical causal
  account of the origin or maintenance of expansion.
- Implication-valued calculations are not applicable without the setup and
  cannot exhibit the direct nonvacuous expansion proposition.
- A model with a false homogeneous setup cannot be theory/model/world
  grounded merely by declaring all downstream claims true.
- A completed technical route does not supply theory/model/world grounding.
- Exact selected-setup grounding does not supply radius evolution or the
  homogeneous-expansion route.
- Declared theory and world claims do not reconstruct a missing calculation.
- The retained finite model has distinct ordered times and radii and realizes
  the complete expansion route nonvacuously.
- Changing any one of the eight selected indices or any one of the nine
  retained relation families falsifies the direct nonvacuous expansion
  proposition itself. The older seventeen-component mutation audit also
  independently checks exact selected semantics.
