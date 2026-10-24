# Inflationary Patch

`PhysicsLogic/Framework/InflationaryPatch.lean` captures the narrow
patch-expansion inference independently realized by Guth 1981 and
Albrecht-Steinhardt 1982. It does not identify their old-inflation and
fluctuation-region mechanisms.

## Shared route

The proof-free calculation model retains a selected model, initial condition,
region, mechanism, homogeneity target, flatness target, and six
proposition-valued relation families:

1. model admissibility;
2. mechanism applicability;
3. mechanism production;
4. initial patch homogeneity;
5. accelerated expansion;
6. observed-region coverage.

The context owns all six physical indices: model, initial condition, region,
mechanism, and both targets. `selectedCalculation` is the unique calculation
at those values, and `SelectedInflationaryPatchDataAt` is full equality with
it. Guth and Albrecht-Steinhardt therefore instantiate one context per
paper-local initial-condition/region pair; a candidate cannot select itself by
supplying different indices.

Route applicability additionally requires explicit paper-local bridges from
that history to homogeneity and flatness production. The output-led
`EstablishedInflationaryPatchAt` instead retains exact selected semantics,
admissibility, mechanism applicability, initial homogeneity, distinct target
roles, accelerated expansion, observed-region coverage, and both produced
targets. `established_patch_reconstructs_complete_route` recovers the two
implication-valued bridges from those direct facts. The separate
`NonvacuousInflationaryPatchAt` endpoint drops exact record equality and
requires the same actual physical setup and outputs, but no stored bridge.
Twelve canonical claims make every retained premise, bridge, conclusion,
target distinction, and direct endpoint inspectable.

## Grounding boundary

The calculation, its containing cosmological theory, and its represented
physical region are distinct. Model membership and world representation each
require `SelectedInflationaryPatchSetupAt`: exact selected semantics,
admissibility, mechanism applicability, initial homogeneity, and distinct
homogeneity/flatness roles, plus an explicit paper-local use or representation
bridge.

Neither relation assumes accelerated expansion, observed-region coverage, a
target-transfer bridge, or target production. The generic
`theory_model_inputs_establish_grounding` theorem constructs grounding from
the selected pre-output setup and conditional claim transfer. A typed
countermodel grounds that complete setup while expansion, coverage, target
production, and the patch-expansion route are false. A converse countermodel
has all four outputs but cannot ground because the selected setup is absent.

Guth grounds his exact standard-model local-patch calculation in a selected
inflationary-theory role and represented expanded-patch role. Albrecht and
Steinhardt ground their exact fluctuation-region calculation in a selected
new-inflation-theory role and represented expanded-region role. Each paper
derives the technical patch result independently and combines it with
grounding only in its final grounded theorem.

The finite audit interpretation is now itself a completed, nonvacuous patch
route. Its admissibility, mechanism, local-region, expansion, containment,
and production relations hold only on the selected physical inputs, and its
homogeneity and flatness targets are distinct. It therefore realizes the
direct `NonvacuousInflationaryPatchAt` proposition. Direct activity theorems
show that changing any one of the six selected objects or six relation
families destroys that proposition itself. A coincident-target countermodel
can make the legacy implication route applicable while failing both output-led
endpoints, and a false-admissibility countermodel shows that implication-valued
bridges cannot fake them. The independent mutation audit also changes every
object and relation in the retained calculation and proves that each mutation
violates `SelectedInflationaryPatchDataAt`.

This finite interpretation mirrors Guth's prepared local region on preprint
pp. 16-17 and Albrecht-Steinhardt's fluctuation-region growth and separate
homogeneity/flatness conclusions on journal pp. 1222-1223. It is an audit
witness, not an additional cosmological model attributed to either paper.

## Source-sensitive bubble composition

`Framework/BubbleTransitionCompletion.lean` reuses this component through an
explicit patch-to-bubble handoff. Guth's patch and failed transition use the
same false-vacuum mechanism; Albrecht-Steinhardt's successfully expanding
fluctuation region instead uses a mechanism provably different from the
failed standard-bubble mechanism.

The stronger composed endpoint retains exact selection of both child
contexts and three independently realized derivations: the patch-expansion
argument, the bubble-obstruction argument, and the paper-local comparison
between them. An inhabited finite model has both sourced child explanations
and the ordinary composed endpoint but lacks the comparison derivation, so
it cannot satisfy source-sensitive composition. No bubble physics, graceful
exit, reheating, or global viability is inserted into the patch framework.

## Exclusions

The component does not define scalar fields, effective potentials, Friedmann
equations, tunneling, bubbles, reheating, monopoles, domain walls, graceful
exit, or global viability. Countermodels block homogeneity-to-expansion,
expansion-to-coverage, coverage-to-target, route-to-grounding,
grounding-to-route, single-patch-to-global-solution, and declared-
theory/world-claims-to-route converses.

The Albrecht-Steinhardt paper-local patch witnesses additionally retain the
initial fluctuation radius, expanded radius, observed radius, e-fold count,
and an independent curvature-deviation tolerance. Many e-foldings can
therefore coexist with insufficient observed-region coverage, and coverage
can coexist with unacceptable curvature. The deferred-physics witness keeps
thermalization and baryogenesis channels separate from those two solved
targets; no `Unit` truth table supplies the missing bridges.
