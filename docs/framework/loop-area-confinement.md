# Loop-Area Confinement

## Repeated use

`PhysicsLogic/Framework/LoopAreaConfinement.lean` is extracted from two
independent primary-paper uses:

- Wilson 1974 derives area suppression from a finite-spacing strong-coupling
  surface expansion and interprets it as binding of quark paths.
- Creutz 1980 measures finite-cutoff Wilson loops, fits an area-plus-perimeter
  form, identifies the area coefficient with string tension, and gives a
  qualified confinement interpretation.

The shared component does not identify their calculations. It retains only
their common proposition-valued route.

## Exact model

`LoopAreaConfinementCalculationModel` is proof-free. It retains six selected
indices:

1. description;
2. regime;
3. loop;
4. spanning surface;
5. static-source configuration;
6. string tension.

It also retains exactly seven relation families: regime validity, large
static-source loop, spanning surface, positive tension, area law, linearly
rising static potential, and confinement. `SelectedLoopAreaConfinementDataAt`
requires equality with the context's unique `selectedCalculation`. The context
owns all six indices as well as the seven relations; the predicate does not
assert that any retained proposition is true.

Wilson and Creutz each assign their fixed paper-local loop data in the context,
construct its named exact model, and prove retention definitionally. The
mutation audit changes every index and every relation family and proves each
change directly fails `SelectedLoopAreaConfinementDataAt`.

That equality audit is not the semantic endpoint. The module also defines
`NonvacuousLoopAreaConfinementAt`, which requires one actual calculation
model to satisfy regime validity, the selected loop/surface/source/tension
setup, the area law, the linear potential, and confinement directly. A finite
Bool witness realizes this proposition. Its six-index and seven-relation
activity theorems mutate each retained field separately and prove that every
mutation breaks the direct route itself, not merely exact model identity.

## Technical route

The applicable route contains:

1. exact equality to the context-selected calculation;
2. the selected loop-area setup;
3. a paper-local area-law calculation;
4. a paper-local linear-potential interpretation bridge;
5. a paper-local confinement interpretation bridge.

The established result is output-led. It retains
`SelectedLoopAreaConfinementSetupAt`, the area law, linear potential, and
confinement, but neither the calculation nor either interpretation function.
Checked eliminators reconstruct those implication-valued contracts and the
complete route from the direct outputs. Its eleven exhaustive claims cover
exact model selection, selected setup, all route members, applicability, all
outputs, and the established result. Continuum confinement is deliberately
absent.

`established_confinement_exhibits_nonvacuous_loop_area_route` projects the
direct proposition from an established result. Wilson's
`strong_coupling_route_exhibits_nonvacuous_shared_loop_area_confinement` and
Creutz's
`monte_carlo_route_exhibits_nonvacuous_shared_loop_area_confinement` then
derive that proposition at their named selected models from their complete
paper-local routes. The implication-valued calculation and interpretation
bridges therefore cannot count as realized physics when the setup is false.

The finite-regulator gauge component enters only through a paper-local
admissibility implication. Exact gauge invariance alone supplies neither
strong-coupling control nor numerical reliability, area behavior, or
confinement. The generic direct confinement endpoint remains
regulator-agnostic. Wilson's and Creutz's source-order routes additionally
derive `NonvacuousFiniteGaugeSupportedLoopAreaConfinementAt`, which
retains the direct nonvacuous finite-gauge child, exact established gauge
route, admissibility bridge, selected loop setup, and direct confinement
endpoint together. A finite composed witness realizes that proposition; a
countermodel realizes generic confinement with a vacuous gauge child and
proves that it is not finite-gauge-supported confinement.

## Structural explanation

The framework projects the complete selected technical route to
`Paradigm.ExplanationModes.StructuralExplanationContext`. Its typed
`LoopAreaConfinementRouteConstraint` retains the description, loop, spanning
surface, source configuration, and string tension. A model satisfies that
constraint only when it is the exact selected calculation and
`LoopAreaConfinementRouteApplicableAt` holds in its selected regime. Thus the
constraint includes the setup, area-law calculation, linear-potential bridge,
and confinement bridge; a bare area-law or confinement predicate is
insufficient.

The explained `ConfiningStaticPotentialPhenomenon` retains the selected
sources and tension. It obtains only when both the linearly rising static
potential and static-source confinement propositions hold. Wilson realizes
this explanation through the strong-coupling spanning-surface calculation and
binding interpretation. Creutz realizes it independently through the
finite-cutoff loop fit and separate potential and confinement interpretations.
Their distinct calculations remain paper-local.

The countermodel `confinement_outputs_without_selected_loop_route_do_not_structurally_explain`
makes the area law, rising potential, and confinement outputs true while
making selected-regime validity false. It therefore satisfies the output
labels but cannot satisfy the route constraint. The projection has no
continuum-limit, isolated-quark ontology, universal confinement mechanism, or
experimental-establishment conclusion.

## Source-sensitive provenance

The ordinary structural explanation deliberately forgets how a paper obtained
the route. `LoopAreaConfinementSourceConstraint` restores exactly that missing
provenance without storing proofs: it retains an exact loop-area calculation
model, a source-derivation token, and a proposition-valued relation saying that
the named derivation obtains. Its satisfaction predicate additionally requires
the candidate to be the context-selected calculation and requires the ordinary
loop-area route at that same calculation.

`source_derivation_and_applicable_route_realize_source_structural_loop_area_confinement_explanation`
is route-first. It consumes the raw source relation and raw applicable route;
it does not consume an established, nonvacuous, or ordinary structural
endpoint. The source explanation exposes its derivation relation. Its
conservative refinement first uses the retained exact-selection certificate,
then forgets only provenance and recovers the ordinary loop-area explanation.
The further converse theorem projects a direct
`NonvacuousLoopAreaConfinementAt` result from a source-sensitive explanation.
The finite countermodel
`complete_loop_area_route_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation`
keeps the complete route, established result, ordinary structural explanation,
and explained phenomenon true while making the selected source relation false.
Thus generic confinement logic cannot reconstruct historical derivational
provenance.

Wilson's token denotes the analytical strong-coupling spanning-surface
expansion and binding interpretation on journal pp. 2453-2455. It requires the
lattice construction, strong-coupling setup, surface expansion, minimal-area
calculation, vacuum-loop scope, separated source loop, positive tension, and
binding bridge. It excludes the later weak-coupling, string-resemblance, phase,
and continuum discussion. Creutz's independent token denotes the finite-cutoff
Monte Carlo loop fit and static-potential interpretation on journal
pp. 2312-2314. It requires the regulated simulation, equilibrium result,
independent numerical-reliability route, loop fit, and two interpretation
bridges. It excludes the later coexistence evidence and any continuum
confinement conclusion.

## Source-sensitive composition with regulated gauge invariance

`SourceSensitiveFiniteGaugeSupportedLoopAreaConfinementAt` retains both exact
selected models, agreement of their lattice description, the inhabited
regulated-gauge-supported confinement result, a paper-local source explanation
for finite-regulator gauge invariance, a separate source explanation for
confinement, and a third paper-specific joining derivation. Checked projections
recover each source independently and retain action and closed-loop gauge
invariance, absence of gauge fixing, the loop-area law, rising static
potential, and confined sources.

Wilson's joining source preserves equations (3.4), (3.6), and (3.8), analytic
minimal-surface tiling, the complete spanning-surface sum, the original
leading-area and normalized-loop formulas, equation (4.8) only as an author
expectation, the small-hopping negligible-vacuum-loop premise, and the
quark-antiquark binding conclusion. Creutz's independent source instead
preserves pure SU(2), exact finite-spacing gauge symmetry, detailed-balance
equilibrium, ordered/random starts and finite-size validation, statistical
uncertainty, and the displayed equations (3.20), (3.21), (4.3), and (4.4)
connecting the finite square-loop fit to its area coefficient.

The inhabited countermodel
`completed_finite_gauge_confinement_and_child_sources_without_handoff_derivation_have_no_source_sensitive_composition`
keeps the two papers' gauge groups and mechanisms distinct, twelve Wilson
surface plaquettes, a 10,000-site Creutz lattice, completed regulated
confinement, and both sourced child explanations. Nevertheless it rejects
composition when the paper-local joining derivation is false. No continuum
limit, all-coupling area law, exact asymptotic Monte Carlo theorem, absence of
string breaking with dynamical matter, or proved area-plus-perimeter
correction is inferred.

## Grounding boundary

Theory/model/world grounding is independent of route completion.
`theory_model_inputs_establish_grounding` consumes only:

1. exact model selection plus the actual valid loop, spanning surface,
   source, and positive-tension setup;
2. paper-local theory use;
3. paper-local world representation;
4. conditional transfer of model claims to the theory;
5. conditional transfer of model claims to the represented world.

It consumes no area-law calculation, interpretation bridge, output, or
established result. The final paper theorems combine this setup-bounded
grounding with their separately established technical routes. A positive
countermodel constructs complete grounding with a realized setup while the
area-law output remains false. A converse countermodel makes all three outputs
true while invalidating the selected setup and proves that grounding is then
impossible. Further countermodels show that route completion or declared
theory/world claims cannot manufacture a missing relation.

## Source-direction qualification

Wilson's shared adapter follows the paper's forward order on journal
pp. 2453-2455: closed-loop average, spanning-surface expansion, minimal-area
suppression, then binding interpretation. Creutz's Eq. (3.20)
states the expectation of an area form conditional on a linearly increasing
static-source potential. The numerical fit later identifies the area
coefficient with the string tension in Eq. (4.4). Consequently, Creutz's
area-law-to-potential use is represented as a separate paper-local
interpretation premise. It is not presented as a formal converse of Eq. (3.20).
