# Adiabatic Holonomy Framework

## Independent Primary Clients

- M. V. Berry, *Quantal Phase Factors Accompanying Adiabatic Changes*
  (1984).
- J. H. Hannay, *Angle Variable Holonomy in Adiabatic Excursion of an
  Integrable Hamiltonian* (1985).

The shared component is intentionally narrower than either paper. It does not
identify Berry phase with Hannay angle and does not define quantum
eigenstates, action-angle coordinates, spectral denominators, Liouville
conservation, integrability, or a semiclassical relation between the two
invariants.

## Shared Logical Route

`AdiabaticHolonomyCalculationModel` retains a parameter-dependent family, a
selected parameter space and slow closed cycle, a transported sector, a cycle
invariant, curvature data, paper-specific significance, one representative,
the full representation context, and every relation used by the route.

The context owns the selected family, parameter space, cycle, sector,
invariant, curvature, significance, and representative. Exact semantics is
equality with that context-selected model; a candidate cannot choose the eight
objects against which its own exactness is judged. The sensitivity audit
directly rejects every one-index mutation through the same semantic predicate,
along with mutations of all three representation maps and eleven route
relations. A separate direct witness makes the same eight indices, three
representation maps, and eleven route relations active in one actual
holonomy proposition rather than only in record equality.

`TechnicalRouteApplicable` requires separately:

1. the selected family, cycle, continuation, and representative setup;
2. the convention-dependent connection calculation;
3. the representation-invariant curvature calculation and one-orbit premise;
4. agreement of the connection and curvature routes on the selected cycle
   invariant;
5. traversal-duration independence; and
6. a paper-local bridge from that invariant to physical significance.

`applicable_route_establishes_adiabatic_holonomy` checks the route and uses the
shared representation theorem to derive a physically representative-
independent curvature value. It does not supply any paper-local calculation.

`NonvacuousAdiabaticHolonomyAt` is the model-native stopping point. It states
the complete slow closed-cycle setup, selected representative, connection
route, curvature route, one-orbit condition, traversal-duration independence,
paper-specific significance, and physically representative-independent
curvature value directly at one model. The projection theorem
`established_holonomy_exhibits_nonvacuous_adiabatic_holonomy` derives it from
every established route, and Berry and Hannay each expose that projection from
their own paper-local inputs.

`EstablishedAdiabaticHolonomyAt` is output-led: it is definitionally exact
selected semantics together with that direct nonvacuous endpoint. The
implication-valued significance bridge and the complete technical route are
reconstructed from the realized setup, calculations, and outputs when needed.

## Ordinary And Source-Sensitive Structural Explanation

`AdiabaticHolonomyConstraint` retains only the exact proof-free shared model.
It stores no paper-local provenance and no holonomy output.
`AdiabaticHolonomySourceConstraint` wraps that ordinary constraint with one
typed paper-local derivation and a proposition-valued realization relation. It
stores no proof that the derivation obtains. `AdiabaticHolonomyPhenomenon`
separately retains only the family, cycle, sector, invariant, curvature, and
paper-specific significance whose joint occurrence is to be explained.

`DirectStructuralAdiabaticHolonomyExplanationAt` requires the complete
applicable shared route, but no source token. Its constructor derives the
connection invariant, curvature construction, curvature route, duration
independence, significance, and physically representative-independent
curvature directly from that route. `DirectSourceStructuralAdiabaticHolonomyExplanationAt`
adds the independently realized paper derivation. The source-sensitive
explanation exposes that derivation and entails the ordinary explanation;
neither constructor consumes `EstablishedAdiabaticHolonomyAt` or
`NonvacuousAdiabaticHolonomyAt`.

Berry's ordinary adapter uses raw instantaneous-eigenstate transport, spectral
curvature, and interference premises; its source-sensitive adapter additionally
retains the typed pp. 45-48 derivation. Hannay's ordinary adapter uses raw
action invariance, angle evolution, and convention/curvature inputs; its
source-sensitive adapter additionally retains the typed pp. 221-225
derivation. The shared phenomenon does not identify the Berry phase with the
Hannay angle or identify either source derivation with the other.

## Theory, Model, And World

The selected calculation model, its containing theory, and its represented
physical system are distinct. `toTheoryModelContext` requires exact
`SelectedAdiabaticHolonomySetupAt` membership in theory membership and world
representation. Model entailment is the shared claim itself and does not
redundantly conjoin selection to every claim.

`theory_model_inputs_establish_grounding` consumes only:

- the exact selected-semantics certificate and inhabited slow closed-cycle
  setup;
- an explicit paper-local proposition that the theory uses that model;
- an explicit paper-local proposition that the model represents the selected
  physical system; and
- conditional transfers of each model claim to theory and world.

It consumes no connection or curvature calculation, duration-independence or
significance output, significance bridge, route applicability, or established holonomy. Berry and
Hannay expose named grounding theorems that delegate to this constructor. The
grounded-result constructor combines this independent grounding with the
separately established technical route.

## Converse Checks

The checked countermodels establish that:

- slow local continuation does not imply a closed cycle;
- a connection calculation does not imply the curvature route;
- a calculated invariant does not imply physical significance;
- curvature invariance without one-orbit completeness does not make a value
  representative-independent;
- invariance and a one-orbit law without an actual representative do not make
  a physical value;
- an implication-valued significance bridge can be vacuous without setup;
- that vacuous bridge cannot satisfy the direct nonvacuous holonomy
  proposition;
- a completed technical route does not supply theory/model/world grounding;
- exact selection without the slow closed-cycle setup cannot ground a model;
- an inhabited setup can be grounded while curvature construction, the
  technical route, and the direct endpoint remain false; and
- declaring every theory and world claim true does not reconstruct the
  technical route; and
- a completed holonomy and its ordinary structural explanation do not recover
  a paper-local source derivation and therefore do not supply the
  source-sensitive structural explanation.

The exact-model sensitivity audit independently observes all twenty-two
retained components. The stronger direct audit uses two actual representatives
of one selected sector plus a third nonrepresentative value; changing any of
the eight selected indices or fourteen retained representation/route
components destroys `NonvacuousAdiabaticHolonomyAt` itself.

The paper-local formula countermodels now preserve the quantum/classical
distinction at the value level. Berry's two-level witness keeps a positive
parameter-space radius and the Hermitian linear Hamiltonian of equation (12)
while falsifying the radius/energy relation; its spin witness keeps positive
field magnitude and `hbar`, the monopole coefficient, and the phase-factor
relation while falsifying the printed energy formula; and its curvature
witness keeps the connection-line-integral phase with nonzero curvature flux
while falsifying the surface-flux phase relation. Hannay's witness keeps a
positive-duration excursion, positive contour area, the normalized action
`I = A/(2 pi)`, and the dynamical-plus-geometric angle split while falsifying
the local curl equation (8). No constant proposition or name-only truth
table replaces these physical distinctions.
