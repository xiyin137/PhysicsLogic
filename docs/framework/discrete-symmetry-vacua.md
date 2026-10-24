# Finite Symmetry Breaking and Vacuum Multiplicity

`PhysicsLogic/Framework/DiscreteSymmetryVacua.lean` extracts one narrow
technical inference shared by Witten 1982 and Seiberg-Witten 1994:

1. an exact finite symmetry is spontaneously broken in a selected regime;
2. the parent group and unbroken subgroup have stated finite orders;
3. the residual order is strictly smaller than the parent order;
4. a paper-local physical bridge identifies the distinct vacua with the
   cosets of the unbroken subgroup;
5. the subgroup-index calculation fixes the vacuum count.

The framework does not define a generic physical vacuum. It records only the
counting relation needed by both papers. The actual vacuum states, condensates,
regimes, and dynamical mechanisms remain paper-local.

## Logical Separation

`FiniteBreakingPatternAt` keeps exact law symmetry, spontaneous breaking, and
the parent and residual orders separate. `CosetsRealizeVacuaAt` is an explicit
physical bridge rather than a definition of symmetry breaking.

`SymmetryCountingRouteApplicableAt` first requires that the selected model is
exactly induced by the paper-local context, then records the five technical
premises needed to use the counting route: the breaking pattern, positive
residual order, proper residual order, subgroup-index arithmetic, and the
coset-to-vacuum bridge. It contains neither the resulting vacuum count as an
assumed conclusion nor an independent calculation.
`applicable_counting_route_predicts_vacuum_count` derives the full
`SymmetryBreakingPredictionAt`, while
`applicable_counting_route_predicts_multiple_vacua` proves that a proper
positive residual subgroup forces the predicted count to exceed one.
`NonvacuousSymmetryBreakingPredictionAt` is the direct model-level endpoint:
it retains the complete physical route, exact count, and multiple-vacuum
conclusion after exact context equality has been consumed.
`EstablishedSymmetryBreakingPredictionAt` is definitionally exact context
selection together with this direct endpoint. Checked projections reconstruct
the counting route and flattened prediction from the direct breaking, order,
coset, count, and multiplicity facts.
`IndependentCalculationAgreesAt` additionally requires a distinct paper-local
calculation of the same count.

The module connects its technical breaking predicate to
`Philosophy.Symmetry.SymmetryContext.SpontaneouslyBrokenAt` through an explicit
realization proposition. This preserves the foundational distinction between
an exact law symmetry and a selected non-invariant state.

It also connects the complete technical route to
`Philosophy.TheoryModel.TheoryModelContext`. The proof-free calculation model
retains five selected indices: system, regime, parent order, residual order,
and predicted count. It also retains exactly the five relation families used
by the route: exact law symmetry, spontaneous breaking, parent-order readout,
residual-order readout, and vacuum-count readout. It contains no proof fields.
The selected-semantics certificate states that all ten components are exactly
the ones induced by the paper-local context. Exact symmetry, spontaneous
breaking, order calculations, subgroup-index arithmetic, coset realization,
route applicability, and the resulting count remain proposition-valued
claims that require explicit model-to-theory and model-to-world transfer.

Those five indices are owned by `DiscreteSymmetryVacuumContext`, and
`selectedCalculation` constructs the unique selected model from them. The
certificate is therefore not reflexive agreement with indices read back from
an arbitrary candidate. Changing any one of the candidate's system, regime,
parent order, residual order, or predicted count fails selection against the
unchanged context. The finite audit model is also a positive order-four to
order-two breaking model with two vacua. Typed mutations of each selected
index and each retained relation family therefore fail the direct
`NonvacuousSymmetryBreakingPredictionAt` proposition itself, not only the
exact-selection certificate. A second context selecting a different system
rejects the same otherwise complete direct output, proving that a calculation
cannot self-select its paper scope.

Grounding the calculation model is strictly weaker than establishing any of
those claims. The generic constructor requires only the exact selected-model
certificate, paper-local theory use and world representation, and conditional
claim-transfer bridges. A typed countermodel grounds that exact model while
spontaneous breaking and the complete symmetry-counting route are false.

The same complete route now has ordinary and source-sensitive structural
explanation semantics. `DiscreteSymmetryVacuumConstraint` is proof-free and
selects only the exact calculation model; the distinct
`FiniteVacuumMultiplicityPhenomenon` retains its system, regime, two finite
orders, and predicted count. The ordinary explanation theorem executes the
raw coset route to derive exact count and multiplicity rather than consuming
an already-established prediction. `DiscreteSymmetryVacuumDerivationConstraint`
adds one typed paper-local derivation and realization relation. Forgetting
that provenance entails the ordinary explanation, but a checked finite
countermodel has the complete route and ordinary explanation while its source
relation is false.

Both independent clients realize that proposition rather than merely importing
it. Witten's context represents the anomaly-free generator, the quantum
discrete chiral law, the `N` condensate phases, cyclic generator action
`p -> p+1 mod N`, and the residual-order observable. Seiberg-Witten's context
represents the exact microscopic finite law separately from the two quotient
phases of the selected `Z4 -> Z2` vacuum, with the generator exchanging those
phases. Their finite-breaking-pattern theorems consume
`foundation_breaking_realization_supplies_exact_broken_phase`.

Both adapters now expose named theorems that consume a grounded prediction and
transfer every finite-breaking, properness, arithmetic, coset, applicability,
vacuum-count, and multiplicity claim to the selected theory and represented
world. Each also exposes a named direct nonvacuous prediction theorem. The
established prediction realizes all fourteen shared claims, including exact
selected-model semantics. Separate exact-retention mutation theorems change
each of the five indices and each of the five relation families. A stronger
typed audit mutates the same ten components in a model that really satisfies
the full route and proves that every mutation destroys the direct nonvacuous
prediction.

## Paper Realizations

- Witten 1982 uses the anomaly-free `2N` chiral subgroup, the conjectured
  gluino condensate leaving the twofold subgroup, and the stated
  one-vacuum-per-coset rule to conditionally predict `N` infinite-volume
  vacua. Its adapter first proves that this counting route is applicable and,
  from `N >= 2`, that the order-two residual subgroup is proper.
  Its technical spontaneous-breaking predicate requires both the exact
  anomaly-free law and the condensate hypothesis. Non-invariance is checked
  from the cyclic action using the physical `N >= 2` scope. A countermodel
  shows that the `N = 1` modular orbit is invariant. The finite-volume index
  proves only a lower bound, so it is not mislabeled as an independent exact
  vacuum calculation.
  Its context is parameterized by the selected color rank and owns that rank,
  a four-dimensional regime with infinite spatial volume, and the counting
  data `(2N, 2, N)`; this is a family of paper models indexed by rank, not one
  rank-free global model. A named retention theorem exposes the rank, both
  regime fields, and all three counting values.
- Seiberg-Witten 1994 uses the mass-deformed `Z4 -> Z2` expectation to predict
  two vacua, while the monopole and dyon singularities supply an independent
  effective-theory calculation of two isolated vacua. Its order-two residual
  subgroup is explicitly proved proper inside the order-four parent.
  Existence of the exact
  parent `Z4` law is represented separately from selection of a
  `Z4 -> Z2` vacuum. The symmetry count is grounded in explicitly named
  mass-deformed `N = 1` theory and world types, not in the microscopic
  `N = 2` theory that supplied the anomaly. The shared agreement theorem
  requires both routes. Grounding needs only the presence of the `N = 1`
  mass deformation; selection of exact `Z4`, spontaneous breaking, and the
  coset count remain technical-route inputs.
  Its child context owns a structured four-dimensional `SU(2)` gauge system
  with zero matter hypermultiplets, a deformation regime retaining the
  `N = 2` parent, preserved `N = 1`, and preserved `Z4`, and the fixed
  counting data `(4, 2, 2)`. A named retention theorem exposes all nine
  physical and counting fields.

## Countermodels

Checked countermodels establish that:

- a finite breaking pattern alone does not determine the vacuum count;
- the coset equation is non-informative when the residual order is zero;
- a nominal breaking label with parent order equal to residual order can
  satisfy a trivial one-vacuum index while failing proper breaking,
  multiplicity, route applicability, and the direct nonvacuous endpoint;
- the numerically correct count and subgroup arithmetic do not establish
  spontaneous breaking;
- the numerically correct count and coset arithmetic still fail the direct
  nonvacuous endpoint when spontaneous breaking is absent;
- a numerically correct count does not make the symmetry-counting route
  applicable;
- an applicable symmetry-counting route does not supply a logically
  independent calculation;
- an independent count does not supply the symmetry-breaking prediction;
- an established technical prediction does not supply theory/world grounding;
- theory/world grounding does not supply the symmetry-counting route;
- theory/world declarations do not reconstruct a missing counting route;
- direct two-vacuum outputs under the wrong exact context selection do not
  establish a prediction for that context.
