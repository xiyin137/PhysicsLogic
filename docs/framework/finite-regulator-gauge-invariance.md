# Finite-Regulator Gauge Invariance

## Repeated primary-paper route

The shared component is earned independently by:

- Kenneth G. Wilson, *Confinement of Quarks* (1974), journal pp. 2447-2451;
- Michael Creutz, *Monte Carlo Study of Quantized SU(2) Gauge Theory* (1980),
  journal pp. 2308-2311.

Both papers use a finite lattice regulator, an action quantity, a closed gauge
observable, compact or invariant group integration, an exact gauge-invariance
calculation, and a separate no-gauge-fixing interpretation. Wilson's angular
link construction and Creutz's pure `SU(2)` Monte Carlo system remain
paper-local.

## Exact shared model

`FiniteRegulatorGaugeCalculationModel` is proof-free. It retains four physical
indices:

- description;
- regulator;
- action quantity;
- closed observable.

It also retains all nine relation families used by the shared semantics:

- mathematical representation;
- gauge redundancy;
- quantity valuation;
- regulator-to-description assignment;
- finite-regulator scope;
- action-quantity role;
- closed-observable role;
- compact gauge integration;
- no-gauge-fixing conclusion.

The context owns all four indices and exposes one `selectedCalculation`.
`SelectedFiniteRegulatorGaugeDataAt` is full equality with that calculation,
so it fixes both indices and all relations. Wilson and Creutz each assign
their paper-local description, regulator, action, and observable in the
context and prove retention definitionally.
`SelectedFiniteRegulatorGaugeSetupAt` adds the actually realized finite
regulator, quantity roles, and compact integration without adding either
invariance output or the no-gauge-fixing conclusion.

## Logical route

The base route keeps the following propositions distinct:

1. finite regulated gauge setup;
2. paper-local action and closed-observable invariance calculation;
3. paper-local no-gauge-fixing interpretation bridge;
4. route applicability;
5. action invariance;
6. closed-observable invariance;
7. gauge fixing unnecessary;
8. established finite-regulator gauge invariance.

Together with exact selected-model semantics and the selected setup, these form
the ten base claims.
Representation existence and orbit completeness are not part of that route.
They are explicit additional premises before action and observable values
become nonvacuous representative-independent physical values, giving four
stronger claims and fourteen total claims in the extended lane.

`EstablishedFiniteRegulatorGaugeInvarianceAt` is output-led. It stores the
exact selected setup, action invariance, closed-observable invariance, and the
no-gauge-fixing output directly. Named exposure theorems reconstruct the
implication-valued calculation, interpretation bridge, and complete route.

`NonvacuousFiniteRegulatorGaugeInvarianceAt` removes the exact-record
certificate and the implication-valued route wrappers. It directly requires
the selected description/regulator relation, finite-regulator scope, action
and closed-observable roles, compact integration, both invariance outputs, and
the no-gauge-fixing output at one calculation model. Wilson and Creutz each
derive this proposition from their source-local setup and calculation.

The paper adapters replay the shared setup instead of accepting it and then
using only cached paper-local premises. Wilson rebuilds its lattice setup with
the shared description assignment, finite-regulator, action, closed
observable, and compact-integration facts. Creutz's context fixes the selected
lattice description by construction; its adapter rebuilds the local SU(2)
setup with the shared finite-spacing, action, closed-observable, and
compact-integration facts. Both then rerun their paper-local calculation. The
no-gauge-fixing conclusion is retained as a local implication that consumes
the resulting action and closed-observable invariance proofs; it is not an
unconditional sibling output of the calculation.

`NonvacuousOrbitCompletePhysicalGaugeValuesAt` is a separate stronger lane.
It adds an actually represented physical state, orbit completeness at that
same state, and representative-independent action and observable values at
that state. Thus a vacuous universal orbit law or an empty representation
cannot manufacture physical gauge values.

## Semantic boundary

Theory use and physical-world representation are independent of technical
route completion. `theory_model_inputs_establish_grounding` uses the exact
selected finite-regulator setup, theory use, world representation, and
conditional claim transfer. It does not assume either invariance output, the
no-gauge-fixing output, or orbit completeness.

The countermodel suite separates setup from action invariance, action from
closed-observable invariance, both invariances from the no-gauge-fixing bridge,
and gauge invariance plus an orbit law from physical representative
independence when no configuration represents a physical state. It also proves
both directions of the theory/model boundary: a completed technical route need
not be grounded, while a grounded selected setup need not satisfy the
invariance route. A directional countermodel also proves that invariant-looking
outputs outside the selected finite-regulator setup cannot be grounded. A
mutation audit changes every selected index and every retained
relation family and proves each mutation directly fails
`SelectedFiniteRegulatorGaugeDataAt`. A second finite model realizes both
direct nonvacuous propositions. Changing any selected index breaks the direct
regulated route, while changing any of the nine relation families breaks the
direct represented physical-value lane. The audit therefore checks physical
use, not only record inequality.

Confinement, loop-area laws, transfer matrices, update algorithms,
renormalization, and continuum limits remain excluded from this neutral
framework. The downstream loop-area framework may explicitly compose its
actual finite-regulator result with separately controlled confinement
physics. Its stronger source-sensitive composition retains an independently
realized regulated-gauge derivation, a distinct confinement derivation, and
a third paper-local joining proof. Wilson's compact angular-link and
plaquette construction joins to analytic minimal-surface tiling with a
small-hopping vacuum-loop restriction; Creutz's pure-SU(2) Wilson-action and
invariant-measure construction joins to detailed-balance equilibrium,
finite-size-checked numerical sampling, and a constant/perimeter/area loop
fit. Neither exact gauge invariance nor both completed source explanations
manufacture the missing joining argument.
