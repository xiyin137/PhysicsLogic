# Planar Exchange Statistics

`PhysicsLogic/Framework/PlanarExchangeStatistics.lean` extracts the narrow
inference independently used by Wilczek 1982 and
Arovas-Schrieffer-Wilczek 1984.

A selected pair consists of identical excitations restricted to a planar
configuration. The paper supplies a full winding path, an exchange path, and
the topological statement that two exchanges trace the full winding. A
paper-local phase calculation assigns phases to both paths and establishes
their composition. A separate paper-local interpretation classifies the
exchange phase as fractional statistics.

The proof-free calculation model retains all seven selected objects and all
nine relation families used by that route. Each paper names its exact model
and proves by definitional equality that the system, pair, paths, phases,
regime, setup predicates, phase predicates, composition relation, and
classification relation are precisely its paper-local ones. Every technical
proposition is indexed by this model.

The established proposition is output-led. It retains exact selected-model
semantics together with the direct identical planar-pair setup, both paths,
both phase outputs, their composition, and the fractional classification. It
stores neither implication-valued calculation contract. Checked projection
theorems reconstruct the phase calculation, classification bridge, and full
route from those realized facts.

The framework now also exposes
`NonvacuousPlanarExchangeStatisticsAt`. It requires one model to satisfy
the identical planar-pair setup, both selected paths, their two-exchange
winding relation, both phase readouts, phase composition, and fractional
classification directly. The proposition contains no implication-valued
phase-calculation or classification bridge, so a false setup cannot satisfy it
vacuously. It is the eleventh exhaustive shared claim.

The complete route also realizes a typed structural explanation. Its
constraint retains the selected system, pair, full-winding and exchange
paths, both phases, and regime. Satisfaction requires the exact selected
identical planar-pair setup, both paper-local phase calculations, phase
composition, and the separate fractional-classification bridge. The distinct
phenomenon retains only the pair, exchange phase, and regime at which the
fractional classification obtains.

## Source-Sensitive Provenance

The framework now distinguishes that common phenomenon from the original
derivation that earns it. A proof-free
`PlanarExchangeStatisticsSourceConstraint` retains the exact selected model,
a typed source token, and a paper-local relation saying that the derivation
obtains. The generic source theorem consumes that relation and the raw
applicable route directly. It does not reconstruct a route from an established
endpoint, a nonvacuous result, or the ordinary structural explanation. The
source-sensitive explanation exposes its derivation and, by
`source_structural_planar_exchange_statistics_explanation_entails_ordinary_explanation`,
forgets only that provenance while retaining the same planar route and
fractional-statistics phenomenon. It also entails the complete direct
exchange route. A finite countermodel has all phase and classification
outputs, an applicable route, and the ordinary explanation while its source
relation is false, so the endpoint cannot recover provenance.

Wilczek's token denotes the p. 958 regular-gauge exchange-symmetry argument
followed by singular-gauge boundary conditions (5)-(6). Its narrow contract
excludes the subsequent relative-angular-momentum, harmonic-well, winding-
path, and many-anyon conclusions. Arovas-Schrieffer-Wilczek's token denotes
the p. 723 adiabatic inside/outside quasihole comparison, the encircling phase
of equation (12), and the exchange half-phase at nonintegral filling. It
excludes the Hall-charge route, statistical-vector-potential reformulation,
and arbitrary-flux extension. The two derivations therefore realize the same
shared phase-composition shape without being identified with one another.

Wilczek grounds the selected calculation in charge-flux-composite quantum
mechanics and the selected planar identical-composite pair.
Arovas-Schrieffer-Wilczek grounds it in Hall-quasihole exchange statistics
and the selected separated two-quasihole configuration. These are independent
paper-local interpretations of one shared calculation shape. Each paper
proves a named adapter from its five local pair/path premises to
`SelectedSetupAt`. Grounding consumes that selected setup and primitive
theory/world representation premises, but no winding phase, exchange phase,
phase composition, fractional classification, calculation contract, route,
or established result. Route assembly reuses the same adapter.

Both adapters expose named all-claims transfer theorems. Arovas-Schrieffer-
Wilczek separately transfers its closed-cycle phase route and its two-
quasihole exchange route; Wilczek transfers the two-anyon exchange route.

The module deliberately does not define anyons, charge-flux composites, Hall
quasiholes, braid groups, singular gauges, vector potentials, multivalued
wavefunctions, Chern-Simons theory, or topological order. Wilczek's physical
flux potential and Arovas-Schrieffer-Wilczek's nondynamical statistical
potential have different physical roles and remain paper-local.

Countermodels show that:

- a planar identical-pair setup and full-winding phase do not supply an
  exchange phase;
- a calculated exchange phase does not classify itself as fractional
  statistics;
- a declared fractional classification without the exchange-phase
  calculation makes the selected phenomenon obtain but does not structurally
  explain it;
- implication-valued phase and classification bridges are vacuous when the
  physical setup is absent and cannot exhibit the direct nonvacuous result;
- a completed technical exchange route does not supply theory/model/world
  grounding;
- exact model selection without the identical planar-pair and path setup
  cannot supply grounding;
- the complete selected setup can be grounded while every phase and
  classification output is false;
- complete theory/model/world grounding does not supply the exchange route;
- declared theory and world conclusions do not reconstruct a missing
  exchange calculation;
- changing any one of the seven selected objects or nine relation families
  falsifies the direct nonvacuous exchange proposition itself; the older
  sixteen-component mutation audit separately checks exact semantics.
