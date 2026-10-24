# RG Endpoint Monotonicity

`PhysicsLogic/Framework/RGEndpointMonotonicity.lean` is independently realized
by Zamolodchikov 1986 and Komargodski-Schwimmer 2011.

The shared route retains a nontrivial UV-to-IR flow, ordered endpoint scales,
a running quantity, a separate endpoint-identification bridge, weak
monotonicity along the flow, and strict endpoint decrease. The proof-free
model retains ten selected physical indices and all ten relation families
used by that route. Exact selected semantics equates the complete model with
the unique model induced by ten context-owned values; a candidate cannot
choose its own description, flow, endpoints, scales, quantity, values, or
regime. Merely naming the same flow and endpoints is not enough.

The strict calculation also supplies literal inequality of the selected IR
and UV values. This is separate from the abstract `strictlyLessThan`
predicate: interpreting that predicate reflexively cannot turn one selected
value into two endpoint values or make the route applicable.

The established result is output-led: it is definitionally exact selected
semantics together with model-native
`NonvacuousRGEndpointMonotonicityAt`. That direct endpoint drops equality to
the selected record and contains the actual flow setup plus
`EndpointMonotonicityOutputsAt`: running nonincrease, strict and literal
endpoint separation, and all four running and fixed-point endpoint judgments
at one model. It stores neither implication-valued calculation. A checked
theorem reconstructs both calculations and the complete route from the direct
facts.

The raw route now also projects to structural explanation without identifying
explanation with endpoint occurrence. A proof-free
`RGEndpointMonotonicityConstraint` retains the selected description, flow,
fixed points, scales, quantity, endpoint values, and regime. A distinct
`ScopedRGEndpointDecreasePhenomenon` retains only the nonincreasing running
behavior, identified endpoint values, and strict endpoint decrease. The
ordinary explanation requires the selected flow setup, endpoint bridge, and
monotonicity calculation to necessitate that phenomenon; it does not consume
an established endpoint. The source-sensitive version adds
`RGEndpointMonotonicityExplanationSourceConstraint`, whose typed
proposition-valued relation keeps the two paper routes distinct. Forgetting
source provenance entails the ordinary explanation, but not conversely.

The running quantities remain paper-local and are not identified with one
another. Zamolodchikov's `c` is a local function on two-dimensional coupling
space. Komargodski-Schwimmer's `a(mu)` is the cross-section-tail function in
equations (3.7)/(4.9). Their paper explicitly leaves gradient flow and the
relation to Cardy's sphere quantity at intermediate scales open.

Zamolodchikov's adapter also replays the shared selected-flow setup before
using its endpoint and monotonicity calculations. The shared field-theory,
fixed-point, endpoint-flow, nontriviality, and scale-order facts are rebuilt
into `SelectedFlowSetup`; the beta-vanishing, on-flow coupling-state, and
critical-CFT facts remain paper-local additions. Thus a cached local setup
cannot silently discharge the implication-valued shared stages.

The source-ordered adapters now expose the explanation distinction directly.
Zamolodchikov's typed source retains the correlator c-function construction,
running/state-function link, stress-tensor calculation, positivity,
integration, vanishing beta contractions, and fixed-point coefficient
calculation. Komargodski-Schwimmer's distinct typed source retains the
compensator construction, anomaly matching, dispersive and optical inputs,
positive cross-section integral, running-tail data, and selected scale order.
Both construct a raw shared route before invoking the generic ordinary or
source-sensitive explanation theorem.

Both adapters construct exact selected models and explicit theory/world
interpretations. Grounding requires one `SelectedRGEndpointSetupAt` witness:
exact model selection plus the valid admissible nontrivial flow, its two fixed
points, and ordered endpoint scales. It requires neither endpoint
identification, monotonicity calculation, nor strict endpoint order.
Zamolodchikov supplies that witness through
`selected_flow_setup_realizes_shared_selected_rg_endpoint_setup`, while
Komargodski-Schwimmer supplies it through
`general_flow_setup_realizes_shared_selected_rg_endpoint_setup`.
The established route realizes and transfers fourteen separate claims,
including all four endpoint-value judgments and literal endpoint-value
distinction. Converse countermodels show that
grounding does not reconstruct the technical route, and a twenty-field
mutation audit makes every retained index and relation observable. A false-
setup countermodel keeps both implication-valued contracts true while the
direct endpoint remains false. A route-shaped finite model separately proves
that changing any of the ten selected indices or ten relation families
destroys the direct endpoint itself. A converse model satisfies every direct
endpoint output but lacks the selected flow setup, and therefore cannot be
grounded or structurally explained. A completed ordinary explanation with an
everywhere-false paper-derivation relation cannot realize the source-sensitive
explanation.

Stress-tensor correlators, coupling-space positivity, dilaton anomaly
matching, dispersion relations, optical-theorem positivity, and both
paper-specific calculations remain local. Weak monotonicity alone does not
imply strict endpoint order, and a running quantity is not definitionally its
fixed-point observable. A nominal strict-order predicate on one endpoint value
does not establish strict endpoint decrease.
