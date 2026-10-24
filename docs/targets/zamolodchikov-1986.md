# Zamolodchikov 1986 c-Theorem

## Primary Source

- A. B. Zamolodchikov, *“Irreversibility” of the Flux of the
  Renormalization Group in a 2D Field Theory*, JETP Letters 43 (1986),
  730-732.
- `references/paradigm/qft/zamolodchikov-1986/` contains the original English
  journal translation and provenance record.

## Target

Parse four logical routes:

1. the correlator definitions `C(g)`, `H_i(g)`, and `G_ij(g)`, the explicit
   construction
   `c(g) = C(g) + 4 beta^i H_i - 6 beta^i beta^j G_ij`, and the
   stress-tensor/Callan-Symanzik derivation of
   `beta^i partial_i c = -12 beta^i beta^j G_ij`;
2. independently sourced positivity of `G_ij` and of the c-function itself,
   together with strict pointwise decrease away from fixed points;
3. integration along a nontrivial RG trajectory to obtain monotonic running
   and strict endpoint order;
4. equations (11)-(12), full fixed-point stationarity `partial_i c(g*) = 0`,
   and identification of fixed-point values with Virasoro central charges.

## Logical Cautions

- The positive metric, differential identity, and integration step are
  distinct inputs.
- Positivity of the coupling-space metric does not imply positivity of the
  constructed c-function; source assertion 1 must be retained separately.
- `beta(g*) = 0` and `beta^i partial_i c(g*) = 0` do not imply
  `partial_i c(g*) = 0`. Assertion 2 requires the no-linear-term expansion
  in equation (12), together with an explicit identification of its linear
  coefficient and the actual c-gradient.
- Normal coupling coordinates and fixed-point central-charge matching do
  not separately imply full fixed-point stationarity.
- The running `c` along the selected flow must be tied to the correlator
  state function of equation (9), rather than introduced as an unrelated
  scale-indexed number.
- Weak monotonicity does not by itself imply strict endpoint order.
- A running function is not definitionally a fixed-point central charge.
- Endpoint central-charge identification must use the equation (9)
  construction, vanishing beta contractions, and the fixed-point
  stress-tensor coefficient; it is not a free endpoint equality.
- The paper treats critical fixed points; no generic massive endpoint is
  silently identified with a conformal field theory.
- Stress-tensor correlators and the two-dimensional trace identity remain
  paper-local.

## Lean Semantics

`PhysicsLogic/Papers/Zamolodchikov1986.lean` represents the selected flow,
coupling states, the normalized `C(g)` coefficient, the component families
`H_i(g)` and `G_ij(g)`, explicit beta-contraction relations producing
`beta^i H_i(g)` and `beta^i beta^j G_ij(g)`, the state function constructed
by equation (9), its running-scale evaluation, directional derivative, and
endpoint central charges. Correlator evaluation, Callan-Symanzik algebra,
c-function positivity, beta-contraction vanishing, fixed-point perturbative
expansion, fixed-point stress-tensor normalization, and integration of the
differential inequality are explicit proposition-valued hypotheses.

`CorrelatorFormulaReadout` now retains the literal equations (6a)-(6c) and
(9): the normalized point `x0^2 = 1`, the relation between `x^2` and
`z * z-bar`, the factors `2 z^4`, `z^2 x^2`, and `x^4`, the selected
`TT`, `T Phi_i`, and `Phi_i Phi_j` correlator values, and the
`C + 4 beta H - 6 beta beta G` combination. The readout is tied to the
framework's exact coefficient, beta, contraction, and c-function families
before `CorrelatorCFunctionConstruction` can be used. A checked theorem
recovers equation (9) from that package, and a countermodel rejects named
coefficient functions with false printed correlator values.

`FixedPointPerturbativeFormulaReadout` separately retains equation (11)'s
zero fixed-point coordinates and normalized coupling metric, the printed
`2 epsilon_i = 2 - d_i` relation, and equation (12)'s constant, zero linear,
and `-6 epsilon_i` quadratic c-function coefficients. Its linear coefficient
is explicitly tied to the actual coupling derivative of the same selected
c-function. Lean proves that all gradient components vanish at both selected
fixed points. A source-valued positive fixed point is inhabited, while
controlled witnesses reject negative c with a positive metric, nonstationary
gradients with zero beta and zero directional derivative, central-charge
matching without stationarity, normal coordinates with a linear c term, and
a zero linear coefficient not tied to the physical c-gradient.

Together with Komargodski-Schwimmer 2011, the paper independently realizes
`Framework/RGEndpointMonotonicity.lean`. Only the repeated endpoint and
monotonicity contract is shared.

The adapter constructs an exact proof-free model retaining the selected
description, flow, fixed points, scales, running quantity, endpoint values,
regime, and all ten relation families used by the shared route. Its
context owns all ten selected values and supplies the unique shared model; a
candidate flow model cannot choose its own endpoints or quantity. Its
theory/world grounding maps the selected paper-local field-theory, fixed-point,
nontrivial-flow, and scale-order setup to `SelectedRGEndpointSetupAt`, but
consumes no stress-tensor calculation, integration step, or endpoint
conclusion. The named
`selected_flow_setup_realizes_shared_selected_rg_endpoint_setup` theorem
exposes exactly that complete shared setup before grounding.

The shared endpoint and monotonicity adapters do not reuse a cached local
setup. `shared_setup_replays_selected_flow_setup` reconstructs the
paper-local `SelectedFlowSetup` from the shared field-theory, fixed-point,
flow, nontriviality, and scale facts, then adds only the genuinely local
on-flow, beta-vanishing, and critical-CFT premises before the paper
calculations are applied.

The completed paper route also proves
`c_theorem_inputs_exhibit_nonvacuous_shared_rg_endpoint_monotonicity`.
At the selected shared model, the setup, running monotonicity, strict endpoint
order, and literal ultraviolet/infrared running and fixed-point values hold
together as direct facts. The established result stores no implication-valued
calculation; those routes are reconstructed from the direct facts. The shared
conclusion therefore cannot be witnessed only by false implication
antecedents.

The source-ordered route now also earns structural explanation before the
completed endpoint is packaged.
`c_theorem_inputs_make_shared_rg_endpoint_route_applicable` constructs the
selected raw setup, endpoint bridge, and monotonicity calculation directly,
and `c_theorem_inputs_realize_structural_rg_endpoint_monotonicity_explanation`
uses that route to explain the scoped strict endpoint decrease. The typed
`ZamolodchikovRGEndpointDerivationObtains` relation retains the correlator,
stress-tensor, positivity, integration, beta-vanishing, and fixed-point inputs.
Thus
`zamolodchikov_source_inputs_realize_source_structural_rg_endpoint_monotonicity_explanation`
preserves the two-dimensional c-theorem provenance rather than inferring it
from a common endpoint inequality.

## Acceptance

- The original paper is archived and checksum-audited.
- Equations (6a)-(6c), equation (9), equation (10), metric positivity,
  c-function positivity, equations (11)-(12), fixed-point stationarity,
  integration, and endpoint identification are separate formal steps.
- `CorrelatorFormulaReadout` retains the printed coordinate powers and
  normalized correlator values in equations (6a)-(6c), plus equation (9),
  rather than only the coefficient-family names; a finite countermodel blocks
  the name-only shortcut.
- The source map has twenty semantic claims and twenty steps: ten
  premise-free paper-local source contracts and ten exact semantic
  deductions. Route certificates establish availability only; every dependent
  coverage step reopens its declared `ClaimsHold` map.
- Positive running c consumes its own positivity contract and is independent
  of metric positivity. Full fixed-point stationarity consumes the selected
  setup and equations-(11)-(12) expansion, not merely beta contraction.
- Eight independently inhabited physical fidelity boundaries reject weaker
  name-only, sign-only, directional-derivative-only, and unconnected
  fixed-point expansion substitutes.
- The pointwise sign deductions consume the selected setup, correlator-built
  c-function, stress-tensor calculation, and metric-positivity calculation;
  the c-function input is not hidden behind the differential-route label.
- The checked endpoint theorem derives the running-value equalities from the
  correlator c-function construction, running/state-function link, vanishing
  beta contractions, and fixed-point `TT` coefficient.
- The endpoint-identification step applies the checked fixed-point calculation
  to the selected setup, and strict central-charge order is reconstructed from
  strict running order plus those endpoint equalities.
- Shared endpoint identification and running monotonicity must replay the
  supplied shared setup into the paper-local selected-flow setup; they may
  not discharge their setup implications from a cached proof.
- The strengthened final theorem retains positive running c, full
  fixed-point stationarity, strict infrared-to-ultraviolet central-charge
  order, and the separate shared RG endpoint result.
- The shared endpoint result is reconstructed from selected setup, checked
  running monotonicity, checked endpoint identification, and checked
  central-charge order rather than replaying all raw source inputs inside the
  final coverage step.
- The raw c-theorem chain independently realizes ordinary and source-sensitive
  structural explanations of the scoped endpoint decrease without consuming a
  completed shared endpoint.
- The shared result is grounded in an explicit positive local
  two-dimensional-QFT role and selected nontrivial ordered RG-flow world; the
  selected setup is required by grounding, and all fourteen shared claims
  transfer through that interpretation.
- Exact-model, converse-grounding, and direct ten-index/ten-relation mutation
  audits protect the separation between physical semantics and the technical
  route.
- Every route has primary-source anchors and semantic realization.
- Source, policy, build, formal-logic, and axiom audits pass.
