# Komargodski-Schwimmer 2011 a-Theorem

## Primary Source

- Z. Komargodski and A. Schwimmer, *On Renormalization Group Flows in Four
  Dimensions*, arXiv:1107.3987v1 (2011).
- `references/komargodski-schwimmer-2011/` contains the original v1 PDF,
  author TeX source bundle, extracted TeX, and provenance record.

## Target

Parse the independent moduli-space and relevant-deformation routes through:

1. the compensating dilaton construction and anomaly matching;
2. the low-energy four-dilaton amplitude;
3. analyticity, dispersion, and optical-theorem conversion;
4. positivity of the weighted cross-section integral;
5. strict `a_IR < a_UV` and the monotone interpolating function;
6. the free massive scalar check and stated open questions.

## Logical Cautions

- Anomaly matching, amplitude expansion, contour calculation, optical theorem,
  and integral positivity are distinct hypotheses.
- The spectator-dilaton construction is not exported as generic RG semantics.
- The running `a(mu)` is not identified with Cardy's sphere quantity at
  intermediate scales. The local effective-action construction, global
  sphere-trace construction, fixed-point agreement, and selected
  intermediate-scale equality are distinct propositions.
- Gradient flow, a correlator-only proof, and odd-dimensional analogues remain
  open where the paper leaves them open.
- The section 2 effective-action outputs, section 3/4 unitarity and contour
  contracts, positivity calculations, spectral-tail calculations, and the
  Appendix B loop data are independent source hypotheses until a checked
  step consumes their exact premise map.

## Lean Semantics

`PhysicsLogic/Papers/KomargodskiSchwimmer2011.lean` keeps all four-dimensional
dilaton and anomaly data paper-local. Its established general-flow theorem
adapts to `Framework/RGEndpointMonotonicity.lean`, independently of the
two-dimensional stress-tensor route in Zamolodchikov 1986.

`SourceMap.lean` now records five routes, sixty-six claims, and sixty-six
sourced steps. It separates the moduli and general-flow unitarity,
nontriviality, dispersive, optical-conversion, integral-positivity, and
spectral-tail contracts from the outputs they justify. Coverage treats route
certificates only as dependency availability: every nonempty-premise step
reopens its exact `ClaimsHold` map before applying a paper-local theorem.
The low-energy, moduli endpoint, moduli monotonicity, and free-scalar endpoint
atoms retain their physical setup propositions, so those conclusions cannot
be certified by a renamed but setup-free calculation.

The section 5 Cardy question is no longer an opaque open-question flag.
`selectedIntermediateScale`, `runningAConstruction`,
`cardySphereTraceQuantity`, and `cardySphereTraceConstruction` retain the
paper's local-versus-global comparison. `CardySphereTraceAgreesAtFixedPoints`
records the shared UV/IR values, while
`CardyIntermediateScaleIdentificationAt` names the unresolved equality at the
selected intermediate scale. The open marker is indexed by that exact
proposition, and
`cardy_intermediate_scale_question_retains_typed_comparison` exposes the
whole boundary. A finite countermodel proves that endpoint agreement alone
does not supply intermediate-scale identification.

Its separate forward-positivity adapter assigns the selected forward channel,
dilaton amplitude, anomaly difference, total cross section, and regime to the
shared context and uses that context's unique exact model. Grounding requires
the compensator construction, unitarity, nontriviality, exact selected
semantics, and the low-energy theorem that identifies the selected amplitude
coefficient. Analyticity, contour closure, the optical theorem, cross-section
strictness, integral positivity, and coefficient positivity enter only the
separately checked technical result.

`dilaton_low_energy_theorem_realizes_shared_forward_setup` and
`shared_forward_setup_replays_dilaton_low_energy` prove both directions of the
setup boundary. The direct shared result then uses the paper-local low-energy
theorem to build the sum rule; the spectral positivity branch remains
independent.

The original author TeX v1 lines 763-809 and 825-873 adapter constructs the
shared applicable route directly from the low-energy theorem, dispersive
assumptions, optical theorem, nontrivial cross section, contour conversion,
and integral positivity. The selected forward
dilaton amplitude, anomaly-difference coefficient, total cross section,
dispersion sum rule, strict positive integral, and positive coefficient then
hold together at one shared model; the convergence qualification remains a
paper-local hypothesis.

The stronger source-sensitive theorem
`compensator_dilaton_inputs_realize_source_structural_forward_coefficient_positivity`
starts earlier. Its typed derivation requires
`GeneralCompensatorConstruction` and `DilatonLowEnergyData`, derives
`DilatonLowEnergyTheorem` from the raw anomaly/effective-action data, and only
then enters the shared dispersive route. It neither consumes the `a`-theorem
nor a terminal shared positivity result.

The RG endpoint adapter likewise constructs an exact model retaining all ten
selected indices and ten route-used relations. Here the running quantity is
the paper's dispersive cross-section-tail `a(mu)`, not a generic local
four-dimensional anomaly function. The context fixes the original matter
flow, UV and IR CFT endpoints and scales, Euler-anomaly quantity and endpoint
values, and unit regime before constructing its unique model. Grounding uses
the compensator, unitarity, nontriviality, and explicit UV-above-IR scale order
to realize the selected shared flow setup, without presupposing the dispersion
calculation or endpoint theorem. The named
`general_flow_setup_realizes_shared_selected_rg_endpoint_setup` theorem
exposes exactly that setup before grounding.

Both `general_flow_conclusion_exhibits_nonvacuous_shared_rg_endpoint_monotonicity`
and
`general_unitary_rg_flow_exhibits_nonvacuous_shared_rg_endpoint_monotonicity`
then expose the direct selected-model result. The compensated setup, endpoint
outputs, running monotonicity, strict endpoint order, and literal ultraviolet
and infrared running and fixed-point values coexist at one model. The direct
result stores no implication-valued bridge or calculation; the shared layer
reconstructs them from these outputs.

The full raw four-dimensional route now also realizes structural explanation.
`general_unitary_rg_flow_makes_shared_rg_endpoint_route_applicable` derives
the shared raw setup, endpoint bridge, and monotonicity calculation from the
compensator, anomaly-matching, dispersive, optical, positivity, running-tail,
and scale-order inputs.
`general_unitary_rg_flow_realizes_structural_rg_endpoint_monotonicity_explanation`
therefore explains the scoped endpoint decrease without consuming the
established endpoint. The typed
`KomargodskiSchwimmerRGEndpointDerivationObtains` relation retains that raw
four-dimensional chain, and
`general_unitary_rg_flow_source_inputs_realize_source_structural_rg_endpoint_monotonicity_explanation`
keeps its provenance distinct from Zamolodchikov's stress-tensor route.

## Original Weyl compensation, spectral tails, and scalar loop

The low-energy source witness performs a nontrivial Weyl rescaling by `2`:
`g=1 -> g'=4`, `tau=0 -> tau'=log(2)`, and
`Omega=1 -> Omega'=1/2`, leaving `ghat=Omega^2 g=1` unchanged. It has
`(a_UV,a_IR)=(3,1)` and `(c_UV,c_IR)=(5,7)`: the Euler contribution is `2`
while the invariant, Weyl, and scheme-contact contributions vanish on shell.
For `f=2` and `(s,t,u)=(1,0,-1)`, both the full and forward amplitudes are
`1/4`.

The independently inhabited compensator hierarchy has `M=1`, `f=100`,
`p^2=100`, `Lambda_UV^2=10000`, and `Omega=1`. Its bare and induced vacuum
energies `-3` and `3` cancel only through a separate tuning; operatorial
anomaly removal and weak spectator decoupling are not inferred from the unit
compensator expectation alone.

The positive dispersive witness has `s=2`, `sigma(s)=1`, `Im A(s)=2`,
matching weighted integrands `1/4`, and total weighted integral `pi/8`.
With `f=2`, the exact source sum rule gives
`a_UV-a_IR=(f^4/pi)(pi/8)=2`. Analyticity, crossing, high-energy contour
closure, convergence, and a strictly positive channel remain independent.

The source running tails are `0`, `pi/16`, and `pi/8`; their running anomaly
values are respectively `3`, `2`, and `1`. The intermediate Cardy quantity
is independently `7`, and the gradient-flow claim remains unproved.

The Appendix B witness has `M=1`, `M^2 Omega^2`,
`J=phi^2/2-phi`, two-source loop coefficient `pi^2/60`,
`J box^2 J` coefficient `pi^2/[60(2 pi)^4]`, four-derivative coefficient
`1/(2880 pi^2)`, pair threshold `4`, and anomaly difference
`a_UV-a_IR=1/(5760 pi^2)`. The final free-scalar conclusion now retains the
actual one-loop coefficient package and endpoint anomaly read-off.

Twenty-eight inhabited Komargodski-Schwimmer a-theorem boundaries separate
Weyl covariance, anomaly matching, on-shell elimination, amplitude
normalization, spectator and momentum hierarchies, vacuum tuning, optical
positivity, analytic assumptions, integrated sum rules, nested running
tails, Cardy's intermediate quantity, gradient flow, and all independent
Appendix B loop/threshold inputs.

## Acceptance

- Original v1 PDF and TeX source are archived and checksum-audited.
- The dispersive chain terminates in checked `a`-theorem and running-function
  theorems.
- The shared adapter retains the full paper-local route.
- The RG endpoint adapter has an explicit compensated unitary matter-flow
  theory role, represented nontrivial ordered flow, setup-bounded grounding,
  and exhaustive fourteen-claim transfer certificate.
- The full raw RG route independently realizes ordinary and source-sensitive
  structural explanations of the scoped endpoint decrease; the common
  inequality does not reconstruct the compensator/dilaton provenance.
- The RG endpoint model passes exact-retention, direct ten-index/ten-relation
  mutation, and both grounding/technical-route independence audits.
- The forward-positivity adapter has an explicit compensated RG-flow theory
  role, represented dilaton-scattering world, and exhaustive grounded
  transfer certificate.
- The forward-positivity model retains all five selected indices and fourteen
  relation families exactly. Grounding contains the low-energy coefficient
  setup but no dispersive, spectral, integral, or sign output.
- The shared and paper-local forward setups are mutually recoverable, while
  the route-first adapter produces the sum rule before the direct endpoint.
- The source-sensitive explanation retains the compensator, anomaly-matching,
  dilaton-amplitude, contour, and optical-theorem derivation; ordinary
  positivity with matching outputs cannot recover that provenance.
- Shared countermodels enforce route/grounding independence. Five index
  mutations and fourteen relation-family mutations each fail the original
  context's exact selected semantics.
- The direct shared positivity certificate is anchored to author TeX v1 lines
  863-873; a false-forward-setup countermodel blocks vacuous calculation
  contracts, and the inhabited finite witness fails under all five selected-
  index and fourteen relation-family direct mutations.
- Every source route has a semantic realization certificate, and
  `all_routes_are_semantically_realizable` rebuilds the complete route list
  from raw source inputs.
- Every dependent source step consumes exactly its declared semantic inputs;
  the moduli low-energy dependency is not mined from a route certificate.
- Source, policy, build, formal-logic, and axiom audits pass.
- The Cardy open obligation retains its selected intermediate scale, local
  dispersive quantity, global sphere quantity, endpoint agreement, and exact
  unresolved comparison; endpoint agreement has a checked finite
  countermodel against intermediate identification.
