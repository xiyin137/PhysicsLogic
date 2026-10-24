# Zabusky-Kruskal 1965 Formalization Target

## Primary Source

Norman J. Zabusky and Martin D. Kruskal,
*Interaction of "Solitons" in a Collisionless Plasma and the Recurrence of
Initial States*, Physical Review Letters **15** (1965), 240-243.

The archived APS version-of-record is:

`references/paradigm/classical-mechanics/zabusky-kruskal-1965/zabusky-kruskal-1965.pdf`

## Required Formal Content

`PhysicsLogic/Papers/ZabuskyKruskal1965.lean` must distinguish:

1. the Korteweg-de Vries equation from each physical medium for which it is an
   asymptotic description;
2. the isolated stationary solitary-wave calculation from the observed
   interacting pulse train;
3. the analytic amplitude-width-speed relations from their numerical
   comparison;
4. the periodic cosine initial condition and small dispersion parameter from
   the finite-difference evolution scheme;
5. exact momentum conservation from approximate numerical energy
   conservation;
6. steepening, dispersive oscillation formation, and separated pulse
   formation as successive stages;
7. pulse identity preservation outside overlap from the explicitly unclear
   close-interaction description;
8. phase focusing at the calculated recurrence time from near reconstruction
   of the initial profile;
9. first and poorer second near recurrences from exact state recurrence;
10. the expectation of very long thermalization times, possibly no
    thermalization, from a proved asymptotic exclusion.

The physical KdV setup retains the original p. 240 equation (1),
`u_t + u u_x + delta^2 u_xxx = 0`, as an equation on the selected real
continuum field. Its temporal and first, second, and third spatial derivatives
are actual Lean derivatives with explicit differentiability assumptions, and
the dispersion parameter is positive. The numerical protocol separately
retains p. 241 equation (5), `u(x,0) = cos(pi x)`, the period-two spatial
evolution, and the source's `delta = 0.022`. The source graph makes the
printed evolution equation a dependency of the isolated-pulse formulas and
the initial profile a dependency of the validated numerical run.

## Shared-Framework Test

Fermi-Pasta-Ulam 1955 and Zabusky-Kruskal 1965 independently require a
validated finite numerical evolution followed by a paper-local calculation
of return to a declared observable neighborhood. The shared component may
include only that inference.
The adapter explicitly constructs `NearReturnRouteApplicableAt` from the
physical KdV setup, executed protocol, validation and reliability bridges,
and phase-focusing recurrence result before deriving
`EstablishedValidatedNumericalNearReturnAt`. This keeps vacuous bridge
implications from counting as numerical near-return evidence. The established
result must directly retain exact selected semantics, physical setup,
executed protocol, passing checks, criterion-indexed reliability, evolution
to the selected recurrence profile, and waveform-neighborhood return.
Projections reconstruct the validation and profile-return calculations,
complete route, existential recurrence, and flattened compatibility result.
The finite near-return calculation retains its six selected values, including
the waveform-neighborhood criterion, and all nine route-used relation
families, and is grounded separately in the
finite-difference KdV theory and represented periodic KdV system. The
grounding itself requires only exact selected-model semantics, physical KdV
setup, and positive recurrence time. It does not assume protocol execution,
validation, reliability, evolution, profile-neighborhood return, selected
result, or established near return. Once separately established, those claims
pass through its transfer bridges, while exact recurrence and long-time
thermalization remain outside the shared semantics. The recurrence theorem
must construct the context around its existentially selected final state and
establish the direct result for that same model, without choosing an
unrecorded witness. `periodic_kdv_regime_realizes_selected_near_return_setup`
certifies the paper-local pre-calculation grounding boundary. That state must
support a named theory/world transfer certificate
for all ten shared near-return claims, including exact selected semantics and
the selected waveform-neighborhood criterion. For each such witness, the
adapter constructs a fresh context owning the KdV system, run, final state,
and waveform-neighborhood criterion; initial profile and recurrence time are
derived from the run. The model is the context's unique `selectedModel`.
For that same witness, the adapter must also expose
`recurrence_route_exhibits_nonvacuous_shared_validated_near_return`. The
direct proposition requires physical KdV setup, executed protocol, passing
checks, reliability for `profileNear`, evolution to the selected recurrence
profile, and membership in that same neighborhood at one model. The shared
finite audit must reject every mutation of the six selected values and nine
route-used relations.

The validated recurrence route now realizes two explanation levels. Given a
paper-local `NearRecurrenceResult`,
`recurrence_inputs_realize_structural_validated_numerical_near_return_explanation`
constructs a fresh witness-indexed context and explains the selected
positive-time waveform-neighborhood return. The stronger
`soliton_focusing_source_inputs_realize_source_structural_validated_near_return_explanation`
does not accept that packaged result. It reconstructs validation, the isolated
pulse, train identification, interaction, phase focusing, and near recurrence
in source order from the thirteen raw inputs on PRL pp. 240-243, realizes
`ZabuskyKruskalValidatedNearReturnDerivation.periodicKdVValidationSolitonFocusingAndWaveformReconstruction`,
and only then invokes the generic source theorem. It cannot use an established
near-return endpoint, the ordinary explanation, exact recurrence, or the
long-time thermalization expectation as a shortcut.

`periodic_kdv_soliton_focusing_and_imperfect_waveform_realize_source_sensitive_near_return`
now fixes the actual state at the reported recurrence time as the same
selected value in both the validated-prediction and near-return models. Its
additional source-local handoff retains printed KdV equation (1), the
period-two cosine initial condition, isolated-pulse profile/width/speed
equations (2)-(4), delta = 0.022, the stable rectangular difference scheme,
exact momentum conservation, only five-significant-figure energy
conservation, first-seven-pulse width and velocity comparisons, unresolved
nonlinear collisions, phase focusing, and actual waveform near return. The
second return remains worse; exact multisoliton dynamics, exact full-state
recurrence, asymptotic thermalization exclusion, and full published
computational details remain formally unestablished. No FPU fixed-endpoint
chain, first-mode-energy criterion, or one-percent linear-control assumption
is substituted for this argument.

Together with Creutz 1980, the two papers also realize the lower-level
`Framework/ValidatedNumericalPrediction.lean` interface. For
Zabusky-Kruskal, the selected observable is waveform-profile nearness and the
reported value is the evolved profile at recurrence time. The initial KdV
profile remains an input to the evolution and comparison. Validation checks,
their reliability interpretation, the evolution calculation, and the
prediction bridge remain separate. The paper theorem must pass the named
near-return applicability route through the checked route-to-route
realization, and the resulting established numerical prediction must retain
the exact generic setup and direct selected-state outputs, from which the
calculations, interpretation bridges, and complete route are reconstructed.
The adapter must define a paper-named calculation model indexed by the
existentially selected recurrence state and prove that it retains the selected
system, run, run-scoped regime, initial profile, output state, and all nine shared
semantic relations exactly. The regime index is now the selected finite-
difference run itself, rather than `Unit`; validity, profile selection,
checks, reliability, and recurrence output remain scoped to that run. A
paper-local interpretation must ground the
finite calculation model
in the finite-difference KdV theory and represented periodic KdV system using
only the physical KdV setup and exact model semantics. It does not assume the
protocol, evolved recurrence profile, profile neighborhood, selected result,
or established prediction. Since the near-return result existentially retains
the evolved recurrence state, the grounded prediction theorem may retain that
reported state existentially but must preserve the complete numerical and
theory/world routes. The selected
near-return witness must pass through the shared lower-level witness bridge,
and every grounded selected value must support a named theory/world transfer
certificate for all thirteen numerical-prediction claims.

The lower adapter must additionally expose the raw generic
`RouteApplicableAt` refinement before establishment, reuse
`ZabuskyKruskalValidatedNearReturnDerivation` as the typed source contract,
and derive
`DirectSourceStructuralValidatedNumericalPredictionExplanationAt` from the
source relation plus that raw route. The source-sensitive lower explanation
cannot consume the established near-return or prediction endpoints, the
ordinary near-return explanation, exact recurrence, or the qualified
long-time thermalization expectation.

For that same existentially calculated value, the output-led established
prediction must derive the direct nonvacuous
numerical-prediction proposition. The theorem may not choose a different witness. Its source scope
is the periodic cosine calculation and reconstructed recurrence on p. 241
together with the momentum and energy validation checks on p. 243.
The corresponding lower numerical context is also witness-indexed and owns
all five indices, so no arbitrary candidate can select a different recurrence
state by reflecting its own fields.

The existentially retained recurrence witness also realizes
`Paradigm/ComputationalEvidence.ScopedComputationalEvidenceAt` through the
validated-numerical-prediction adapter. The evidence remains indexed by the
periodic KdV model, executed run, selected evolved profile, relevant
conservation checks, near-return claim, and finite numerical regime. It does
not establish exact state recurrence or long-time nonthermalization, and its
proof-free context contains no certification or regime-transfer relation.

The validated near-return adapter retains `profileNear` itself as the selected
waveform-neighborhood criterion. Numerical reliability is indexed by that
same criterion before it can support recurrence; reliability for trajectory
tracking alone cannot be substituted for waveform reconstruction.

The paper-local source map treats the isolated-pulse calculation,
interpretation bridges, numerical validation, reliability bridge, formation
and interaction calculations, recurrence bridge, positive-time fact,
thermalization interpretation, and scope assessment as independent
proposition-valued source contracts. Only substantive result steps compose
them: each reconstructs its exact setup, predecessor result, calculation, and
bridge atoms from `ClaimsHold` before applying the paper-local theorem. Route
certificates establish availability only and are not mined for pulse,
formation, interaction, or recurrence witnesses. Each dependent route theorem
accepts the exact transitive `routedArgument.routeDependencyIds` bundle
computed from the source graph. The raw
`all_routes_are_semantically_realizable` theorem builds all five routes from
sixteen source inputs in dependency order;
`route_semantic_realization_is_exhaustive` remains only an alias.

Together with Korteweg and de Vries 1895, the isolated-pulse route now also
realizes `Framework/SolitaryTravelingWave.lean`. The shared component retains
only the valid nonlinear dispersive equation, stationary moving frame,
stationary reduced equation, localized background condition, calculated
pulse profile with selected amplitude and width, separate amplitude-width
and amplitude-speed relations tied to the selected frame and background,
nonzero `u0 - u_infinity` pulse-background contrast, and shape-preserving
solitary-wave interpretation.

The exact KdV equation, physical media, periodic numerical domain, interacting
soliton train, numerical profile comparison, nonlinear overlap, phase
focusing, recurrence, equipartition, mixing, and thermalization remain
paper-local. The shared layer deliberately uses "solitary traveling wave,"
not the later interaction-based term "soliton."

The adapter must construct a named shared model directly from the isolated
pulse context, prove exact retention of all eleven selected indices and eleven
relation families, construct the direct established result from the isolated
calculation and interpretation, and independently construct shared route
applicability from the raw setup, calculation, and interpretation without
consuming that inhabited result.

Those raw inputs additionally realize
`DirectSourceSolitaryWaveDerivationalReductionAt` with the typed stationary-
substitution and isolated-pulse derivation. The common pulse profile does not
identify this selected-KdV route with Korteweg-de Vries's preceding
hydrodynamic derivation of the wave equation.

The same isolated-pulse inputs must realize the typed structural explanation
of the nontrivial, amplitude-indexed shape-preserving pulse. This projection
uses the stationary substitution, profile, contrast, width and speed
relations, and interpretation on PRL p. 240. It must not consume the later
collision, pulse-train, recurrence, or thermalization routes.

The ordinary structural projection is now constructed directly from those raw
isolated-pulse inputs, without accepting an established pulse or
derivational-reduction wrapper. The typed
`.stationarySubstitutionAndIsolatedPulseCalculation` source separately
reconstructs the same route and realizes
`DirectSourceStructuralSolitaryTravelingWaveExplanationAt`. Erasing that
source token yields the ordinary explanation, but a shared pulse endpoint does
not identify the 1965 selected-KdV calculation with the 1895 hydrodynamic one.

The contrast proposition is a calculated output of the isolated profile,
not part of the setup. It prevents the asymptotic background itself from
qualifying as the selected pulse.

Its theory/model/world grounding uses only the physical KdV and isolated
stationary-pulse setup on PRL p. 240. The reduced equation, localized profile,
width and speed relations, and solitary-wave interpretation remain downstream
technical inputs.

## Acceptance Criteria

- Every main route terminates in a substantive Lean theorem.
- Every source-map route has a compile-checked semantic realization theorem.
- Numerical evolution and analytic solitary-wave calculations remain
  explicit theorem parameters.
- Independent source contracts enter without pretending that predecessor
  certificates derive them; result steps recover exact `ClaimsHold` premises
  before composing isolated pulses, validated runs, soliton formation,
  interaction, recurrence, thermalization, or the qualified conclusion.
- The source map proves both the immediate route graph and exact transitive
  dependency closure. Dependent routes consume only computed
  `routeDependencyIds` bundles, while exhaustive coverage begins from raw
  source inputs rather than completed route certificates.
- Near reconstruction is represented by a paper-local profile neighborhood.
- `recurrence_route_establishes_waveform_return_criterion` proves that each
  established witness uses the waveform-profile criterion rather than the
  trajectory observable used in the focusing calculation.
- `recurrence_route_exhibits_nonvacuous_shared_validated_near_return` retains
  the same existentially calculated profile while proving the complete direct
  near-return proposition at one selected model.
- The ordinary structural explanation retains that selected waveform-return
  witness, while the source-sensitive theorem reconstructs every validated
  KdV/soliton-focusing stage from its raw paper input and exposes the distinct
  source token without accepting a packaged recurrence result.
- `validated_numerical_prediction_selects_waveform_criterion` proves that the
  lower validated-prediction model retains waveform-profile nearness as its
  selected observable rather than substituting the initial profile.
- The grounded numerical-prediction theorem retains an explicit evolved
  recurrence profile together with theory/model and model/world bridges.
- `recurrence_route_realizes_scoped_computational_evidence` retains that same
  witness while exposing only scoped computational support.
- `zk_near_return_model_inputs_establish_theory_model_grounding` establishes
  the near-return interpretation from the physical KdV setup and positive
  recurrence time alone.
- `zk_numerical_model_inputs_establish_theory_model_grounding` establishes
  the periodic-system interpretation before numerical validation or the
  recurrence calculation.
- Soliton identification requires both the isolated-profile calculation and
  the observed width-and-speed comparison.
- The shared solitary-wave adapter proves exact model retention, uses the
  paper-local calculation and interpretation to build the direct output-led
  shared result, and separately derives the implication-valued route directly
  from those raw inputs before realizing source-sensitive reduction and
  ordinary/source-sensitive structural explanation.
- `isolated_pulse_has_nonzero_background_contrast` exposes the paper-local
  nonzero `u0 - u_infinity` output from the direct established shared result.
- `zk_solitary_wave_model_inputs_establish_theory_model_grounding` establishes
  model use and representation without assuming the isolated-pulse
  calculation or completed shared route.
- Close-interaction uncertainty and deferred numerical details remain visible.
- Thermalization remains a qualified expectation, not a theorem.
- Countermodels separate isolated profiles from interacting solitons,
  momentum conservation from exact energy conservation, near recurrence from
  exact recurrence, and numerical recurrence from asymptotic
  nonthermalization.
- Additional source-equation countermodels separate inviscid nonlinear
  steepening and linear dispersion from the actual combined KdV balance, and
  distinguish a period-two unit-amplitude wave with reversed cosine phase
  from the original selected initial profile.
- The six directional paper-local countermodels are value-bearing: an
  isolated pulse with positive dispersion, peak contrast three, and width one
  withholds equations (2)-(4), while the calculated witness retains width
  two and speed one. The eight-pulse train satisfies separate percent-level
  width and one-fifth speed comparisons but leaves close interaction
  unresolved; exact momentum
  coexists with energy drift `1/100000`, first-profile residual `1/100` and
  poorer second residual `2/100` withhold exact state recurrence, and finite
  recurrence does not exclude later equipartition. No proposition-pair or
  pulse/status truth table replaces these Zabusky-Kruskal distinctions.
- The active formalization contains no `sorry`, `admit`, or custom axiom.
- All source, policy, build, formal-logic, and axiom audits pass.
