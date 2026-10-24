# Transverse Meissner Screening

`PhysicsLogic/Framework/TransverseMeissnerScreening.lean` is shared by BCS
1957 and Nambu 1960.

## Actual Spatial Response

`SpatialCurrentResponse` represents `q` in `Real^3`, a complex Fourier
amplitude `A`, and a complex `3 x 3` response matrix `K`. It computes
`J=K A`. The vector equation `K q=0` is equivalent to invariance under
`A -> A + chi q`, with the Fourier factor `i` absorbed into arbitrary complex
`chi`. A scalar `q.K.q=0` is insufficient, even for a Hermitian matrix.
This external-field property is not the separate equivalence of vacuum
representatives used by Nambu's gauge-phase route.

`RadialFamily` fixes a nonzero direction and probe and varies a positive
scale `r`. The direction need not have unit norm. Its nonvacuous London
result requires transversality, positive stiffness, and the actual limit
`K(r) A -> -stiffness A` as `r -> 0+`. It does not substitute `K(0)`,
assert isotropy from one probe, or solve a magnetic boundary-value problem.
Both papers have positive conclusion witnesses for this shared component.

BCS's total family is the paramagnetic kernel minus `ne^2/(mc)` times the
identity. The paramagnetic limit and `Lambda=m/(ne^2)` derive the opposing
coefficient `1/(Lambda_T c)`. Its (5.25) formula uses an actual differentiable
gap curve at `beta=1/(k_B T)`, calibrated to the represented
temperature-dependent gap, not the zero-temperature gap.

Nambu keeps four finite, consistently interpreted tensor contributions:
contact, vertex, c-number, and static polarization. Equation (5.9) concerns
only contact plus vertex. Separate c-number Ward cancellation and vanishing
static polarization are required before the total gauge conclusion follows.
The raw calculation contract does not also assume that conclusion.
Transverse retention means a positive London limit plus an eventual relative
order in weak coupling against a renormalized reference. It is neither exact
equality nor a known error bound at a selected finite coupling.

The eleven paper controls distinguish these claims using actual matrices,
gap curves, derivatives, and limits. The independent consumer uses an
anisotropic tensor and non-axis-aligned wavevector. None of these controls
constructs a microscopic superconductor. In particular, the finite tensor
outputs are calculation hypotheses: they do not resolve the divergent-loop
and momentum-shift ambiguity that Nambu explicitly notes beside (5.9)-(5.10).

## Shared Screening Route

The proof-free model retains six selected physical objects: description,
system, response, current, field, and regime. The context owns the exact value
of each object, and `selectedModel` generates the unique model from them. It
also retains exactly the six semantic families used by the route: validity,
static transverse-field selection, linear-response setup, induced-current
calculation, long-wavelength opposition to the field, and bulk field
exclusion. Each paper adapter binds the context-owned values to its own
physical objects, and a named certificate proves equality to that exact model.

The formal route separates:

1. exact selected-model semantics and a valid static transverse
   linear-response setup;
2. a paper-local calculation producing both the induced current and its
   long-wavelength sign;
3. a distinct bridge from the opposing current to bulk field exclusion;
4. route applicability from the established screening conclusion;
5. technical establishment from theory/model/world grounding.

BCS realizes the calculation through paramagnetic and diamagnetic response.
Nambu realizes it after collective vertex corrections remove the
longitudinal defect while retaining the transverse response. Both adapters
construct named exact models, consume their retention certificates before
applicability, and transfer all thirteen shared claims to their selected
electrodynamic theories and represented superconductors.

The induced-current adapters also replay the model-native shared setup rather
than accepting it and running a cached paper-local antecedent. BCS rebuilds
its `MeissnerSetup` from shared validity, linear-response, and
current-decomposition facts together with its paper-local coherence factor.
Nambu rebuilds its `GaugeInvariantMeissnerSetup` from the shared Ward-result,
bare-longitudinal-defect, collective-state, linear-field, and transverse-field
facts together with its paper-local Ward-vertex setup. The static transverse
field remains an independent shared route premise; neither adapter pretends
that it alone performs the current calculation.

The model-native
`NonvacuousTransverseMeissnerScreeningAt` endpoint now requires an actual
valid static transverse setup and the calculated current, long-wavelength
opposition, and bulk exclusion together on one model. It stores neither the
implication-valued current calculation nor the field-exclusion bridge.
`EstablishedTransverseMeissnerScreeningAt` is exact selected semantics plus
that direct endpoint. Checked theorems reconstruct both contracts and the
complete route from the direct outputs. BCS and Nambu each expose their
direct-response route to that stronger proposition.
Their source-order gap-supported adapters instead expose the still stronger
`NonvacuousGapSupportedTransverseMeissnerScreeningAt` proposition. It keeps
the direct nonvacuous self-consistent gap child, the exact established gap
route, the paper-local admissibility bridge, the selected response setup, and
the direct screening endpoint together, rather than remembering the gap only
in a theorem's ancestry.

The same repeated route now realizes a typed mechanistic explanation. A
`TransverseScreeningCurrentComponent` retains the selected system, current,
and field; an `InducedOpposingCurrentActivity` retains the calculated response;
and a `StaticTransverseScreeningOrganization` retains the valid static
linear-response setup. Their organized activity produces and predicts the
selected `BulkFieldExclusionPhenomenon`. The theorem
`applicable_route_realizes_mechanistic_transverse_meissner_screening_explanation`
executes the current calculation and field-exclusion bridge directly. BCS and
Nambu expose this explanation from their full source inputs before any shared
established endpoint is available. The gap, BCS coherence factors, and Nambu
Ward/collective correction remain upstream or paper-local rather than being
identified with the generic mechanism.

## Source-Sensitive Mechanistic Explanation

The ordinary mechanism deliberately forgets how a paper obtained its current
response. The source-sensitive companion pairs the same calculated activity
with a typed derivation and a proposition-valued realization relation. It does
not add the derivation to the shared meaning of transverse screening.

BCS realizes
`coherenceFactorParamagneticDiamagneticLongWavelengthResponse` from its
zero-temperature gap route, case-II coherence-factor calculation,
paramagnetic-plus-diamagnetic current calculation, and field-expulsion
bridge. Nambu realizes the distinct
`anomalousGapWardVertexCollectiveCancellationAndRetainedTransverseResponse`
token. Its source relation contains the anomalous self-energy route, matched
Ward vertex, failure of the bare longitudinal response, gauge-phase family,
homogeneous zero-momentum pair calculation, and a separate bridge placing
that derived pair state in the longitudinal Meissner correction. Only then
does the corrected calculation cancel the pure-gauge longitudinal response
while retaining the essentially unchanged transverse BCS response.

`nambu_source_derivation_establishes_zero_momentum_pair_result` therefore
derives the collective pair result rather than accepting a named collective
state as provenance, and
`nambu_source_derivation_exposes_collective_meissner_intermediate` applies the
separate paper-local bridge. This preserves the distinction between existence
of a collective mode and its participation in the response calculation.

Every source-sensitive explanation exposes its derivation relation and
entails the ordinary mechanistic explanation. The converse is false: the
finite countermodel completes screening and its ordinary explanation while
assigning a false independent source relation. Thus a common field-exclusion
endpoint cannot identify BCS's direct electromagnetic derivation with
Nambu's gauge-restoration argument.

The optional upstream composition receives a complete established
self-consistent-gap route only through a paper-local admissibility
proposition. BCS uses the selected excitation and gapped spectrum in its
coherence-factor calculation. Nambu uses the nonperturbative anomalous
solution in the conserving Ward-vertex construction. A gap alone supplies
neither current response nor screening. A finite witness now realizes the
complete composed endpoint, while a separate countermodel realizes generic
screening without a nonvacuous gap and proves that this does not count as
gap-supported screening.

## Source-Sensitive Gap-To-Screening Composition

`SourceSensitiveGapSupportedTransverseMeissnerScreeningAt` strengthens the
ordinary gap-supported endpoint without changing the gap-agnostic shared
screening definition. It retains the complete physical composition and also
requires three independently realized derivations: the selected
self-consistent quasiparticle gap, the electromagnetic screening mechanism,
and their paper-local joining calculation. The selected handoff keeps the
actual nontrivial solution, finite gap, selected excitation and spectrum,
gap-to-response admissibility, induced current, opposing sign, and bulk field
exclusion. Separate checked projections recover each source derivation.

BCS realizes the joining source with its equations (2.40), (2.50), and
(2.49), the selected case-II coherence factor, the full equations
(5.22)-(5.29) current/London package, Pippard nonlocality, penetration depth,
and the independent field-expulsion bridge. Nambu instead realizes the
anomalous nonperturbative gap and equation (2.15), the gauge-phase family
(2.20), noncommutative matrix Ward identity (4.4b), explicitly defective bare
longitudinal response, Coulomb-omitted zero-energy pair, collective
contact-plus-vertex longitudinal cancellation (5.9), qualified transverse response, and
gauge-restored screening. The neutral collective mode is not silently
identified with the later Coulomb-shifted plasma branch.

An inhabited countermodel keeps the BCS and Nambu gap values distinct,
distinguishes a quasiparticle from the Nambu collective mode, retains the
opposing rather than aligned current and applied rather than residual field,
and realizes completed physical composition plus both child source
explanations. Setting the third joining-source proposition to false still
prevents the source-sensitive composed endpoint. Neither the common physical
outputs nor the two child histories can manufacture their connecting
calculation.

Countermodels separate current calculation from sign, sign from field
exclusion, technical completion from grounding, and grounding or declared
physical claims from route reconstruction. A twelve-component mutation audit
directly rejects exact selected semantics after changing any one of the six
indices or six relation families. A separate countermodel shows that the
calculation and bridge may both hold vacuously when setup is absent while the
new direct endpoint remains false, and that absent setup cannot ground. A
second model realizes every direct screening output at a non-selected
description and still cannot ground. A different model grounds the selected
transverse setup while retaining no current, screening sign, field exclusion,
or complete route. `field_exclusion_without_induced_opposing_current_is_not_mechanistic_explanation`
additionally keeps bulk exclusion true while deleting the induced and opposing
current activity, proving that the terminal phenomenon does not explain
itself. The stronger
`completed_screening_and_ordinary_mechanism_without_source_derivation_have_no_source_mechanistic_explanation`
countermodel keeps even the complete ordinary route while falsifying source
provenance.

Theory/model/world grounding therefore stops at the physical setup boundary.
BCS supplies its `MeissnerSetup`; Nambu supplies its
`GaugeInvariantMeissnerSetup`. Neither grounding theorem consumes the
electromagnetic or Ward-response calculation, field-exclusion bridge,
established result, or gap-supported composition.

## Source-Valued BCS And Nambu Witnesses

The narrow generic route is accompanied by separate source-valued readouts.
They retain the detailed physics of each original derivation without turning
BCS coherence factors, a Nambu Ward vertex, or a Coulomb plasma into
prerequisites for every possible transverse-screening argument.

The BCS readout checks the actual section-V equations: the paramagnetic
current (5.22), gap-derivative London constant (5.25), diamagnetic and total
currents (5.26), zero-temperature and critical-temperature endpoints
(5.27), and the gapless normal-state cancellation (5.28)-(5.29). It requires
case-II coherence, a nonzero transverse probe, separate current terms, a
nonlocal Pippard kernel, a controlled penetration scale, and an independent
field-expulsion bridge. A separate zero-gap normal-metal model has zero total
current and does not realize the nonvacuous screening proposition. The 1957
argument does not establish longitudinal gauge restoration, complete
transport theory, or strong-coupling exactness.

The Nambu readout checks a genuine noncommuting two-by-two matrix identity:

```text
Gamma = L(final) * tau_3 - tau_3 * L(initial).
```

Its Ward vertex has a nonzero off-diagonal component, uses the same kernel
as the anomalous self-energy, includes every charged-line insertion, and
produces a conserving current. The bare longitudinal response is nonzero;
the collective correction cancels it without changing the nonzero transverse
response. Gauge-related quasiparticle representatives need not themselves be
invariant, while their physical observables agree and local gauge redundancy
is not physically broken.

The neutral branch retains equation (6.11),

```text
omega^2 = p_F^2 * q^2 / (3 * m^2),
```

and has a zero-frequency mode only when the long-range Coulomb interaction
is omitted. The distinct Coulomb-coupled branch resums polarization and
retains equation (8.11),

```text
omega_p^2 = e^2 * n / m.
```

The interacting physical spectrum does not retain the neutral zero mode.
Finally, the quasiparticle core and collective cloud exchange charge while
their total stays conserved; the core is not independently conserved.

Thirty-one physically targeted countermodels distinguish incorrect London
coefficients, coherence channels, endpoints, gauge probes, Ward matrices,
self-energy kernels, vertex insertions, longitudinal cancellation,
transverse response, neutral dispersion, Coulomb polarization, plasma
frequency, core charge, and unsupported scope claims. First-order external
field control is never promoted to an all-orders gauge-response result.

The finite audit model now also realizes the complete route: its description
is valid, the selected field is static and transverse, the linear-response
setup holds, an induced current is calculated, the long-wavelength current
opposes the field, and the field is excluded from the selected bulk system.
Separate direct-activity theorems show that changing any selected object or
replacing any relation family falsifies the direct nonvacuous endpoint itself.
Exact model inequality remains a retention audit rather than the sole
evidence that these fields have physical semantic force.

The component does not identify an opposing current with the Meissner effect
by definition. Ward identities, longitudinal cancellation, Pippard kernels,
penetration depths, gap dynamics, and microscopic pairing remain paper-local.

At the paper boundary, BCS's formula countermodel retains the positive
section-V domain, a nonzero probe, the zero/critical London-ratio endpoints,
and the gapless cancellation while falsifying the finite-gap paramagnetic
formula. A separate scalar response witness has a strictly opposing current
but nonzero bulk field, so the field-expulsion bridge remains substantive.
Nambu's reduced matrix witness keeps a nonzero longitudinal wavevector and
the longitudinal cancellation while falsifying the matrix Ward identity.
None uses a current-label truth table or an assumed response conclusion.
