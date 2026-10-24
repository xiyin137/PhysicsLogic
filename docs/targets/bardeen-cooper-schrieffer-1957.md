# Bardeen-Cooper-Schrieffer 1957 Target

## Primary source

- `references/paradigm/condensed-matter/bcs-1957/bcs-1957.pdf` is the
  original Physical Review article, *Theory of Superconductivity*,
  volume 108 (1957), pages 1175-1204.
- `references/paradigm/condensed-matter/bcs-1957/SOURCE.md` records the
  publisher URL, checksum, and archival provenance.

## Logical scope

The section-III thermal route now uses the actual coherence probability,
Fermi occupation, gap integral, pair amplitude, and variational free-energy
functional from (3.16)-(3.27). The undivided equation retains its zero-gap
stationary branch. Positive-gap division is checked only away from zero;
the critical equation follows by an actual limit. Monotonicity of the gap
integral and the actual free-energy gradient select both equilibrium phases
within a finite positive-temperature window at zero magnetic field.

The gradient retains the derivative of the anomalous pair amplitude. The
result concerns the source's one-parameter variational family; a separate
lower-bound reduction is required to transfer its minimum to all admitted
states. Physical temperature, gap, and free-energy readouts are calibrated
to the same real-valued family. Every temperature in the modeled window has
a physical label. The finite-temperature normal state is not identified
with the zero-temperature Fermi sea.

Equation (3.31) is an actual one-sided ratio limit with a controlled error
for the printed coefficient 3.2. Free energy, entropy, and specific heat are
derived from one free-energy function. Gap closure and envelope regularity
give free-energy and entropy matching; the separate squared-gap slope and
heat calculation establish the positive finite heat jump. The finite cutoff
retains tanh(beta_c*cutoff/2) in that jump, with an exponentially small but
nonzero tail relative to the infinite-integral expression. The original
printed 10.2 slope and 1.52 relative jump have their own numerical error
budgets, rather than being asserted as jointly exact constants.

Actual controls distinguish endpoint zero from closure, a leading profile
from an exact finite-temperature value, stationarity from a minimum, and a
minimum within the gap family from one over all admitted states. A stable
higher-order polynomial model has continuous gap, free energy, and entropy
but no positive heat jump; a separate polynomial model realizes the finite
jump contract. Neither is a microscopic BCS gap-integral solution. The old
assigned transition-order and continuity-residual controls are deprecated.
The independent `BCSThermalClient` uses its own real-valued gap, free energy,
admissible states, and numerical scales, without production control witnesses.
The new thermal core remains paper-local pending a second independent
primary-paper need; no new shared framework is claimed.

The section-V refinement uses actual complex vector amplitudes and spatial
response matrices. Its total current is the sum of the paramagnetic action
and the diamagnetic term (5.14), and its positive-wavevector London limit is
derived from the paramagnetic limit (5.22). In (5.25), the derivative is that
of the same finite-temperature gap curve at `beta=1/(k_B T)`. The curve is
calibrated to every represented positive temperature; it is not the constant
zero-temperature gap. The fixed transverse gauge and footnote 36a's omitted
transverse collective correction remain scope limitations.

Actual controls distinguish finite-temperature and zero-temperature gap
values, matching a value from matching its derivative, a transverse London
limit from longitudinal gauge restoration, and a gauge-invariant finite-q
opposing current from a nonzero London limit. The constructed gap curve and
response matrices are not a solution of the microscopic BCS gap equation.
The nonlocal kernel, penetration calculation, and physical field-exclusion
bridge remain distinct from this shared selected-probe limit.

The formalization must parse these distinct routes:

1. virtual-phonon attraction competes with screened Coulomb repulsion and
   selects a net attractive opposite-momentum, opposite-spin pair channel;
2. a coherent fixed-particle-number spin-singlet variational state has lower
   energy than the normal Fermi sea and is not generated at finite
   perturbative order, while retaining the previously selected
   opposite-momentum, opposite-spin, zero-total-momentum pair channel and
   reduced pair-transition Hamiltonian;
3. after the selected pair channel, a separate current-carrying paired state
   has a common nonzero pair momentum, a fixed-current local free-energy
   minimum, and a single-electron-scattering barrier to changing that common
   momentum; it does not consume the later lower-energy ground-state result.
   The conclusion that the current persists remains conditional on the
   authors' explicit presumption that the required macroscopic rearrangement
   is extremely rare, and is not promoted to a completed transport
   calculation;
4. the zero-temperature weak-coupling self-consistency calculation has a
   nontrivial solution with the displayed equation-(2.40) value
   epsilon_0 = hbar omega / sinh(1/(N(0)V)), from which positive density of
   states, attractive coupling, and phonon cutoff imply a positive gap;
   equation (2.50) then bounds the selected quasiparticle energy below by that
   gap, and equations (2.49)-(2.50) prove that the positive pair-breaking
   threshold 2 epsilon_0 is the attained minimum over all reduced-model
   two-quasiparticle energies, reached at the Fermi surface; a separate
   physical bridge identifies the selected excitation spectrum;
5. the temperature-dependent gap family has a separately supplied
   zero-temperature limit relation, while the finite-temperature calculation
   establishes a free-energy-minimizing positive subcritical gap, the
   near-critical square-root asymptotic, continuous closure at the critical
   temperature, recovery of the normal state, and a second-order transition;
6. the thermodynamic calculation yields the weak-coupling gap ratio,
   conditional isotope scaling when the phonon mass relation and electronic
   pairing factor are fixed, the critical-field/free-energy relation,
   specific-heat jump, and activated low-temperature specific heat;
7. excited-state matrix elements distinguish BCS case I from case II:
   ultrasonic absorption is retained as case I, nuclear-spin relaxation and
   electromagnetic absorption as case II, and the transverse-current
   calculation explicitly consumes the case-II factor; zero-temperature
   electromagnetic absorption retains the pair-breaking threshold;
8. genuinely static, transverse linear response yields an opposing current,
   while retaining equations (5.22), (5.25)-(5.29): the selected
   paramagnetic coefficient, actual finite-temperature gap derivative and London constant,
   diamagnetic component, total opposing current, zero- and
   critical-temperature London-ratio limits, and gapless current cancellation;
   an explicit Meissner field-expulsion bridge, a Pippard-form nonlocal kernel,
   and a penetration-depth comparison remain distinct;
9. the idealized model boundary retains the fixed interaction shell, omitted
   repulsion outside it, omitted self-energy shift, anisotropy, higher phonon
   orders, transport, impurity coherence corrections, paramagnetic
   susceptibility, strong-coupling exactness, and unproved exactness of the
   variational ground state as unresolved extensions.

## Shared-framework test

BCS 1957 and Nambu 1960 independently instantiate two narrow shared
inferences. The first is `Framework/SelfConsistentSpectralGap.lean`:

- a description is valid in a declared regime;
- a paper-local self-consistency problem is stated;
- a calculation supplies a nontrivial solution;
- an explicit paper-local bridge identifies a finite gap in a selected
  excitation spectrum.

The BCS adapter must separately prove the complete shared
`GapRouteApplicableAt` proposition from its zero-temperature setup,
variational calculation, and spectral interpretation. Its final shared result
must instead establish exact selected semantics and all direct gap outputs
from the paper-local calculation; route applicability is reconstructed from
those outputs.

Before that route, the adapter must construct a named proof-free model
retaining the selected state, gap, quasiparticle, spectrum, and regime plus
all six shared relation families, and prove exact semantic retention.

The established shared result is exact selected semantics plus the direct
nonvacuous result. It must realize every selected shared spectral claim
through one exhaustive claim interpretation, rather than through three
unrelated projection proofs.
It must additionally derive the direct nonvacuous shared-gap proposition, so
the valid zero-temperature setup, posed equation, nonzero solution, selected
quasiparticle membership, finite gap, and spectrum-gap relation hold at one
model. This adapter is anchored by the nonzero weak-coupling solution on
journal p. 1182 and the quasiparticle and pair-breaking spectrum on p. 1183.
It concerns that selected quasiparticle sector, not a universal gap for every
possible excitation; the paper itself leaves other spin sectors open.

The checked
`zero_temperature_gap_route_realizes_structural_self_consistent_spectral_gap_explanation`
theorem must consume that complete source-ordered route directly. It maps the
weak-coupling gap equation and the separate quasiparticle interpretation to
the typed structural-explanation interface without using the established or
nonvacuous output bundle. It explains only why the selected finite spectral
gap follows from this route; it does not turn pairing into a generic shared
mechanism of superconductivity or assert a complete-spectrum gap.

The source-sensitive theorem additionally realizes the distinct
`coherentVariationalPairingGapAndPairBreakingSpectrum` token from the same
three raw premises. It cannot consume the established or nonvacuous endpoint.
The framework countermodel retains the complete ordinary explanation and all
gap outputs while making the source relation false, so it cannot be mistaken
for Nambu's anomalous-self-energy derivation.

The adapter must additionally distinguish the paired-state gap model from
the weak-coupling superconducting theory and the represented superconducting
metal. Theory-model grounding requires the explicit paper-local proposition
that the paired state describes that metal. Theory use and world
representation retain the exact selected state, gap, quasiparticle, spectrum,
regime, and `ZeroTemperatureGapSetup`, but do not presuppose the variational
gap calculation or spectral interpretation. The checked
`zero_temperature_gap_model_inputs_establish_theory_model_grounding` theorem
therefore exists before the nonzero solution is derived. The final grounded
theorem combines that independent grounding with the direct result,
reconstructs the complete technical route, and transfers all ten selected
shared claims as a sound interpretation of the calculation. It does not say that the metal
literally performs the variational derivation.

The shared component must not define superconductors, anomalous
self-energies, variational states, quasiparticles, pair breaking, or a
particular gap equation. BCS's equation-(2.40) gap value, equation-(2.50)
dispersion, and equation-(2.49) threshold value therefore remain paper-local
even though their interpreted finite-gap endpoint is shared with Nambu.

Paper-local fidelity countermodels use quantitative physical
data and actual functions.
The section-V witness retains its positive response domain, nonzero probe,
endpoint London ratios, and gapless cancellation while falsifying equation
(5.22). Three zero-temperature witnesses keep positive gap or excitation/
threshold data while falsifying equation (2.40), equation (2.50), or the
equation-(2.49) threshold. A fourth retains a positive excitation and a
threshold equal to twice the gap while allowing a subgap pair without the
square-root dispersion. The remaining witnesses retain lower variational
energy versus zero gap, net attraction versus missing pair-transition and
opposite-momentum/spin structure, a positive subcritical gap versus failed
critical closure, a discontinuous endpoint-zero function versus a genuine
limit, a square-root profile versus a nonzero finite-temperature remainder,
and stable continuous thermodynamics versus a positive heat jump. The
remaining controls include an opposing current versus
nonzero bulk field, a fixed-momentum barrier versus non-rare rearrangement and
current decay, equilibrium agreement versus nonzero transport residual, and
inverse-square-root phonon mass scaling plus equation-(3.29) transition
values versus changed electronic factors and failed isotope scaling. No enum
truth table, bare proposition wrapper, or assumed countermodel conclusion is
used.

The second is `Framework/TransverseMeissnerScreening.lean`:

- the selected description is valid in a declared response regime;
- a selected field is static and transverse and the response is linear;
- the paper-local electromagnetic calculation produces an induced current
  and establishes that its long-wavelength response opposes the selected
  field;
- a separate physical bridge identifies that response with exclusion of the
  selected field from the bulk.

The BCS adapter must prove the complete shared screening-route applicability
from its paramagnetic-plus-diamagnetic response calculation and explicit
field-expulsion interpretation. The established shared result is output-led:
exact selected semantics plus the model-native
`NonvacuousTransverseMeissnerScreeningAt` endpoint with the actual setup and
all three outputs at one response model. It stores neither implication-valued
obligation; the calculation, interpretation, and complete route are
reconstructed. The direct BCS adapter targets that gap-agnostic endpoint. Its
source-order gap-supported adapter must instead target
`NonvacuousGapSupportedTransverseMeissnerScreeningAt`, retaining the direct
nonvacuous self-consistent-gap child, established gap route, BCS
admissibility bridge, response setup, and direct screening endpoint together.

The induced-current adapter must rebuild its local `MeissnerSetup` from the
shared model-native validity, static-field, transverse-field,
linear-response, and current-decomposition facts plus BCS's paper-local
case-II coherence classification and factor before rerunning the response
calculation. Static and transverse status must be proposition-valued
relations, not consequences of the selected field's name. The adapter must
not accept the shared setup and then use only a cached paper-local setup.

Its proof-free shared model must retain exactly the selected description,
system, response, current, field, regime, and all six route-used relation
families. A named retention theorem must be consumed before applicability and
before grounding. The shared context owns those six values and binds them to
the paired ground state, superconducting metal, direct electromagnetic
response, induced current, transverse vector potential, and linear-response
regime; the adapter's named model is exactly the resulting `selectedModel`.
Grounding must use the selected model and `MeissnerSetup` together with the
electrodynamic theory role, metal representation, and conditional claim
transfers; it must not assume the electromagnetic calculation,
field-expulsion bridge, response route, or screening result. Framework
countermodels must reject both absent-setup grounding and output-only
grounding at a non-selected model.

The framework's separate finite audit model must itself realize the complete
screening route and the direct nonvacuous endpoint, and direct activity
theorems must make every selected object and relation family falsify that
endpoint when changed. This audit validates the shared interface without
replacing the BCS paramagnetic, diamagnetic, nonlocal-kernel, or
penetration-depth calculations.

A separate source-valued framework witness must additionally retain the
printed section-V physics without adding it to the generic screening
contract: the paramagnetic current in equation (5.22), the gap-derivative
London constant in (5.25), the diamagnetic, total, and London-form currents
in (5.26), the two temperature endpoints in (5.27), and the gapless
paramagnetic/diamagnetic cancellation in (5.28)-(5.29). The witness requires
case-II coherence, a real transverse probe, independent field expulsion,
Pippard nonlocality, and a controlled penetration scale. A distinct gapless
normal-metal control must have zero total current and fail the shared
screening endpoint. The original 1957 calculation must not be represented
as already restoring longitudinal gauge invariance, deriving complete
transport, or establishing a strong-coupling-exact formula.

The source-order adapter must also compose this route with the established
zero-temperature shared gap. It must use the established excitation
membership and gapped-spectrum outputs, together with the paper-local
normal-spectrum comparison, to run the coherence-factor calculation and
obtain the case-II factor explicitly used by the transverse-current matrix
element in BCS equation (5.15). A finite gap alone must not imply the
Meissner setup.

The response model, weak-coupling electrodynamic theory, and represented
superconducting metal must remain distinct. The retained section-V scalar
current chain, Pippard kernel, penetration-depth comparison, and microscopic
pairing mechanism remain paper-local.

The source-order theorem
`bcs_source_inputs_realize_mechanistic_transverse_meissner_screening_explanation`
must consume the zero-temperature gap, coherence-factor, local Meissner,
electromagnetic-response, and field-expulsion inputs together. It realizes the
shared mechanism directly from journal pp. 1183 and 1190-1197, before any
terminal BCS or shared screening result exists. The gap prepares the response
route but is not itself identified as the screening activity.

The stronger source-sensitive route assigns those raw premises the typed token
`coherenceFactorParamagneticDiamagneticLongWavelengthResponse` through
`bcsTransverseMeissnerScreeningDerivationObtains`. On journal p. 1194 the
paper states the long-wavelength criterion connecting a nonzero current
opposite to the vector potential with field expulsion; equations
(5.18)-(5.24) calculate the paramagnetic contribution and equations
(5.25)-(5.29) combine it with the diamagnetic contribution. The theorem
`bcs_source_derivation_makes_shared_screening_route_applicable` must rebuild
the reusable route from that source relation, and
`bcs_source_derivation_realizes_source_mechanistic_transverse_meissner_screening_explanation`
must preserve the typed provenance in the mechanism. Neither theorem may use
the established screening endpoint or the ordinary mechanism as evidence. The
generic countermodel keeps the complete screening route and ordinary
explanation but makes the independent source relation false, so BCS's direct
section-V current calculation cannot be confused with Nambu's
Ward-restoration route.

`bcs_source_derivation_realizes_source_gap_and_screening_explanations`
retains both source-sensitive stages from the same BCS route: the
variational-pairing gap explanation and the coherence-factor screening
explanation. Its conjunction records the upstream dependency without
promoting a spectral gap into a generic screening theorem.

The complete source-order pairing route additionally realizes the neutral
mechanistic-explanation pattern in `Paradigm/ExplanationModes.lean`.
The opposite-momentum spin pair is the selected component, the net attractive
interaction is the activity, and the coherent paired state is the
organization. Mechanistic explanation of the gap requires both the
nontrivial self-consistency calculation and the separate finite spectral-gap
interpretation. Neither attraction, organization, nor a positive-gap label
alone certifies the explanation.

The zero- and finite-temperature routes also realize a paper-local
`GapLimitingExplanation`. The selected temperature-indexed family has the
paired ground state and zero-temperature gap as its formal ideal limit. The
shared translated de-idealization adapter explicitly moves from the
zero-temperature source regime to the finite-temperature target regime while
preserving the nonzero-gap property. The independent finite-temperature
gap/free-energy calculation establishes robustness at the selected state
below `Tc`. The theorem does not infer persistence from the zero-temperature
result alone and does not extend through the separately derived gap closure at
`Tc`.

The source graph must keep each fresh local setup separate from inherited
physics. The paired-state, persistent-current, zero-temperature-gap,
finite-temperature, coherence-factor, and Meissner setups are assembled from
explicit local claims plus the exact predecessor outputs they require. In
particular, the persistent-current branch is a sibling of the ground-state
branch after the attractive pair channel; it does not borrow the later
lower-energy paired-state conclusion.
Thermodynamics is an assembly of gap and transition outputs only. Coverage
must recover every nontrivial step input from a checked `ClaimsHold` map;
route certificates establish dependency availability but do not provide a
semantic conclusion.

The finite-temperature route also names `GapLimitingExplanation` as a checked
source-map conclusion. The zero-temperature route exposes its selected setup,
calculation, and gap bridge as dependency outputs; the limiting step then
combines those exact predecessor claims with the selected finite-temperature
setup/calculation and the independent family-limit claim. The route layer uses
one dependency-aware certification path, and raw paper-local inputs certify the
whole declared route list before per-identifier exhaustiveness is projected.

## Acceptance criteria

- The main Lean file contains substantive checked theorems for all nine
  routes and countermodels separating energy lowering, gap closure, Meissner
  response, fixed-pair-momentum barriers, and empirical agreement from
  stronger conclusions.
- Mathematical integrations, variational calculations, matrix-element
  evaluations, and electromagnetic kernels remain explicit theorem
  hypotheses with exact proposition-valued outputs.
- Function-shaped calculation contracts and implication-shaped physical or
  evidential bridges remain independent hypotheses; the paper conclusions
  consume selected setups, checked predecessor claims, and those contracts
  only at the point where the source argument applies them.
- The finite quasiparticle gap consumes the derived nontrivial gap solution,
  the selected zero-temperature setup, the gap calculation, and the separate
  spectral interpretation bridge; none of those inputs alone supplies the
  full finite-gap output.
- The zero-temperature calculation retains the typed equation-(2.40) gap
  value, equation-(2.50) square-root dispersion, and equation-(2.49)
  pair-breaking threshold value. Projection theorems expose all three, and
  countermodels show that the older named solution, dispersion, and threshold
  predicates do not supply the displayed values by themselves. The formulas
  also relate N(0), V, the phonon cutoff, normal-state momentum energy,
  quasiparticle energy, and threshold energy to the selected physical
  systems, interaction, momentum, and excitations rather than relying on
  identifier names alone.
- Thermodynamic headline results are represented by equations rather than
  opaque claim labels.
- The isotope-effect relation remains conditional on inverse-square-root
  phonon mass scaling and a fixed electronic pairing factor; phonon scaling
  plus valid equation-(3.29) transition values alone does not establish an
  exact transition-temperature relation when the electronic factors differ.
- Every source-map claim and step has an original-paper anchor.
- Every source-map atom is exhaustively interpreted in the coverage module.
- Every route has a semantic realization theorem, and dependent routes
  reconstruct inherited physics from checked premise maps rather than mining
  route certificates.
- The exact route-predecessor graph, transitive dependency closure, declared
  dependency outputs, independent local setup claims, dependent setup
  assemblies, and exact use of predecessor outputs are themselves checked
  propositions.
- Every nontrivial source-map step recovers its exact selected atoms before
  invoking a named BCS bridge theorem; the legacy conclusion-caching helper
  and route-certificate output extractor are absent.
- The temperature-family limit is a separately supplied calculation result;
  coverage does not certify it from unrelated premises while accepting the
  conclusion as a free fact.
- The persistent-current route consumes the selected pair-channel certificate,
  its own current-carrying local setup, fixed-momentum calculation, rarity
  assumption, and interpretation bridge; it does not consume the later
  lower-energy ground-state certificate. Its conclusion inherits both
  author-expectation and interpretive status and does not contradict the open
  transport obligation.
- Case I and case II are formal values. The electromagnetic response route
  consumes a certified case-II classification and case-II factor, not a
  generic or mislabeled spin-independent factor.
- The section-V readout is tied to the selected electromagnetic response,
  induced, paramagnetic, and diamagnetic currents, transverse vector
  potential, superconducting metal, selected response temperature, typed zero
  and critical temperatures, zero-temperature gap, gapless comparison, and
  temperature-indexed London-value maps. It retains equations (5.22),
  (5.25)-(5.29) as value-level formulas; checked consequences establish
  negative current-field product for a nonzero probe, preserve the endpoint
  London ratios, and expose gapless current cancellation. A finite
  countermodel shows that a named long-wavelength response does not supply
  those printed formulas.
- Momentum integrals, angular integration, the derivative evaluation in
  equation (5.25), Pippard-kernel reconstruction, and penetration-depth
  numerics remain explicit imported paper-local calculations rather than
  being faked by the scalar readout.
- The mechanistic adapter consumes the attractive-interaction, paired-state,
  gap-calculation, and spectral-interpretation premises together.
- The paired-ground-state route consumes the complete selected pair-channel
  result, not merely a bare net-attraction proposition; opposite momentum,
  opposite spin, zero net momentum, and retained reduced-Hamiltonian pair
  transitions survive into the lower-energy paired-state conclusion.
- The paper-local limiting route consumes the source-mapped zero-temperature
  family limit and finite-temperature calculation, and the shared transfer
  records distinct zero- and finite-temperature regimes; neither the formal
  limit nor an unselected robustness claim replaces the selected bridge.
- The limiting explanation is a source-map atom and substantive checked route
  conclusion, not a dangling family-limit label; its exact step premises retain
  the zero-temperature setup, calculation, bridge, finite-temperature setup,
  finite-temperature calculation, and independent family limit.
- Raw paper-local inputs certify the complete BCS route list, and the
  exhaustive compatibility alias projects from that construction rather than
  accepting finished route certificates as hypotheses.
- Endpoint vanishing at `Tc` does not encode the near-critical square-root
  law or continuous closure. The actual profile implies closure, while
  free-energy and entropy matching require envelope regularity and the
  positive heat jump requires the separate derivative calculation.
- The paired-state model, weak-coupling theory, and represented
  superconducting metal remain distinct and are connected by a checked
  grounding theorem with unsolved setup and explicit representation premises;
  grounding alone does not reconstruct the self-consistent gap route.
- The gap model has an exact eleven-component semantic-retention certificate,
  and a checked mutation audit rejects replacement of every selected index or
  relation family.
- The transverse-response model has its own complete applicability and
  setup-bounded theory-model grounding theorems, an exact twelve-field
  semantic-retention certificate, and does not infer bulk field exclusion
  from an opposing-current label alone. Grounding consumes `MeissnerSetup`
  but no electromagnetic calculation, field-expulsion bridge, or screening
  result.
- A checked source-order theorem composes the established zero-temperature
  gap, coherence-factor calculation, transverse-current calculation, and
  field-expulsion bridge into the shared screening result and its direct
  nonvacuous endpoint.
- A separate checked source relation maps those same granular inputs to the
  BCS-specific derivation token, reconstructs route applicability, and realizes
  the source-sensitive typed mechanism without consuming an established or
  nonvacuous screening bundle; field exclusion without induced opposing
  current, and ordinary screening without the source relation, are rejected by
  shared countermodels.
- The stronger composed gap/screening source relation separately retains the
  original gap formula (2.40), quasiparticle dispersion (2.50), pair-breaking
  threshold (2.49), electromagnetic coherence case II, full printed
  paramagnetic/diamagnetic/London-current package (5.22)-(5.29), Pippard
  nonlocality, penetration depth, and actual field-expulsion bridge. Checked
  projections recover the independent gap, screening, and joining derivations.
- Its grounded Meissner certificate transfers every retained setup,
  calculation, bridge, applicability, and established-screening claim to the
  selected electrodynamic theory and represented metal, for all thirteen
  shared claims.
- The main, shared-framework, coverage, source, policy, build, formal-logic,
  and axiom audits pass with no `sorry`, `admit`, custom `axiom`, or
  proof-carrying assumption wrapper.
