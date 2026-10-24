# Resonant Transition Spectroscopy

`PhysicsLogic/Framework/ResonantTransitionSpectroscopy.lean` is earned by two
independent primary-paper realizations:

- Rabi et al. 1939: a weak oscillating field drives a magnetic transition in
  one interaction region, oppositely graded magnets convert the changed
  projection into a detector minimum, and calibrated cross-molecule evidence
  yields the Li-7 magnetic moment;
- Ramsey 1950: two matched oscillating-field regions surround a drive-free
  phase-evolution region, velocity averaging yields the separated-field
  resonance curve, and the method makes the intermediate mean splitting
  operationally accessible.

The proof-free model retains ten selected objects: system, two states, drive,
drive frequency, characteristic frequency, response probability, resonance
readout, spectroscopic quantity, and regime. It also retains exactly nine
relation families: state distinction, controlled drive, characteristic-
frequency calculation, driven-response calculation, transition
representation, resonance, transition readout, resonance localization, and
quantity extraction.

## Actual Coherent Two-State Dynamics

`CoherentTwoState` is a concrete refinement used independently by both
papers. States are two complex amplitudes, operators are actual two-by-two
complex matrices, and the selected transition probability is the squared
modulus of the upper-state amplitude. The shared pulse has coefficients
`cos(x) + i c sin(x)` and `-i s sin(x)`, with `s^2 + c^2 = 1`.
Lean proves unitarity, norm preservation, the rotating-frame Schrodinger
equation, and the ordered pulse/free/pulse amplitude. Its nonvacuous contract
retains a normalized initial vector, a unitary operator, the actual final
vector, and its Born probability.

Rabi's printed equation (2) fixes one such normalized pulse using its
literal `q = f/nu` and phase `pi t f sqrt((1-q)^2+Delta^2)`. This is an
effective realization of the printed weak-field formula, not an exact
laboratory solution. The actual linearly oscillating Hamiltonian is the sum
of co-rotating and counter-rotating terms. A weak, resonant control has
`H1/H0 = 1/100` and transition probability one while the full Hamiltonian
still differs from its co-rotating part. The original 1937 paper cited by
Rabi is also archived: its equation (14) uses `q = nu/f`, the reciprocal of
the 1939 prose convention. Lean proves that the two positive-frequency
ratios agree only at resonance; neither source is silently rewritten.
This compares conventions on the same selected weak-field frequencies; the
1937 exact total-field precession is not identified with the static-field
Larmor value. The detuned convention control retains positive interaction
time and transition probability one-fifth.

Ramsey instead retains the energy-valued laboratory Hamiltonian of equations
(1)-(3), its exact rotating-frame reduction, and the three complex endpoint
vectors of equations (8a-f). `SeparatedEvolutionCalculation` now supplies
the source-identification conditions, calibrated Hamiltonian, successive
segment equations, and Born readout. Lean derives the composed amplitude and
equation (12). The previously assignable final-amplitude and
probability-from-amplitude predicates are now substantive definitions.
Balanced pulses give probabilities one and zero for different intervening
phases; incoherent addition gives one-half. Independent fidelity boundaries
protect both coherence and the physical effect of a drive-free interval.

The certified paper routes expose these concrete results. The common core
does not identify Rabi's approximation with Ramsey's closed-sector model,
and it does not supply either apparatus's detector or velocity-average
calculation.

## Exact Laboratory-Frame Transport

A second nonvacuous component, `LinearPhaseFrame.NonvacuousFrameDynamicsAt`,
is earned independently by the two papers. It retains actual normalized
histories and both differential equations, not just a matrix identity or
an endpoint probability. For constant angular rates `r_i`,

```text
U_ii(t) = exp(-i r_i t)
psi_lab(t) = U(t) psi_rot(t)
K_lab(t) = U(t) K_rot(t) U(t)^dagger + diag(r_i)
```

Here `K = H/hbar`. Lean differentiates each phase and proves the laboratory
Schrodinger equation from the rotating one. The additional diagonal term
comes from that derivative; instantaneous conjugation alone is insufficient.
For any entrance time `t0` and vector `psi0`, the pulse uses
`U(t) P(t-t0) U(t0)^dagger psi0` and attains exactly `psi0` at `t0`.
The norm and each probability in the chosen energy basis are preserved.
This does not assert invariance of every fixed coordinate observable.

Ramsey's rates are the mean angular energy minus/plus half the drive
frequency. The source calibration now derives the actual laboratory
initial-value solution of equation (4), including its common phase, and
the established transition retains it. This is a constant-drive segment;
the complete switched pulse/free/pulse apparatus is not asserted to satisfy
one globally smooth constant-drive equation. A populated free upper state
has laboratory phase evolution even when its rotating generator vanishes,
and rejects the conjugation-only equation by derivative uniqueness.

For Rabi, the exact corotating auxiliary generator uses
`Omega = 2 pi nu sqrt((1-f/nu)^2 + Delta^2)`. The printed effective
formula instead uses `2 pi f` as its prefactor. Lean proves their equality
requires resonance on the physical domain; the historical expression is
not silently corrected. The physical corotating auxiliary solution is
normalized and has the stated entrance vector, but it does not solve the
full linearly oscillating-field equation. At entrance, its omitted
counterrotating component gives a nonzero upper-state derivative.
The main dynamics theorem retains this distinction for the actual
spin-one-half reference. No rotating-wave error estimate is supplied.

An independent consumer selects laboratory angular energies `-2, 9`,
coupling `3`, and drive `3`, hence detuning `8` and generalized
frequency `10`. Using only the public framework, it derives the
laboratory differential equation and
`P = (9/25) sin^2(5(t-t0))`, retains the arbitrary entrance time, and
rejects dropping the frame correction. The public-API audit checks actual
proof dependencies, not merely imports.

## Rabi's Signed Moment And Oscillating-Field Ambiguity

Original journal pp. 527-528 distinguish a transverse field rotating in one
selected direction from the pure oscillating field actually used in the
reported apparatus. The source-specific Rabi model therefore retains a real
signed physical magnetic moment and its independently measured positive
magnitude:

```text
mu_magnitude = |mu_signed|
nu = mu_magnitude H_0 / (J h)
```

Two source witnesses retain `mu_signed = +1` and `mu_signed = -1` while
agreeing on the static field, weak oscillating amplitude, measured magnitude,
Larmor frequency, drive frequency, and the actual positive transition
probability `P = 1`. Both signs satisfy the same complete oscillating-field
formula. The pure oscillating drive contains two counter-rotating components,
so those observations cannot select either sign. In contrast, one rotating
sense selects only the physical moment whose signed precession matches it.
That rotating-field capability is a source-described comparison, not an
additional measurement performed by Rabi's reported experiment.

Independent controls reject a positive measured magnitude with zero signed
physical moment, deletion of one counter-rotating field component, and
selecting both signs with the same rotation sense. These conditions belong
only to the Rabi-specific source readout: the neutral common spectroscopy
route and Ramsey's separate pulse/free/pulse formalization acquire none of
them.

## Normalized Transition Outcomes

`TwoStateTransitionOutcomeReadout` supplies the narrow probability refinement
independently earned by both original experiments: the selected transition
and its complementary no-transition outcome must both be nonnegative and
sum to one. The checked equivalence

```text
P_transition in [0, 1]
P_remaining = 1 - P_transition
```

constructs this pair without conflating a named response with a normalized
physical probability. One countermodel has complementary numerical outcomes
but a negative transition probability; another has a bounded transition with
an incorrect complementary outcome.

`NonvacuousNormalizedResonantTransitionSpectroscopyAt` combines the original
nonvacuous spectroscopy route with these source-selected normalized outcomes.
Rabi first separates positive apparatus fields and frequencies from any
assumption about the output probability. His original equation (2) then
proves the detuning denominator positive, bounds the response envelope by
one, identifies its maximum exactly with `f = nu`, and derives the `[0,1]`
transition range from the squared sine before constructing its complementary
outcome. A positive-field readout with assigned probability `2` verifies
that the apparatus domain alone cannot manufacture this conclusion.
Ramsey first derives normalized mixing from his nonzero coupling and proves
that the complete equation-(12) expression is bounded between zero and one.
His shared response is the later velocity-averaged probability, whose
normalization therefore requires the actual molecular-beam calculation.

## Ramsey's Original Molecular-Beam Average

The selected-speed equation (12) and the beam response in equations
(14)-(18) remain distinct. Ramsey's paper-local readout retains positive
selected and most-probable speeds, positive interaction and free-region
lengths, both inverse-speed transit times, velocity-resolved probabilities,
and the original positive-speed molecular-beam weight

```text
w(y) = 2 y^3 exp(-y^2),       y > 0.
```

The numerical readout is identified with the actual positive-speed integral.
Lean proves weight integrability and normalization `Integral(w) = 1` using
Mathlib's Gaussian/Gamma integral. The beam probability is the actual
selected integral `Integral(w * P(y))`, tied to the source's selected
apparatus, distribution, and coherent response at every positive speed.
The exact-average result needs no near/far approximation premise. Its
`[0,1]` bounds use integrability-qualified order: unrestricted monotonicity
of Lean's totalized integral would be false. Numerical evaluations and
near/far error controls remain separate paper-local inputs.

Separate countermodels keep physically bounded velocity-resolved
probabilities while deleting beam-weight normalization, retain named bounded
probabilities with zero selected velocity, and satisfy the printed algebraic
transition expression while producing probability `16` from unnormalized
mixing. Neither the velocity integral nor separated-field apparatus is
imposed on Rabi's independent single-region route.

The independent `tests/consumer/PhysicsLogicConsumer/AMOSpectroscopy.lean`
client imports only the public coherent framework and Mathlib. Its unit-
length resonant pulses have coupling `pi/4` in selected-speed units. Lean
checks their generator, inverse-speed transit, and coherent recombination.
The selected-speed molecule has transition probability one, but the actual
normalized continuous beam has probability strictly between zero and one.
The pulse field is not claimed to be beam-optimal. Separate controls show
that drive-free population preservation is compatible with a changed final
fringe, that averaging independent outcomes is not amplitude averaging, and
that large phase at one speed does not establish ensemble dephasing.

`EstablishedResonantTransitionSpectroscopyAt` is output-led. It retains the
exact selected model together with the direct nonvacuous chain from the
controlled transition through the extracted quantity. The transition,
readout, and quantity calculation contracts are not stored in that terminal
result; checked projection theorems reconstruct them from the realized facts.

The ordinary output does not determine its derivational source. The
source-sensitive projection pairs
`ResonantTransitionSpectroscopyConstraint` with one typed paper-local token
through
`ResonantTransitionSpectroscopyDerivationSourceConstraint`. Its distinct
`ResonanceBasedQuantityExtractionPhenomenon` records the selected system,
states, drive, frequencies, probability, readout, quantity, and regime without
storing a proof. Constraint satisfaction separately requires exact selection,
realization of the source token, and the complete technical route.

The source-sensitive explanation exposes that derivation relation, and a
checked refinement forgets only the relation while retaining the ordinary
resonant-transition explanation. It does not infer either paper's apparatus
route from the shared extracted quantity.

Rabi selects
`singleRegionGradientRefocusingAndCrossMoleculeMomentExtraction`. Its raw
relation contains the weak-drive setup and calculation, gradient-refocusing
conditions and calculation, calibrated-observation conditions and
calculation, cross-molecule inference conditions and calculation, and the
accepted Li-7 formula conditions. The source theorem constructs dynamics,
beam readout, calibrated observations, nuclear moments, and faithful
representation in that order. Ramsey selects
`separatedPulseFreePulseInterferenceAndVelocityAveragedFringe`. Its raw
relation contains the separated-field setup, pulse/free/pulse calculation,
velocity-distribution setup, interference and averaging calculations,
intermediate-interval assessment, line-shape calculation, no-drive-region
application assessment, and implemented access setup.

The framework now composes this endpoint with
`Philosophy/Observability.lean` only through
`established_spectroscopy_with_operational_access_semantics_realizes_access`.
That theorem requires a paper-local `OperationalAccessContext`, a selected
agent and physical quantity, and a bridge from the retained extraction fact
to an implemented accessible procedure. Its `AccessQuantity` type is
independent of the model's extracted `Quantity` type. Rabi therefore keeps
the numerical magnetic-moment value distinct from the physical moment
quantity, while Ramsey may use one paper-local quantity type for both roles.

The route keeps three obligations distinct. The transition calculation does
not follow from placing a drive. The apparatus-specific readout calculation
does not follow from calculating a transition probability. The quantity
bridge does not follow merely from locating resonance. Exact selected-model
semantics is required before any obligation is applicable, and
theory/model/world grounding is bounded by
`SelectedControlledTransitionSetupAt`. Grounding therefore requires the exact
model, distinct selected states, and an actually applied controlled drive, but
no characteristic-frequency, response, readout, resonance-location, or
quantity-extraction output.

The two paper adapters now consume those obligations in their declared order
rather than proving them from cached complete-result outputs. Rabi rebuilds
its local dynamics from the shared controlled setup, then replays gradient
refocusing and calibrated observation from the shared driven-transition
result before extracting the Li-7 moment from the shared resonance readout.
Ramsey rebuilds its pulse/free/pulse setup from the shared controlled setup,
replays the single-velocity evolution and velocity average, then rebuilds the
resonance readout from the shared driven-transition result before using the
shared readout to expose intermediate-splitting access.
The named Rabi and Ramsey setup adapters are reused by both route assembly and
grounding, so exact retention alone cannot stand in for an inhabited
experiment.

The established route now also projects to
`NonvacuousResonantTransitionSpectroscopyAt`. That direct model-native
proposition requires the controlled distinct-state setup, characteristic
frequency, calculated response, transition interpretation, resonance,
physical readout, resonance location, and selected quantity extraction to
hold together. The implication-valued calculation contracts cannot satisfy
it merely because no controlled transition has been selected.

The adapters do not identify the papers' mechanisms. Rabi's Larmor relation,
rotating- and oscillating-field formulas, gradient deflection, refocusing,
fixed-frequency field scan, isotope assignment, known-spin input, and moment
formula remain paper-local. Ramsey's pulse/free/pulse evolution, space-mean
energies, velocity distribution, near/far approximations, interpolated middle
interval, subsidiary fringes, width comparison, and proposed applications
remain paper-local.

The adjacent paper-local formula countermodels preserve the same boundary at
the value level. Rabi's resonance witness retains positive fields/frequencies,
an admissible probability, and positive detuning while falsifying its Larmor
and weak-drive equations; its nuclear-moment witness retains positive
magnitudes and exact moment-equals-`g`-times-spin relations while falsifying
the frequency-field conversion and Table-II readout. Rabi's controlled-
detection adapter also selects the specific uncontrolled-path-transition
alternative by equality. Ramsey's transition witness retains nonzero coupling,
normalized mixing, admissible probability, and explicit pulse/free phases
while falsifying equation (12); its linewidth witness retains positive speed,
length, and width while falsifying the `0.64 alpha/L` coefficient; and its
transit witness retains the two inverse-velocity time relations while a
single-valued beam-speed range supplies no distributional variation. These
physical distinctions remain outside the shared spectroscopy component.

The final technical relation is intentionally paper interpreted. Rabi
realizes a calculated and faithfully represented physical moment; its
separate calibrated apparatus route supplies access to the corresponding
physical moment quantity. Ramsey's extraction relation itself retains a
procedure, apparatus implementation, and apparatus access for the mean
splitting. Both clients invoke the same generic composition theorem. Ramsey
does not thereby establish that a value measurement was performed or that
observer-independent existence follows from access.

Countermodels separate every stage, separate the complete technical route
from theory/model/world grounding in both directions, and show that
implication-valued calculations without setup do not exhibit the direct
nonvacuous spectroscopy result. Exact selection without a controlled
transition cannot ground the model, while a selected controlled transition
can be grounded with every spectroscopy output absent. The finite audit model
realizes the direct result, and changing any one of the ten selected objects
or nine relation families falsifies it in addition to failing exact selected
semantics. A separate finite access context has no procedure measuring the
quantity: completed spectroscopy and actual extraction remain true while
`OperationallyAccessible` is false. Thus the extraction label cannot
manufacture observability.

Finally,
`completed_spectroscopy_and_route_without_source_derivation_have_no_source_structural_explanation`
retains the complete output-led endpoint, reconstructed technical route, and
ordinary structural explanation while assigning `False` to an independent
source relation. A resonance curve and extracted quantity therefore cannot
manufacture either Rabi's apparatus derivation or Ramsey's interference
derivation.

## Source-Valued AMO Audit

The separate `PhysicalSpectroscopySourceReadout` audit retains quantitative
paper mechanisms without moving them into the shared spectroscopy model.
Rabi's single-region branch checks the printed Larmor relation, weak-field
`Delta = H_1/(2H_0)`, `q = f/nu`, derived positive detuning factor,
bounded resonance envelope, its exact `f = nu` maximum, interaction phase,
and derived admissible oscillating-field transition probability. A rotating
field could
resolve the moment sign, but the pure oscillating-field implementation does
not. Its independent apparatus branch checks opposite deflection gradients,
actual refocusing calibration, suppression of uncontrolled path transitions,
and a lower detector intensity when the selected transition occurs.

The Li-7 branch requires at least two molecular species, explicit isotope
assignment, known spin `3/2`, the printed `0.0013122` conversion coefficient,
exact `g`-times-spin multiplication, faithful physical-moment representation,
and the distinction between the mathematical value and physical quantity.
The retained exact values satisfy the printed three-decimal resolution, while
`2.167 * 3/2 != 3.250`; table digits are not silently treated as exact
multiplicands. Absolute calibration retains its `0.5%` limitation, and the
reported hyperfine-moment discrepancy does not acquire an invented
explanation.

Ramsey's single-velocity branch checks matched first and second pulses,
the genuinely drive-free intermediate region, nonzero coupling, normalized
mixing, a derived probability bound, and the printed pulse/free/pulse
transition formula. A separate distribution branch has positive velocities,
independently correct pulse and free transit times, the normalized
`2 y^3 exp(-y^2)` molecular-beam weight, and an actual imported integral of
the velocity-resolved probabilities. The near and far approximations are
calculated, but
the middle interval remains interpolated rather than calculated.

Ramsey additionally supplies a paper-local `SourceFreeRegionProfile`. Each
spatial segment retains its actual Hamiltonian, and the common-basis condition
identifies its two diagonal energies. The ordered laboratory propagators are
checked Schrodinger solutions. At constant positive speed, the time-weighted
energies equal the space-weighted means in original equation (9); removing
the common phase and drive rotation gives equation (11)'s detuning phase.
The common coherent two-state operations then prove invariance of the whole
response, including the same normalized velocity average, under longitudinal
profile changes that preserve the mean splitting and the transit length.
Preserving both individual means also preserves the full laboratory
propagator; a common shift need not preserve those individual means. This
profile-specific argument stays local rather than becoming an assumed
property of all resonant spectroscopy.

Independent physical controls retain unequal positive transit speeds, a
static Hermitian Hamiltonian with a different energy basis, and two transverse
paths with equal average splitting but averaged probability one-half instead
of the centered-path probability one. These qualify the source's longitudinal
advantage without inventing universal transverse broadening.

The diagnostic linewidth branch retains the printed `0.600 pi` pulse area,
weaker `0.200` prescription, nominal central FWHM `0.64 alpha/L`, subsidiary
spacing `1.23 alpha/L`, and broad-background width `1.4 alpha/l`. The separate
conventional nominal width is `1.072 alpha/D`, from Torrey 1941 equation (12),
where equal total magnetic length means `D = L + 2l`, not `D = L`. The legacy
field spelling `centralHalfWidthValue` denotes the source's full width at
half maximum. These coefficients are not asserted to be exact response roots.

`RamseyNominalWidthDataAt` gives these numerical relationships and positive
dimensions. The old Boolean same-length flag and imposed exact `0.6` ratio
have been removed. The data derive the ratio `(40/67) * (1 + 2l/L)`.
`ControlledRamseyNominalComparisonAt` additionally bounds `2l/L` by an explicit
geometry tolerance and requires a ratio-error budget at least
`1/335 + (40/67) * geometryTolerance`, but below `2/5`. The comparison theorem
then derives closeness to `0.6` and strict nominal narrowing. These are
validation controls, not error bars quoted from either original paper.

The short-pulse witness has `alpha=1`, `L=2`, `l=1/50`, `D=51/25`, and
conventional nominal width `134/255`. Its actual nominal ratio is `204/335`,
with error `3/335` from `0.6`. Other inhabited tests retain the conventional
formula but use the wrong comparison length, force the exact ratio while
violating the conventional formula, keep the nominal data with inadequate
budgets, or extrapolate to long pulses with ratio `80/67` and no narrowing.
None asserts the exact response of a long-pulse apparatus or a universal
inequality between every possible ratio and exactly `0.6`.

The separately constructed `RamseyNominalWidthClient` in
`scripts/CheckIndependentReuse.lean` uses speed two, free length three,
pulse length `3/200`, and nominally tuned conventional coupling `40/101`.
Public paper APIs compute ratio `202/335` and conditionally transport an
actual conventional FWHM. Retuning a different driven length preserves the
selected beta but not its nominal width. Its six source theorems and two
public proof uses are audited to exclude production diagnostic dependencies.
It is an independent parameter-level client, not a new paper validation or
a calculation of the half-height roots. The common spectroscopy route is
unchanged; source-specific width data remain in its diagnostic namespace.

Ramsey's paper-local `WidthComparisonReadout` now separately propagates the
errors of both calculated FWHM values. The actual profiles are linked before
their widths are compared: a resolved nominal gap gives strict ordering,
and a positive reference lower bound controls the ratio error. The nominal
source ratio is not substituted for either actual profile width. A separate
eight-theorem bounded-profile client audits three public paper-API uses and
retains a nonzero ratio error. No exact experimental linewidth, crossing
stability of the full coherent response, or historical error bar is inferred.
This additional single-paper validation vocabulary has not been promoted
into the common spectroscopy route.

The drive-free access branch distinguishes the intermediate mean splitting from
the interaction-region splitting, retains the still-required transverse
uniformity, and records the shielded-region measurement as proposed rather
than performed. Countermodels independently erase each physical premise and
epistemic contexts reject sign determination, single-species isotope
assignment, exact display arithmetic, perfect calibration, single-velocity
averaging, calculated interpolation, conflated linewidth coefficients,
completed proposed applications, and ontology inferred merely from access.
