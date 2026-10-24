# Low-Energy Effective-Range Reduction

`PhysicsLogic/Framework/LowEnergyEffectiveRangeReduction.lean` is the narrow
technical component independently earned by Bethe 1949 and Blatt-Jackson
1949.

## Actual Expansion And Error Semantics

The `EffectiveRangeExpansion` namespace supplies the repeated function-level
result of Bethe pp. 39-40, equations (12)-(16), and Blatt-Jackson pp. 19 and
22. The phase function is `F(k)=k*cot(delta(k))`, not the phase angle.
`HasQuarticError` requires one radius `R>0` and coefficient `C>=0` with
`|F(k)-(-alpha+r0*k^2/2)|<=C*k^4` for every `0<k<R`.
`HasFirstTwoCoefficients` requires the actual limit of `(F(k)+alpha)/k^2`
as `k` approaches zero from positive momenta. The constant limit
`F(k) -> -alpha` is derived, not independently required. The kernel-checked
`first_two_coefficients_iff_explicit_limits` preserves the former two-limit
specification for every real function, without assuming its value at zero,
continuity there, analyticity, naturalness, or a higher-order remainder bound.

The checked establishment theorem derives both limits from the uniform
bound. `NonvacuousEffectiveRangeExpansionAt` retains only the bound and
derives those limits; the positive radius supplies a matched physical momentum. Another
theorem proves uniqueness of `alpha` and `r0` for the same phase function.
The scaled observable `F(k)/k^4` realizes the existing approximation
paradigm, whose composition theorem combines independent quartic errors on
the intersection of their positive control intervals.

Bethe's proof-free radial family fixes one potential and one zero-energy
reference across momenta. Its theorem consumes the actual radial equations,
finite Wronskian identities, boundary limits, zero-overlap integral, and a
uniform interior L1 bound of order `k^2`; the phase bound is derived, not
assumed. Blatt-Jackson instead derives its physical-to-trial bound from the
stationary quotient and combines it with the fixed trial's expansion. The
paper-local `SchwingerFunctional.LowEnergy` API delegates to the shared
semantics without changing its existing names. Sharing the error result
does not identify these two derivational mechanisms.

Scalar controls show that exact first coefficients need not supply a
quartic rate and that a controlled expansion need not be an exact
truncation. An independent source-only consumer uses different polynomial
phase functions, proves coefficient uniqueness and nonzero remainders,
and passes the errors through the existing elastic-amplitude API. Equal
coefficients do not fix the full phase or amplitude. At resonance, a
computed amplitude error exceeds the phase-error tolerance; denominator
conditioning cannot be discarded. These are dimensionless diagnostics,
not fixed-potential or empirical realizations. Positive-momentum error
control alone does not establish a complex continuation or bound-state
accuracy.

## Selected Reduction Routes

The proof-free shared model retains five selected physical indices: channel,
zero energy, selected finite energy, regime, and two-parameter law. It also
retains exactly the eleven proposition-valued relation families used by the
deduction: validity, neutral S-wave selection, short-range interaction,
low-energy scope, zero-energy control, scattering-length and effective-range
definition, phase-law output, higher-order calculation and smallness, and
detailed-shape resolution.

The context owns all five physical selections and constructs one unique
`selectedModel`. Exact semantics is equality with that model; a candidate
cannot certify itself by substituting its own channel, energies, regime, or
law.

The route requires an exact selected-semantics certificate before using the
model-local setup and three calculation implications. The reference
calculation returns control of the zero-energy reference together with the
scattering-length definition. The next reduction consumes both and returns the
effective-range definition and phase law as sibling outputs. The framework
therefore exposes a separate
`EstablishedTwoParameterEffectiveRangeLawAt` endpoint before the higher-order
assessment. A checked theorem can later extend it with the calculated small
correction and unresolved detailed shape.

Every completed established result realizes all thirteen shared claims,
including the partial two-parameter endpoint. Model membership and world
representation require exact selected semantics together with the inhabited
low-energy setup. The generic `theory_model_inputs_establish_grounding`
constructor consumes only that selected setup, explicit theory use and world
representation, and conditional claim transfers. It assumes no controlled
reference, two-parameter output, higher-order assessment, technical route, or
established result.

Bethe's exact finite-range comparison identity and controlled interior-wave
replacement remain paper-local. Blatt and Jackson's Schwinger stationary
functional and zero-energy trial-wave error analysis also remain paper-local.
Each paper constructs a named shared model from its own context and proves
exact semantic retention. Their grounding adapters delegate to the generic
constructor using only the paper-local neutral S-wave and finite- or
short-range representation facts; the common framework identifies only the
repeated logical output.

The paper adapters now replay those local mechanisms instead of returning
cached endpoints. Bethe's established law retains an
`EffectiveRangeRouteCalculation`: its first contract derives the controlled
interior replacement from the reconstructed neutral comparison and low-energy
setup, and its second derives the law from that replacement. Blatt-Jackson's
established law retains `ZeroEnergyTrialControlCalculation`, the stationary
reduction calculation, and the identification bridge. Both established
higher-order results retain their calculation and interpretation contracts,
so the shared higher-order route is rebuilt from the shared phase law.

Countermodels separate setup from reference control, reference control from
the two-parameter law, the law from correction smallness, accurate reduction
from potential-shape determination, and technical completion from physical
grounding. One model establishes the two-parameter endpoint while the later
small-correction endpoint is false, making the source order explicit. A false
low-energy setup cannot be grounded; a separate model has grounding while the
first calculated output and complete reduction route are false. A component audit
changes all five indices and all eleven relation families. Every mutation
fails the original context's selected-semantics certificate.

The stronger direct proposition
`NonvacuousEffectiveRangeReductionAt` removes that equality certificate and
requires the complete active route plus the controlled reference, both
parameter definitions, obtained phase law, calculated small correction, and
unresolved interaction shape. A finite inhabited model realizes it. Separate
indexed theorems show that changing any of the five physical selections or
eleven relation families destroys the direct proposition, so no retained
component matters only through record equality. Both papers expose this
proposition from their independently sourced established routes.

The partial endpoint has its own direct audit: all five selected indices and
the eight relation families used through order `k^2` are necessary. These
thirteen parent components are exactly what the downstream bound-state
extraction consumes; the three higher-order/shape relations remain outside
that earlier route.

The complete shared endpoint now also projects into
`EffectiveTheory.TruncationAssessmentContext`. The selected two-parameter law
is the truncation token. Calculation completeness requires the inhabited
order-`k^2` endpoint and the actually calculated higher-order correction;
remainder control requires that correction to be small. Bethe and
Blatt-Jackson independently realize this same `ControlledAt` proposition from
their distinct paper-local calculations. The adapter deliberately makes no
empirical-adequacy claim, and a finite countermodel has the complete
two-parameter law and calculated correction while correction smallness and
therefore truncation control are false.

The same complete route now independently projects into
`ReductionAndEmergence.RealizationContext`. Three proof-free types keep the
short-range source description, two-parameter reduced description, and
controlled phase behavior distinct. Realization requires the inhabited
low-energy setup. Source support requires the calculated zero-energy reference
and scattering-length definition. The derivation bridge applies the
paper-local two-parameter calculation and higher-order assessment; macro
exhibition therefore requires the effective-range definition, obtained phase
law, calculated small correction, and unresolved detailed shape.

`applicable_route_realizes_effective_range_derivational_reduction` consumes
the applicable route directly rather than the established or nonvacuous
endpoint. Bethe and Blatt-Jackson expose separate source-shaped adapters. A
finite model with the order-`k^2` law but a non-small correction has
realization and source support but no controlled macro behavior. A second
model declares every reduced output while validity is false; macro behavior
then obtains without route applicability or derivational reduction. The
projection asserts neither multiple realization nor unique microscopic
recovery.

The stronger source-sensitive projection prevents those two adapters from
becoming interchangeable merely because they reach the same controlled phase
behavior. `EffectiveRangeReductionSourceDescription` stores the exact
proof-free model and a typed paper-local derivation token. Its source-support
relation requires both that token's raw derivation premises and the three
shared calculation contracts. Blatt-Jackson supplies
`stationaryFunctionalAndZeroEnergyTrial`; Bethe supplies
`comparisonIdentityAndInteriorReplacement`. Their source-input theorems begin
with the raw paper setups, calculations, and interpretations, derive the
shared technical route, and invoke the generic source-sensitive bridge without
assuming an established shared endpoint. Each source reduction exposes its
derivation relation and conservatively entails the ordinary effective-range
reduction; the projection applies the retained reference calculation at the
selected setup before forgetting provenance.

A separate structural-explanation layer now keeps the controlled phase
behavior distinct from both established endpoints and derivational-reduction
wrappers. The ordinary constraint is the proof-free
`ShortRangeScatteringDescription`; the phenomenon is
`ControlledEffectiveRangePhaseBehavior`. Satisfaction requires the exact
selected `EffectiveRangeReductionRouteApplicableAt` route, and the phenomenon
requires `NonvacuousEffectiveRangeReductionAt`, so a phase-law label cannot
explain itself. The source-sensitive
`EffectiveRangeReductionExplanationSourceConstraint` adds one typed
paper-local derivation to the same pre-output scattering description.
Bethe's comparison-identity/interior-replacement source and Blatt-Jackson's
stationary-functional/zero-energy-trial source each reconstruct the raw route
before realizing their stronger source-sensitive explanations. The generic
theorems consume neither an established reduction nor either derivational
reduction. Every source-sensitive explanation entails the ordinary one, while
a checked false-source model retains the completed reduction and ordinary
explanation but has no source-sensitive explanation. This explains the
controlled low-energy behavior without asserting unique potential recovery,
empirical adequacy, or a common derivational mechanism.

A finite countermodel has the complete technical route, the direct
derivational reduction, and every completed effective-range output, while its
paper-derivation predicate is false. It therefore has no
`DirectSourceEffectiveRangeDerivationalReductionAt`. This shows formally that
matching low-energy output does not manufacture historical or mechanistic
provenance.

The downstream bound-state framework now preserves this independent parent
history in `SourceSensitiveEffectiveRangeBoundStateExtractionAt`. Bethe's
comparison-identity/interior-replacement source and Blatt-Jackson's
stationary-functional/zero-energy-trial source each require additional
higher-order or shape-control hypotheses that their empirical deuteron
extraction sources do not contain. The composed theorem therefore takes both
source proofs and an independently realized paper-local handoff. Bethe's
handoff retains ground-state radial comparison and his measured triplet
evidence, while Blatt-Jackson's retains analytic continuation, the printed
scattering-matrix pole package, and different measured triplet evidence. A
physical countermodel keeps positive scattering and negative bound-state
energies distinct, both completed child explanations, and qualified
extraction, but rejects composition when that joining derivation is absent.

The paper-local countermodels now preserve the source-level physical
distinctions quantitatively. Bethe's numerical witnesses retain positive
wave-number/cross-section domains and the printed equation-(17) denominator,
distinguish totalized zero-wave-number division from a physical domain, and
separate a nonzero-phase exact cross section from saturation of its
`4 pi / k^2` unitarity maximum. Two further positive-domain witnesses keep
the denominator formula exact while independently falsifying either the
physical `k^2 = k * k` identity or the same-energy `k cot(delta)` readout;
neither can recover the printed `4 pi sin(delta)^2 / k^2` formula. The
source-local theorem proves that saturation occurs if and only if the phase
function vanishes, equivalently `cos(delta) = 0`, and that every nonzero
phase yields a strictly smaller observable. Other witnesses retain
negative bound energy with positive binding momentum and the equation-(19)
range term, an exact comparison identity with a failed range replacement,
experimental tolerances for low-energy fits and shape/curvature resolution,
ordered low/high energies, proton and singlet ranges, force-strength and
range/shape differences, phase-law and unitarity formulas with failed
truncation control, the observed high-energy direction and tensor-opposed
sign, and actual bounded but unequal potentials. The weighted charge
refinement separately tests inverse-radius norms, readout conditioning,
truncation, calibration margins, sign conventions, and common range/shape.
Blatt-Jackson's seven
witnesses retain the continued momentum and printed pole data, a stationary
functional with two trial errors on opposite sides of the exact phase value,
controlled trial-wave/phase errors with a nonzero `k^4` coefficient, equal
low-energy parameters for distinct wells, the triplet relation with an
underdetermined singlet uncertainty, small negative/positive central shape
coefficients with an uncontrolled tensor correction, and successful
shape-conditioned fits without a discriminating signal. No constant
proposition, enum truth table, or assumed countermodel conclusion is used.
