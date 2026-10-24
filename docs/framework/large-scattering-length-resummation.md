# Large-Scattering-Length Resummation

`PhysicsLogic/Framework/LargeScatteringLengthResummation.lean` is earned
independently by Kaplan-Savage-Wise 1998 and
Bedaque-Hammer-van Kolck 1998.

The shared route selects a low-momentum large-length regime, requires a
paper-local calculation showing the need to resum the selected leading
two-body contribution, performs the all-order resummation, and separately
recovers the selected low-energy target.

KSW realizes this with PDS bubble-chain resummation in the two-nucleon
sector. Bedaque-Hammer-van Kolck realize it through the dressed two-body
sector used by their three-body analysis. Subtraction schemes, cutoffs,
dibaryon notation, three-body counterterms, fitted data, and source amplitude
normalizations remain paper-local.

## Controlled error propagation

For real phase functions the exact identity is
`|f(K1,k)-f(K2,k)| = |K1-K2|/(|K1-i k| |K2-i k|)`.
At `k >= k_min > 0`, a supplied phase bound `|K1-K2| <= e`
therefore gives amplitude error at most `e/k_min^2`. Positive momentum
excludes a zero denominator but does not provide a uniform threshold bound.

`phaseApproximationContext` evaluates actual real functions on a selected
positive-momentum band. Its mapped amplitude context uses `1/(K-i k)`,
not a renamed scalar. Two phase comparisons compose with budget `e1+e2`
before the conditioned readout. A checked theorem extracts an actual
momentum and both nonvacuous elastic amplitudes. This is elastic kinematics,
not a claim that every real function is realizable by a finite-range potential.

The KSW client uses its actual bubble formula, real nonzero contact, and
reduced normalization. The BHvK client consumes its recovered leading
amplitude after external-line attachment. Both need an explicit remainder
bound; the new estimate does not prove EFT power counting, convergence,
cutoff suppression, or three-body accuracy.

The independent consumer uses `K0=-1/8`, `K1=K0+k^2/2`, and
`K2=K1+k^4/4` on `[1/4,1/2]`. It computes phase budgets
`1/8` and `1/64`, rejects the unchanged `1/8` combined tolerance,
and derives the combined amplitude bound `(9/64)/(1/4)^2`. A family
of constant inverse scattering lengths also proves the absence of a uniform
error factor as the selected momentum tends toward zero. It does not assign
a nonanalytic `K(k)=k` to one fixed finite-range system.

## Actual elastic amplitude

The `ElasticSWave` namespace supplies the independently shared reduced
amplitude `f = 1/(K - i k)`, where the real `K` is `k cot(delta)`, and the
actual scalar `S = 1 + 2 i k f`. Lean proves unit norm and, at positive
momentum, its equivalence to `Im f = k |f|^2`. The contact form also handles
a vanishing interaction without pretending its inverse amplitude is finite.
The effective-range expansion and its neglected terms are not identified
with an exact polynomial `K`.

KSW's actual printed equation-(5) complex bubble sum, real elastic contact, and
equation-(6) normalization now imply scalar unitarity. The phase-readout
identification remains an explicit source input, and the inverse-amplitude
formula is used only at nonzero contact. BHvK independently retains the
literal regulated square-root propagator and an actual one-sided on-shell
limit. Lean proves that the `-i epsilon` prescription gives the lower
square-root boundary and that external-line normalization cancels the
auxiliary scale, yielding `f = 1/(-1/a_2 - i k)` at leading order.

Both source-certified routes expose these actual quantities. Inhabited
controls preserve the bubble formula while rejecting elastic unitarity for
a complex contact, distinguish the principal square root on the cut from
its lower-side limit, and retain a correctly dressed propagator whose
unnormalized value is not the physical amplitude. Two different auxiliary
normalizations also give different propagators but the same normalized
scattering amplitude. None of these results supplies effective-range
corrections or the later three-body counterterm by itself.

## First-Order Insertions

`LinearizedOpticalTheoremAt` retains the actual interference term
`Im f1 = 2 k Re(conj(f0) f1)`. A real inverse-range insertion gives
`f1 = -deltaK f0^2`. A real contact insertion instead retains the literal
`-deltaC / (1 + C0(mu + i k))^2` formula in reduced units. Lean derives
the linearized identity from leading elastic unitarity in both cases.

For the amplitude `f0 + epsilon f1`, its exact optical defect is
`-k epsilon^2 |f1|^2`. A nonzero correction at positive momentum therefore
does not give an exactly unitary finite truncation. Separate exact rational
remainder identities expose what is added by resumming an inverse-range or
contact correction. These identities do not justify either resummation as
the physical approximation, nor assert small errors outside a controlled
regime. A concrete two-scale check retains both source amplitude terms and
unitarity of each two-contact resummation while refuting equality of the
resummed amplitudes across scales. Exact unitarity cannot replace
renormalization-scale independence.

KSW's certified mixed-expansion route now uses its actual printed
equation-(13) amplitudes rather than an assignable expansion predicate.
The independent nuclear client derives both terms from the running contacts
in equation (11) and checks this distinction without importing the paper.

## Shared Route

Both adapters expose named exhaustive theory/world transfer certificates for
all retained resummation claims. Each shared context owns five selected
physical objects and derives one exact proof-free `selectedModel` carrying
those objects and all five relation families used by the route:
regime validity, anomalously large scattering length, the resummed-object-
indexed all-orders requirement, production of that object, and recovery of
the target from it. The KSW adapter binds its channel, PDS scale, momentum,
regime, full amplitude, and PDS formula value in a named two-nucleon system.
The Bedaque-Hammer-van Kolck adapter binds a two-boson system, on-shell
momentum, low-energy regime, dressed dibaryon, and leading effective-range
amplitude. Every route-used relation checks equality to the selected
paper-local system. Named retention theorems expose the nucleon or particle
count, channel, subtraction scale or statistics, momentum, and regime. A
candidate can no longer choose these indices for itself. Direct mutation
theorems show that changing any selected object or relation fails the original
context's exact semantics.

The model-native
`NonvacuousLargeScatteringLengthResummationAt` proposition states the
realized stopping point directly: the selected system-momentum pair is
actually valid in the selected large-length regime, all-order resummation is
actually required for the selected description, that description is actually
obtained, and it actually recovers the selected target. The established result
is now output-led: it is exactly the selected-model certificate together with
this direct proposition. Requirement, resummation, and recovery calculation
contracts are reconstructed by theorem rather than retained in the endpoint.
KSW and Bedaque-Hammer-van Kolck each construct this result from their own
paper-local calculations, so matching the five index values is insufficient.

## Derivational reduction boundary

The applicable route now projects to
`LargeLengthResummationDerivationalReductionAt`. Its source description keeps
the selected system, momentum, regime, and resummed object. Its reduced
description keeps the same system, momentum, and regime together with the
selected low-energy target. `ResummedLowEnergyBehavior` pairs the resummed
object with that target without carrying a proof that recovery succeeds.

The realization relation requires the inhabited large-length setup and the
actual all-orders requirement. Source support requires that the selected
resummed description has actually been obtained. Macro exhibition requires
that this description actually recovers the selected target. The derivation
bridge consumes the paper-local recovery calculation; the direct endpoint
also requires one actual selected realization, support witness, and exhibited
behavior, so an implication-only bridge is not counted as reduction.

KSW realizes the projection from pionless PDS validity, the bubble-chain
requirement, PDS loop and all-orders bubble calculation, and the separate
unitarity recovery. Bedaque-Hammer-van Kolck realize it from their short-range
large-length setup and dressed-dibaryon calculation. Neither adapter consumes
the established or model-native terminal resummation endpoint. A countermodel
declares the target recovered while validity is false; macro exhibition holds,
but neither the technical route nor derivational reduction does.

The physical `LargeLengthResummationSourceDescription` above does not by
itself identify how the resummed object was derived. The source-sensitive
projection therefore uses
`LargeLengthResummationDerivationSourceDescription`, which contains the exact
proof-free calculation model and one typed paper-local derivation token. KSW's
`pdsLoopBubbleChainAndUnitarityRecovery` token obtains only from the pionless
and large-length setup, PDS subtraction, bubble-chain requirement, PDS loop,
bubble sum, and unitarity calculation. BHvK's
`dressedDibaryonSelfEnergyAndEffectiveRangeRecovery` token instead obtains
from its short-range large-length setup, resummation requirement, dressed-
propagator calculation, and effective-range recovery. It contains no later
three-body cutoff analysis.

`source_derivation_and_applicable_route_realize_source_large_length_resummation_derivational_reduction`
combines one realized token with the raw applicable route. It computes the
required, obtained, and recovered outputs directly and consumes no established,
nonvacuous, or ordinary derivational endpoint. The source reduction exposes
its derivation relation and conservatively entails the ordinary large-length
reduction after erasing only provenance. The finite countermodel
`completed_large_length_route_without_source_derivation_has_no_source_sensitive_reduction`
has an established resummation, complete applicable route, and ordinary
derivational reduction, but no source-sensitive reduction when the derivation
relation is false. Thus physical completion does not manufacture paper
provenance.

## Structural explanation boundary

The same raw route now has a separate structural-explanation projection.
`LargeLengthResummationSourceDescription` is the proof-free ordinary
constraint, while `ResummedLowEnergyBehavior` is the explained phenomenon.
The model-native
`SelectedLargeLengthResummationRouteApplicableAt` requires exact selected
semantics before it accepts setup, requirement, all-orders resummation, and
recovery calculations. A candidate with copied system, momentum, regime,
resummed-object, and target indices but changed relation families therefore
cannot borrow the selected model's route.

`DirectStructuralLargeLengthResummationExplanationAt` is earned by executing
that model-native raw route directly to
`NonvacuousLargeScatteringLengthResummationAt`; it does not consume the
output-led established result or either derivational-reduction proposition.
`LargeLengthResummationExplanationSourceConstraint` then adds a typed
paper-local derivation and its proposition-valued realization relation.
`DirectSourceStructuralLargeLengthResummationExplanationAt` requires both the
realized source and the same raw route, exposes its derivation, and entails
the ordinary explanation when provenance is forgotten.

KSW's source explanation retains the pionless/PDS setup, bubble-chain
requirement, PDS loop and bubble sum, and unitarity recovery. BHvK's retains
the short-range large-length setup, self-energy requirement,
dressed-dibaryon calculation, and effective-range recovery. A separate
countermodel keeps completed resummation and ordinary structural explanation
true while making the source relation false, so recovered behavior cannot
manufacture either paper's provenance.

The downstream `RenormalizedPrediction` owner can compose this exact child
source explanation with an independently sourced prediction explanation.
That stronger composition also requires a third typed joining derivation:
KSW's pionless PDS amplitude must actually feed its pion-inclusive mixed
expansion, whereas BHvK's dressed two-boson propagator must actually feed the
cutoff-sensitive three-body equation and its equation-(12) running-force
remedy. A finite model retains both source explanations, an inhabited
ordinary composed result, and distinct systems, regimes, and targets but
still rejects source-sensitive composition when the joining argument is
missing.

This is only a selected low-energy derivation. It does not identify the PDS
bubble chain with the dressed dibaryon, reduce a complete nuclear theory,
establish empirical adequacy, imply multiple-realizer universality, or recover
a unique microscopic description.

The paper-local countermodels enforce the same boundary with physical
readouts. KSW retains a positive-scale on-shell PDS loop family and a
nonsingular bubble denominator while the resummed amplitude is wrong; a loop
calculation is not an all-orders amplitude. BHvK retain an on-shell momentum
of inverse-scattering-length order below the cutoff while the strict
intermediate asymptotic window fails. These are source-shaped formula and
domain witnesses, not momentum-role or calculation-name truth tables.

The finite framework audit now realizes the complete physical route rather
than selecting a model for which every premise is false. Its chosen
system-momentum pair is valid, its scattering length is large, all-orders
resummation is required, the resummed description is obtained, and that
description recovers the selected low-energy target. Separate direct-activity
theorems show that changing any of the five selected objects or replacing any
of the five relation families falsifies the complete direct proposition.
Whole-model inequality remains an additional exact-retention check, not the
evidence that the fields have physical semantic force.

Theory/model/world grounding is constructed independently of the technical
route but requires the exact inhabited low-energy large-length setup. KSW uses
its pionless PDS setup, large-length input, and effective-range calibration;
Bedaque-Hammer-van Kolck use the short-range hierarchy and large-length
momentum regime. Neither grounding theorem assumes an all-orders requirement,
resummation calculation, obtained resummed object, or recovered amplitude. A
false-setup model cannot ground. A separate setup-complete grounded model has
no resummation output or applicable route. Another typed countermodel keeps
all three implication-valued calculations vacuously true without setup but
cannot be grounded and does not satisfy the direct result.
