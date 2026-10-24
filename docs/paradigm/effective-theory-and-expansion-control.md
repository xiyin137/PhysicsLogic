# Effective Theory and Expansion Control

The Lean semantics live in `PhysicsLogic/Paradigm/EffectiveTheory.lean`. This
note records their scope; it does not supply any premise used by Lean.

## Composition and readout

`Representation.PredictionContext.mapValues` computes the output prediction
relation from a genuine observable-dependent function. An output prediction
contains its original-value witness; mapping is not assumed invertible.

`controlled_approximations_compose_with_an_explicit_accuracy_rule` combines
approximate-to-intermediate and intermediate-to-target control in one regime
and sector. Its accuracy rule is an explicit theorem parameter, not an
assumed transitivity of a fixed tolerance. Absolute-error clients use the
sum of their two budgets. Restriction to a smaller sector retains a separate
active-target witness, so an empty intersection cannot count as control.

`controlled_approximation_transfers_through_a_stable_readout` preserves that
nonvacuity while requiring a scoped implication between input and output
errors. The library does not infer this implication from valid models or
from an invertible formula alone. Blasius's coefficient-to-squared-time
readout divides error by the absolute acceleration gradient; the nuclear
inverse-amplitude readout divides a uniform phase-error bound by the square
of a positive lower momentum. A comparison to a corrected approximation
still requires a distinct corrected-to-target estimate before composition.

## Distinct propositions

`PowerCountingContext` retains regime-indexed order assignment, physical
suppression, retained terms, resummation, and perturbative treatment. Its
existing countermodel shows that a systematic expansion can resum its leading
sector and therefore need not be uniformly perturbative.

`SoundAt` is the universal conditional suppression law and may hold without
any pair of contributions at strictly different orders.
`StrictContributionComparisonAt` records one selected leading contribution,
correction, and strict order comparison without assuming suppression.
`NonvacuousSoundAt` requires both the universal law and at least one such
comparison; Lean therefore extracts an actual correction suppressed relative
to an actual leading contribution. An empty contribution type satisfies
`SoundAt` but cannot satisfy the strengthened proposition.

`TruncationAssessmentContext` separately records:

- completion of the selected finite-order calculation;
- control of the omitted remainder;
- empirical adequacy of the selected truncation.

`ControlledAt` requires the first two propositions.
`EmpiricallyAdequateButUncontrolledAt` requires a complete calculation and
empirical adequacy together with the negation of remainder control. No fit,
order assignment, or completeness label entails control by itself. Lean
proves that this status excludes `ControlledAt`, and an index-sensitive model
checks that changing either the selected truncation or regime changes control.

The former two-predicate asymptotic-status wrapper and its Boolean examples
have been retired. Only Hohenberg-Kohn used that particular component, so
module-level multi-client coverage did not justify its shared status.
Its replacement is the paper-local `GradientSeries`: actual coefficient
sums, convergence in order at fixed scale, and weighted remainder limits
as scale increases at each fixed order. Concrete series distinguish these
limits and retain nonzero corrections invisible to every inverse-power
coefficient. A second independently source-grounded need is required before
extracting these semantics into the shared layer.

Hohenberg-Kohn now uses the already independently earned finite-truncation
interface instead. Its actual pointwise error bound, identified coefficient
sum, and positive scale establish an inhabited controlled fourth-order
truncation, conditionally on the original asymptotic expectation. The result
is independent of every caller-supplied empirical assessment: it supplies no
empirical-adequacy claim. This is substantive reuse of the existing shared
interface, not extraction of the one-paper series vocabulary.

`PredictiveTruncationContext` combines a truncation assessment with the
regime-, observable-, value-, and accuracy-indexed semantics of
`ScaleAndRegime.ApproximationContext`. Controlled truncation reaches a
controlled prediction only through an explicit
`TruncationAccuracyBridgeAt` for the selected truncation, regime, observable
sector, and accuracy. The controlled prediction also contains an actual
target prediction in that sector; an empty sector or predictionless target
cannot satisfy it. `TruncationAccuracyBridge` is the strictly stronger
uniform claim over every sector that already contains such a target
prediction. Neither bridge is stored as proof data.

`controlled_approximation_contains_matched_prediction` is the positive
nonvacuity theorem: from any controlled approximation it extracts one target
prediction in the selected sector and an approximate prediction related to it
at the declared accuracy.

A finite countermodel realizes the bridge at one declared accuracy while
refuting it at a stricter accuracy. It therefore also refutes the uniform
bridge. A separate countermodel shows that calculation and remainder-control
labels do not supply even the selected pointwise bridge when the predictions
disagree. Foundation-level countermodels separately show why empty sectors
and predictionless targets cannot count as controlled approximations even
though the directional agreement formula would otherwise hold vacuously.

## Primary-source realizations

| Paper | Shared status | Paper-local content retained |
|---|---|---|
| Bethe 1949 and Blatt-Jackson 1949 | controlled selected two-parameter truncation through the repeated effective-range framework | distinct comparison-wave and stationary-variational derivations, calculated small higher-order correction, no shared empirical-adequacy or interaction-shape claim |
| Blatt and Jackson 1949 | controlled selected order-`k^2` truncation and pointwise predictive bridge | exact first two phase coefficients, order-`k^4` remainder, one inhabited low-energy channel-energy sector, exact target phase prediction, controlled phase-function relation |
| Blasius 1908 | controlled selected flat-plate profile truncation | matched near-wall and far-field expansions plus explicit upper/lower profile-error bounds |
| Kaplan, Savage, and Wise 1998 | empirically adequate but uncontrolled selected subleading truncation | complete subleading amplitude, Nijmegen phase agreement, large correction ratio, uncontrolled neglected quadratic terms |
| Hohenberg and Kohn 1964 | conditional controlled fourth-order truncation | paper-local scaled density family and coefficient sums, separate order/scale limits, actual sixth-order remainder, and explicit large-scale expectation; no empirical-adequacy inference |

These adapters use independent fluid, condensed-matter, and
nuclear-scattering source pressure. They share only the logical distinctions.
Their profiles, terms, amplitudes, phase functions, densities, expansion
mechanisms, calculations, and regimes remain paper-local.

Ordonez-Ray-van Kolck 1995 and Epelbaum-Gloeckle-Meissner 1998 independently
realize nonvacuous power-counting soundness using their selected leading
one-pion-exchange and second-order derivative-contact contributions.
Epelbaum-Gloeckle-Meissner 1999 independently retains one-pion exchange at LO
and two-derivative contacts at NLO before importing the result into its NNLO
potential route. The shared effective-interaction framework retains only the
resulting nonvacuous-soundness proposition; all term and order assignments
remain paper-local.

Blasius's later accelerated-start comparison is intentionally not the fluid
`ControlledAt` realization. Computing one correction and reporting an error
of about ten percent appraises one selected prediction but does not bound the
entire omitted remainder. The controlled fluid realization is instead the
flat-plate profile route on original pp. 9-15.

## Regression boundary

The active policy requires the pointwise positive bridge theorem, the
uniform wrapper, countermodels for empirical adequacy without remainder
control, control labels without predictive agreement, and declared accuracy
without stricter-accuracy transfer. It requires every paper adapter listed
above, both clients of the repeated effective-range projection, its
calculated-but-nonsmall countermodel, and the Hohenberg-Kohn source claim
separating finite-scale nonconvergence from author expectation. It also
requires the empty-comparison power-counting countermodel, the three
source-selected nuclear comparisons, and nonvacuous soundness in the shared
effective-interaction model.
