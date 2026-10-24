# Solitary Traveling Wave

`PhysicsLogic/Framework/SolitaryTravelingWave.lean` is the narrow stationary
solitary-wave route independently realized by Korteweg and de Vries 1895 and
Zabusky-Kruskal 1965.

A valid physical description selects a nonlinear dispersive equation, a
stationary moving frame, and a pulse approaching a background. A paper-local
calculation reduces the equation, constructs a localized pulse with selected
amplitude and width, establishes that its amplitude is nonzero contrast with
the selected background, and separately obtains amplitude-width and
amplitude-speed relations. A further interpretation identifies the
nontrivial pulse as a shape-preserving solitary traveling wave.

The proof-free `SolitaryTravelingWaveModel` retains eleven selected indices
and all eleven relation families used by the route. The indices are the
description, system, equation, reduced equation, pulse, frame, background,
amplitude, width, speed, and regime. The relations record validity,
description of the system, nonlinear dispersion, frame selection, the
asymptotic background condition, nonzero pulse-background contrast,
stationary reduction, localized-profile construction, both parameter
relations, and shape preservation.
The paper-local context owns all eleven selected values as well as the eleven
relation families. `SelectedSolitaryTravelingWaveSemanticsAt` therefore states
equality with one exact context-selected model.
`SelectedSolitaryTravelingWaveSetupAt` adds the actually inhabited equation,
moving-frame, and asymptotic-background setup. Grounding requires this stronger
setup proposition and exposes it again; exact record identity alone is not
enough. Mutation countermodels show that changing any selected value or any
relation invalidates the certificate, so none of the twenty-two model
components is inert.

`EstablishedSolitaryTravelingWaveAt` is output-led: it is definitionally the
exact selected semantics together with
`NonvacuousSolitaryTravelingWaveAt`. Thus the actual setup, stationary
reduction, nontrivial localized profile, width relation, speed relation, and
shape-preserving conclusion all hold together at one proof-free model. The
implication-valued calculation contracts are reconstructed from those outputs
when a route view is needed; they are not stored as the established result. A
finite positive model shows that changing any selected value or relation
destroys that direct result, not merely record equality.

## Derivational Reduction

The framework now maps the shared route to the mature
`ReductionAndEmergence.RealizationContext` without identifying reduction with
emergence. `FullDispersiveWaveDescription` retains the selected physical
description, nonlinear equation, pulse ansatz, moving frame, background, and
regime. `ReducedSolitaryProfileDescription` retains the reduced equation and
the calculated pulse parameters. `ShapePreservingPulseBehavior` retains the
paper-local physical endpoint.

Realization requires the actual wave setup and performed stationary
reduction. Micro support separately requires a nontrivial localized profile,
including nonzero background contrast, plus both amplitude-width and
amplitude-speed relations. Macro exhibition requires the shape-preserving
interpretation. A completed result establishes all three and a checked
derivation bridge. Korteweg-de Vries and Zabusky-Kruskal independently expose
this proposition from their own established routes.

The raw applicable route now realizes the ordinary derivational reduction
directly, before an established endpoint is formed. A stronger
`SolitaryWaveDerivationSourceConstraint` pairs the exact stationary
construction with a typed paper-local derivation and its proposition-valued
realization relation. Korteweg-de Vries instantiates it with the physical
long-wave setup, successive-approximation deformation-equation calculation,
and stationary-profile calculation. Zabusky-Kruskal instantiates it with the
selected KdV setup, stationary substitution and isolated-profile calculation,
and shape-preserving interpretation. Both source-sensitive reductions expose
the same selected pulse phenomenon without identifying those derivations. Each
also exposes its derivation relation and conservatively entails the ordinary
solitary-wave reduction after erasing only that provenance.

## Structural Explanation

The same complete route now realizes a separate typed structural explanation.
`StationaryNonlinearDispersivePulseConstraint` retains the exact description,
system, full and reduced equations, pulse, moving frame, background,
amplitude, width, speed, and regime. It stores no proof. Constraint
satisfaction requires exact model selection and the complete applicable
stationary route.

`LocalizedShapePreservingPulsePhenomenon` is a distinct output type. Its
occurrence requires a genuinely nontrivial localized profile, including
nonzero background contrast, both amplitude-parameter relations, and the
shape-preserving conclusion. Thus neither a bare shape label nor an
unindexed terminal pulse can serve as its own explanation. The generic
applicable route directly executes the reduction, profile, width, speed, and
interpretation contracts to necessitate this phenomenon; it does not consume
an established endpoint. The output-led established result separately
reconstructs the same explanation through its recovered route.

A source-sensitive refinement reuses
`SolitaryWaveDerivationSourceConstraint` and pairs the same selected
stationary construction with one typed paper-local derivation and its
proposition-valued realization relation. Korteweg-de Vries supplies
`.longWaveSuccessiveApproximationAndStationaryProfile`; Zabusky-Kruskal
supplies `.stationarySubstitutionAndIsolatedPulseCalculation`. Each paper
adapter first reconstructs raw route applicability from that source token and
only then invokes the generic source-explanation theorem. The resulting
source-sensitive explanation exposes its derivation and conservatively entails
the ordinary structural explanation after provenance is forgotten.

A finite countermodel makes the nontrivial profile, width relation, speed
relation, and shape-preserving output all true while declaring that the
selected equation is not nonlinear dispersive. The phenomenon obtains, but
route satisfaction and structural explanation both fail. Korteweg-de Vries
1895 and Zabusky-Kruskal 1965 independently expose the positive explanation
from their own granular inputs.

A separate converse model retains the completed solitary-wave endpoint,
reconstructed route, ordinary derivational reduction, and ordinary structural
explanation while making the source-derivation relation false. It has neither
source-sensitive derivational reduction nor source-sensitive structural
explanation: endpoint agreement cannot manufacture source provenance.

The Korteweg-de Vries adapter constructs the model from its positive
stationary branch and paired long-wave/stationary regime. The
Zabusky-Kruskal adapter constructs it from the isolated KdV pulse that
precedes the numerical pulse-train experiment. Each adapter proves exact
semantic retention and constructs the direct established result from paper-
local setup and outputs. Independently, the source adapters construct the
generic route directly from raw calculations before invoking the source-
sensitive reduction and source-sensitive structural-explanation theorems. Their paper-local
analytic and computational routes, equations, media, regimes, and
interpretations remain distinct.

The neutral shared inference does not define cnoidal waves, capillary
polarity, interacting solitons, elastic collisions, phase focusing,
recurrence, integrability, inverse scattering, or a generic soliton ontology.
Countermodels also
show that old profile, width, speed, and shape labels do not exclude a
constant-background profile without the explicit contrast proposition, and
separate setup, reduction, profile construction, both parameter relations,
shape-preserving interpretation, and theory/model/world grounding. A grounded
model with a valid setup but no reduction still has no technical route. A
separate false-setup model makes every implication-valued calculation
vacuously true, but it can be neither grounded nor established.
The constant-background countermodel also has a shape label and full/reduced
realization but lacks micro support, while the no-interpretation countermodel
has realization and profile support but lacks macro exhibition. Neither
realizes the direct derivational reduction.

## Original-Source Physical Controls

Separate proof-free source readouts preserve physical distinctions that do
not become premises of the neutral solitary-wave inference. Korteweg and de
Vries retain depth `l`, density `rho`, gravity `g`, surface tension `T`, and
the signed coefficient `sigma = l^3/3 - T l/(rho g)`. Positive `sigma`
supports an elevation pulse with `amplitude * width^2 = 4 sigma`; negative
`sigma` supports a capillary depression instead. Both source witnesses retain
the exact threshold `criticalDepth^2 = 3 T/(rho g)` and an actual
real-valued `sech^2` profile function; a Boolean profile label is not
sufficient. They keep the same fluid density, gravity, and surface tension
while selecting distinct depths on opposite sides of the common threshold.
The depression witness has its full negative profile, a strictly negative
peak, a zero asymptotic background, and the independently checked
amplitude-width relation. These are Korteweg-specific physical controls,
not premises imposed on the independent Zabusky-Kruskal route. The
shallow-water successive approximation is not promoted to an exact solution
of the full Euler equations.

Zabusky and Kruskal retain the normalized evolution
`u_t + u u_x + delta^2 u_xxx = 0`, the period-two initial profile
`u(x,0) = cos(pi x)`, and the independently selected isolated-pulse relations
`amplitude * width^2 = 12 delta^2` and `speed = background + amplitude/3`.
Eight pulses are observed but only seven receive the quantitative comparison.
The numerical momentum check is exact in the represented calculation, while
the energy check is accurate to five digits and retains a nonzero drift.
A close profile return does not establish exact full-state recurrence,
resolve the close-interaction mechanism, prove complete integrability, or
exclude eventual thermalization.

Additional inhabited mutations erase the critical depth, alter the depression
threshold, move the depression into the elevation regime, replace its actual
profile with a zero function, and change its width. Existing inhabited
mutations separately erase capillarity, change the
dispersion coefficient, flatten the pulse, reverse the depression, remove a
KdV term, change the period or cosine phase, alter either pulse relation or
the comparison count, and promote finite-accuracy or open-ended conclusions
to exact claims. The resulting failures are audited independently of the
neutral shared route.
