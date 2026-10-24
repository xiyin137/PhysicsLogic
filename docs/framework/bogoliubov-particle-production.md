# Bogoliubov Particle Production

`PhysicsLogic/Framework/BogoliubovParticleProduction.lean` captures the
particle-production route independently realized by Parker 1969 and Hawking
1975.

The selected proof-free context owns six physical indices: an incoming state,
incoming and outgoing modes, an outgoing number operator, paper-local
negative-frequency mixing data, and a paper-local outgoing occupation. It
also retains exactly the seven proposition-valued relation families used by
the route, and constructs one `selectedModel`. Applicability first requires an
exact selected-semantics certificate identifying a candidate with that unique
context-owned model, and then requires:

1. an incoming-vacuum setup;
2. an outgoing-mode expansion carrying the selected mixing data;
3. nonzero negative-frequency mixing;
4. representation of the selected number expectation by the selected
   occupation;
5. a paper-local calculation equating that occupation with the norm of the
   mixing data;
6. a separate calculation deriving positive occupation; and
7. a paper-local interpretation of positive represented occupation as
   particle production.

The established result is output-led: exact selected semantics together with
`NonvacuousBogoliubovParticleProductionAt`. It stores the actual vacuum,
mixing, occupation, positivity, and production facts, not the
implication-valued positivity and interpretation functions. Checked
eliminators reconstruct both functions and the complete route. Its twelve
shared claims make model retention, coefficient, occupation, calculations,
interpretation, and conclusions independently auditable.

Theory/model/world membership requires
`SelectedBogoliubovProductionSetupAt`: the exact context-selected model and
an actual incoming vacuum for its selected incoming mode. The generic
grounding constructor additionally consumes paper-local theory use, world
representation, and conditional claim-transfer bridges. It assumes no mode
mixing, nonzero coefficient, represented occupation, norm relation,
positivity, particle interpretation, route, or established production.

The model-native `NonvacuousBogoliubovParticleProductionAt` proposition is the
direct realized stopping point. It requires the actual incoming vacuum,
outgoing-mode expansion, nonzero negative-frequency mixing, represented
occupation, occupation-norm relation, positive occupation, and produced-
particle conclusion at one proof-free model. The established route projects
to it through
`established_production_exhibits_nonvacuous_bogoliubov_particle_production`;
the implication-valued positivity and interpretation contracts cannot make it
true when the incoming-vacuum setup is absent.

## Structural Explanation

The complete route now realizes a typed structural explanation of the narrow
mode-mixing inference. `VacuumModeMixingConstraint` is proof-free and retains
the selected incoming state and mode, outgoing mode and number operator,
negative-frequency mixing datum, and outgoing occupation. Satisfaction
requires the exact context-selected model and the complete incoming-vacuum,
mixing, representation, norm, positivity, and interpretation route.

`VacuumToOutgoingParticleProductionPhenomenon` is a distinct type that omits
the mixing datum. Its direct occurrence requires the actual incoming vacuum,
representation of the selected outgoing number expectation, positive outgoing
occupation, and the produced-particle interpretation. Thus nonzero mixing and
the occupation-norm calculation belong to the explanatory constraint rather
than being repeated in the phenomenon. The applicable route necessitates this
phenomenon, and the output-led established result reconstructs the same
explanation through its recovered route.

A finite converse model has an incoming vacuum, represented positive outgoing
occupation, and declared produced particles, but no Bogoliubov expansion of
the selected outgoing mode from the incoming mode. The phenomenon obtains
while route satisfaction and structural explanation fail. Parker and Hawking
independently expose the positive explanation from their source-local inputs.
This is not a shared spacetime mechanism: expansion dynamics, collapse, ray
tracing, horizons, and particle-description selection remain paper-local.

The stronger source-sensitive explanation retains why the route holds.
`VacuumModeMixingSourceConstraint` pairs the exact selected production model
with a typed paper-local derivation and an independent proposition-valued
realization relation. Parker's token is
`canonicalModeTransformationVacuumAndCreationCoefficientOccupation`; it is
realized by his canonical Bogoliubov setup, the narrowed
`SharedBogoliubovProductionCalculation`, and observation-time particle
interpretation. Parker's full calculation entails that narrowed source, but
its vacuum-persistence, pair-statistics, stimulation, and density outputs do
not enter the source-sensitive shared explanation. Hawking's distinct token is
`asymptoticModeExpansionVacuumAndBetaRowOccupation`; it is realized by his
semiclassical result, asymptotic collapse setup, beta-row calculation, and
future-null-infinity interpretation. Hawking's later backward ray trace,
thermal spectrum, greybody factor, and evaporation route are not inputs.

The generic source theorem consumes the realized token and the raw applicable
route directly. It does not consume an established, nonvacuous, or ordinary
explanation endpoint. The source explanation now has checked eliminators for
both its derivation witness and its ordinary structural explanation: forgetting
provenance retains the same selected vacuum-mode-mixing route and particle-
production phenomenon. A finite provenance countermodel retains the complete
route, established production, ordinary structural explanation, and the
entire particle-production phenomenon while interpreting the independent
source relation as false. It therefore has no source-sensitive explanation:
common particle-production content does not identify the papers' derivations.

Parker's expanding-universe calculation and Hawking's collapse/ray-tracing
calculation remain distinct paper-local mechanisms. In Parker's original
article, equations (13), (28), and (39)-(40) give the Bogoliubov
transformation, equation (46) fixes the incoming vacuum, and equation (52)
relates the mode occupation to the squared norm of the creation coefficient.
In Hawking's original article, equations (2.5)-(2.8) give the in/out mixing,
equation (2.9) fixes the incoming vacuum, and equation (2.10) gives the
outgoing occupation as the summed squared norm of one beta row. Each adapter
uses the named model selected by its context, proves a
`bogoliubov_particle_production_model_retains_paper_semantics` theorem by
reflexivity, uses that theorem in route applicability, and transfers every
retained claim to its selected theory and represented spacetime through
explicit grounding. Parker's
`parker_bogoliubov_route_exhibits_nonvacuous_shared_particle_production`
anchors the direct projection to journal pp. 1061-1062, equations (39)-(40),
(46), and (52). Hawking's
`hawking_collapse_route_exhibits_nonvacuous_shared_particle_production`
anchors it to journal pp. 206-207, equations (2.5)-(2.10). Neither adapter
identifies the selected creation coefficient with the beta row or imports the
two papers' particle definitions into the shared component.

The framework now has an explicit composition boundary with
`Paradigm/ParticleContent.lean`. A completed technical route implies
`DescriptionRelativeParticleContent` only after a client supplies one actual
system, two distinct applicable particle descriptions, and four bridges from
the retained incoming-vacuum, number-representation, positivity, and
produced-particle facts to the paradigm relations. These are theorem
hypotheses, not fields smuggled into the technical model. Parker instantiates
the descriptions as initial and observation-time particle operators for the
same scalar field. His selected incoming and outgoing technical modes may be
the same mode; description distinctness comes from the temporal operator
roles and the Section E physical-selection premise. Hawking instead
instantiates asymptotic incoming and outgoing descriptions of the same
quantum field, with his emission interpretation supplying outgoing
nonvacuum status. Thus modes are never silently retyped as descriptions.

A checked finite countermodel completes the selected Bogoliubov route and
supplies applicable distinct descriptions plus positive occupation, while
declaring the state vacuum under both descriptions. It proves that neither
the calculation nor positivity can manufacture the missing semantic bridges.

The component does not define Fock space, a preferred particle operator,
adiabatic vacua, horizons, thermality, greybody factors, stress tensors,
backreaction, or cosmological field equations. Countermodels show separately
that an expansion does not supply nonzero mixing, a norm relation does not
supply number-expectation representation, nonzero mixing plus a norm relation
does not by itself supply positivity, positive occupation does not supply its
particle interpretation, completed production does not supply grounding, and
declared theory/world claims do not reconstruct the technical route. Exact
selection with a false incoming-vacuum premise cannot be grounded. A
complementary countermodel grounds an inhabited vacuum setup while the mode
expansion, complete route, and direct production result are false. Declaring
every theory and world claim true likewise does not reconstruct that route. A
thirteen-component mutation audit separately changes each of the six indices
and seven relation families, proving that every change fails the original
context's exact semantics. A separate finite witness realizes the complete
route with an actual incoming vacuum, nonzero mixing datum, represented
positive occupation, and produced-particle conclusion. Its implication-valued
positivity and interpretation steps are therefore exercised on true inputs.
It now also realizes the direct nonvacuous proposition. Direct activity
theorems additionally show that every selected index and every relation family
destroys that completed proposition, rather than merely changing the model
record.

The two paper-local countermodel families now also carry physical content.
Parker's reduced formula witnesses retain nonnegative coefficient norms,
occupation and density data, a positive scale factor, nonzero operator
components, and a unitary-conjugated selected annihilator while falsifying
the displayed normalization, occupation/density, or operator/coefficient
equations. His logical cautions separately retain a normalized zero-mixing
expansion, a finite adiabatic error bound with changed occupation, the
canonical commutator and a positive represented occupation against a
non-minimizing operator, one zero-creation species against another with
nonzero mixing, feedback-reduced creation against a nonzero Friedmann
residual, and bounded/nonzero-spin conformal no creation against the minimal
scalar and arbitrary-expansion branches.

Hawking's reduced witnesses retain the positive ray-trace domain and
post-escape support while falsifying the affine relation, the positive
thermal/greybody domain while falsifying the coefficient ratio and Bose
occupation, and the exact exponential horizon relation while withholding a
positive-width high-frequency packet. They separately retain a zero-beta
incoming-vacuum expansion and stationary metric without collapse mixing, a
balanced positive/negative-energy pair picture without the Bose calculation,
two distinct local energy-density distributions with the same positive
integrated flux, the large-mass/time-scale quasi-stationary regime against
Planckian curvature, and positive thermal emission against a negative total
entropy change. These are paper-local non-implications, not additional
shared Bogoliubov axioms.
