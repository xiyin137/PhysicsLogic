# Spacetime, Covariance, Background, and Equivalence

This source map records why the shared propositions are separate. The formal
content is in `Philosophy/Covariance.lean`,
`Paradigm/SpacetimeAndBackground.lean`, and
`Paradigm/EquivalencePrinciples.lean`.

## Primary-source anchors

### Einstein 1905

The same event is assigned coordinate tuples in the stationary and moving
inertial frames. The neutral frame adapter preserves the event as the physical
referent while retaining both frame-indexed coordinate assignments. It does
not identify either frame with an epistemic agent, conscious observer, or
measuring apparatus. The completed Lorentz route also supplies one admissible
transformation that actually relates those frames, so Einstein's universal
relativity postulate realizes nonvacuous rather than empty-scope law
covariance. The law-form adapter and the physical-redescription adapter are
separate Lean structures: the first knows only admissibility, reexpression,
and law satisfaction, while the second knows only admissibility,
reexpression, and representation of a physical situation.

### Minkowski 1908

Minkowski's finite-c group calculation likewise retains natural-law
covariance together with one admissible finite-c transformation relating his
two selected reference systems. This independently realizes the same neutral
nonvacuous covariance proposition without identifying Minkowski's quadratic
form, group calculation, or world-postulate interpretation with Einstein's
paper-local derivation.

### Einstein 1911

Einstein begins from the observed common acceleration of freely falling
bodies and compares a homogeneous gravitational field with a uniformly
accelerated frame. He then extends the equivalence hypothesis from mechanics
to all local physical processes and derives consequences for clock rates and
light. The Lean layer therefore does not identify test-body universality,
local Lorentz invariance, and local position invariance.

The common-acceleration premise is represented body by body: two distinct
free bodies are available for comparison, and every pair in the selected
class has the same free-fall result. This realizes a nonvacuous
weak-equivalence proposition. It does not manufacture the subsequent
all-process hypothesis from free fall alone. Nor does one gravitational-frame
versus accelerated-frame comparison supply the modern distinct-frame and
distinct-place nongravitational experiment scopes used below for nonvacuous
local Lorentz and local position invariance.

### Einstein 1916

The paper separately argues for generally covariant law form and introduces
metric components governed by gravitational field equations with material
energy as a source. The Lean layer records covariance and dynamical geometry
as distinct propositions connected only by declared bridges. Its covariance
adapter, background-structure adapter, and source-response adapter are now
separate exact structures; none supplies either of the others by projection.

Its pp. 772-773 free-fall argument is represented at two levels. The
universal composition-independence law remains nameable, while a separate
paper-local setup supplies two distinct test bodies in one actual trial and
region. Together they realize the same nonvacuous weak-equivalence proposition
as Einstein 1911. The shared projection then exhibits those bodies, the trial,
and their equal fall results. This does not infer local Lorentz invariance,
local position invariance, or a full Einstein-equivalence package.

### Hughes, Robinson, and Beltran-Lopez 1960

The paper tests one selected galactic `P2` anisotropy model with independent
atomic and nuclear-resonance routes. The chlorine route requires the
Atomichron reference, proton field stabilization, a sidereal scan, a null
frequency record, and a model calculation before producing a finite bound.
The lithium-7 route separately requires its spin assignment, single-line
record, expected instrumental width, excess-width limit, and nuclear model
calculation. An oxygen transition comparison is retained as an independent
assessment rather than folded into either route.

The final proposition excludes anisotropy above the reported bound only for
the selected model and regime. It explicitly denies that exact mass isotropy
has been established and retains other angular dependences, arbitrary
preferred directions, and improved sensitivity as open scope. Its adapter
realizes evidence support for a bounded model only through a declared bridge;
support for the encompassing Machian theory requires a second explicit
transfer. No modern local-Lorentz or Einstein-equivalence result is inferred.

### Pound and Rebka 1960

The reported gravitational-redshift experiment keeps its source, absorber,
detector, vertical baseline, opposite-Doppler calibration, temperature
correction, monitor, interchange test, and close-baseline offset control
distinct. Upward and downward records yield corrected shifts. Their reversal
difference isolates gravity only under the paper's explicit premise that the
inherent source-absorber offset is unchanged by inversion.

The observed two-way shift, its uncertainty, the independently calculated
Einstein prediction, their finite-uncertainty agreement, and the reported
ratio remain separate propositions. An interpretation bridge yields a
qualified gravitational-frequency-shift result, while the paper's stated
precision limitation remains visible. The shared evidence adapter supports
the selected terrestrial redshift model; reaching a gravity theory requires
an explicit model-to-theory transfer. One controlled redshift result is not
promoted to exact local position invariance or a complete equivalence
principle.

### Rosen 1940

Rosen introduces a flat metric alongside the usual gravitational metric and
writes covariant tensor equations using both. In part II he considers the
flat metric as physically real while retaining the gravitational metric as a
field governed by the provisionally retained Einstein equations. The active
paper formalization keeps the Part I formal auxiliary status separate from
the Part II physical reinterpretation. It then derives covariant law form, a
fixed dynamically relevant physical background, a distinct dynamical metric,
and failure of background independence. Rosen's scoped test agreement does
not identify the two interpretations, and his absolute-frame prediction does
not discharge the explicitly deferred Miller analysis.

### Nordtvedt 1968

Nordtvedt assumes geodesic motion only for sufficiently small mass elements,
then calculates rather than presupposes the external motion of massive
self-gravitating systems. The active paper formalization keeps this logical
gap explicit, represents the operational mass-ratio calibration, separates
the two stationary metric-coefficient cancellations, and records the
Brans-Dicke failure of one cancellation. Its virial sphere route supplies a
theory-discriminating massive-body test, while its nonstationary route
retains oscillatory terms with zero period average and leaves their
coordinate-independent interpretation open. A separate source-mapped route
uses the paper's equation-(3) acceleration/response bridge to derive an
actual Brans-Dicke test-body/massive-body fall-result mismatch. The shared
strong-equivalence predicate consequently composes an
`ExtendedFreeFallContext`, which extends an independently meaningful
test-body `FreeFallContext`, with separately typed nongravitational and
gravitational local-experiment contexts. It requires universal free fall over
the combined test-body and self-gravitating-body scope, including their
cross-comparison, together with local gravitational-experiment invariance. It
does not import the paper-local calculations that establish selected cases or
force those physically different clauses to share types.

### Eardley 1975

Eardley's second compact-binary effect supplies a different failure mode.
The paper calculates a true cyclic change of the pulsar period as the local
scalar gravitational field changes between periastron and apastron. The
active adapter retains one gravitational clock, two distinct orbital places,
a local pulsar frame at each place, and unequal true clock results. The paper
adapter therefore inhabits only `LocalGravitationalExperimentContext`; it
contains no dummy nongravitational experiment, relative-frame relation, test
body, or trial. This realizes `LocalGravitationalExperimentVariation` and
refutes strong equivalence through its local gravitational-experiment clause.
The direct
timing degeneracy and conditional orbital-phase-correlated residual remain
separate, so the physical clock variation is not upgraded to a direct
observation. Nor is it recast as Nordtvedt's test-body/massive-body free-fall
comparison.

## Checked distinctions

- universal covariance can hold when there is no admissible redescription;
  substantive law covariance therefore also records an actual transformation
  between two descriptions;
- Einstein 1905 and Minkowski 1908 independently realize that nonvacuous
  covariance scope;
- even nonvacuous covariance preserves law satisfaction but does not identify
  the physical situations represented by two descriptions;
- physical interpretation of a redescription does not by itself supply law
  covariance, and law covariance does not supply physical interpretation;
- frame-indexed coordinates can vary while retaining one physical referent,
  and a reference frame is not definitionally an observer role;
- the former broad context combining law covariance, physical representation,
  and observable values is archived; no active paper pair currently earns a
  generic observable-agreement extension;
- local inertial behavior can coexist with detected global curvature;
- general covariance does not imply background independence;
- physical background structure does not itself supply covariance or source
  response, and a vacuum background route need not invent either payload;
- absence of a fixed physical background is not background independence when
  no dynamical physical structure is witnessed;
- existence of a dynamical structure is not background independence when a
  fixed dynamically relevant physical structure also remains;
- source-responsive geometry requires an explicit field-equation bridge;
- a conditional weak-equivalence formula can hold on an empty or singleton
  test-body class, so physical realization additionally records a
  distinct-body comparison and an inhabited trial scope;
- Einstein 1911 and Einstein 1916 independently realize that nonvacuous weak
  principle;
- universal local Lorentz and local position clauses can hold with no
  nongravitational experiment, or with one experiment but only one usable
  frame and place; their nonvacuous forms therefore require respectively a
  distinct-frame comparison and a distinct-place comparison;
- nonvacuous Einstein equivalence bundles those two witnessed local
  comparisons with nonvacuous weak equivalence; no active paper currently
  realizes that complete shared package or the strong-equivalence package;
- a finite upper bound for one selected galactic `P2` anisotropy model does
  not establish exact isotropy, unrestricted local Lorentz invariance, or an
  Einstein-equivalence package; Hughes, Robinson, and Beltran-Lopez 1960
  realizes this bounded scope while retaining untested angular dependences;
- finite-uncertainty agreement between a controlled redshift measurement and
  the selected Einstein prediction does not establish exact local position
  invariance; Pound and Rebka 1960 retains the inversion-stability premise,
  uncertainty, and precision limit;
- in both experiments, evidence supports the selected model only through a
  declared bridge, and reaches a containing theory only through a further
  explicit transfer;
- weak equivalence does not imply Einstein equivalence;
- Einstein equivalence does not imply strong equivalence without the added
  combined self-gravity and gravitational-experiment scopes;
- the universal strong-equivalence conjunction can hold with no
  self-gravitating body and no gravitational experiment; its nonvacuous form
  requires an actual test-body/self-gravitating-body trial and an actual
  gravitational experiment at two distinct places;
- a finite model realizes every nonvacuous weak, local nongravitational,
  extended free-fall, and local gravitational comparison, establishing that
  the strengthened package is jointly satisfiable;
- a witnessed test-body/self-gravitating-body fall-result mismatch refutes
  combined free-fall universality and therefore strong equivalence; Nordtvedt
  1968 realizes this failure for its selected Brans-Dicke comparison;
- a witnessed place-dependent local gravitational experiment separately
  refutes local gravitational-experiment invariance and therefore strong
  equivalence; Eardley 1975 realizes this route through its true pulsar-clock
  variation between periastron and apastron;
- local gravitational-experiment variation can coexist with Einstein
  equivalence, because the latter concerns weak equivalence and local
  nongravitational experiments rather than the added gravitational scope;
- test bodies and self-gravitating bodies may each fall universally within
  their own class while disagreeing across classes, so those two separate
  principles do not establish strong equivalence; the finite model also
  shows that nonvacuous weak equivalence can coexist with such a cross-scope
  violation.
