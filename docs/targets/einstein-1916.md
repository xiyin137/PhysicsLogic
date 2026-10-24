# Einstein 1916

## Primary Source

- Albert Einstein, *Die Grundlage der allgemeinen Relativitätstheorie*,
  Annalen der Physik 49 (1916), 769-822.
- `references/paradigm/spacetime/einstein-1916/` contains the original German
  journal scan, provenance, stable download location, and checksum.

The formalization follows the original article rather than a later textbook
reconstruction. Journal pagination is retained in every source-map anchor.

## Target

Parse the paper's principal logical routes:

1. separate the observable-cause criticism of privileged Galilean space from
   the accelerated-frame/free-fall argument;
2. derive the extended relativity postulate and the need for a gravitation
   theory only through those declared physical and interpretive premises;
3. use the rotating-disk rod and clock analysis to reject direct global
   coordinate readings;
4. represent the coincidence argument for generally covariant law form while
   retaining the footnote's one-to-one and continuity conditions on admissible
   coordinate reexpressions without treating them as an exhaustive definition;
5. combine local special relativity, the invariant line element, and the
   tensor calculation to identify the metric's measurement, gravitational,
   and geometrical roles;
6. make explicit that the same metric scheme derives content in two distinct
   domains: line-element and rod-clock geometry, and local free-body motion;
7. derive local geodesic motion and separately retain Einstein's stated
   natural extension to general gravitational fields;
8. construct curvature data and select a vacuum equation that permits
   nonflat vacuum fields;
9. introduce material energy and universal gravitation of energy to propose
   the sourced field equation, explicitly retain its trace-adjusted source
   and the displayed `sqrt(-g) = 1` coordinate condition;
10. retain Einstein's explicit statement that the relativity postulate alone
   does not justify the matter source term;
11. form Einstein's coordinate-dependent total matter-plus-gravity energy
    complex, derive its ordinary divergence equation, record this consequence
    as Einstein's strongest validation of the choice, and separately derive
    covariant matter divergence, gravitational energy-momentum exchange, and
    constraints on material dynamics; separately retain his conditional claim
    that the field equations completely determine a material process when it
    is characterizable by four independent differential equations;
12. specialize the covariant matter-balance equation to a frictionless
    adiabatic fluid using pressure, density, an equation of state, normalized
    four-velocity, and the displayed fluid energy-tensor form, then retain the
    resulting relativistic Euler motion;
13. construct the electromagnetic field from a potential, raise its indices
    with the metric, retain the covariant value-level equations (59), (60),
    (62), (63), (65), (66), and (66a), retain both generalized Maxwell
    systems together with the separate three-dimensional dictionary (61),
    (60b), (64), (63a), and (65a), derive the field-current force density and
    electromagnetic energy balance, then use Einstein's separate
    free-charge/vanishing-force condition to recover the matter balance and
    retain the Maxwell-Poynting limit; separately preserve Einstein's
    statement that relativity does not settle the narrow ontology of matter;
14. impose both weak-field and slow/quasi-static approximations to recover
    Newtonian motion, Poisson gravity, and the coupling identification;
15. derive the first-order static point-mass rod, clock, redshift, light
    deflection, and perihelion conclusions while preserving their distinct
    evidential and calculational status.

## Logical Cautions

- General covariance is not definitionally identified with physical
  equivalence, dynamical geometry, or background independence.
- The coincidence argument ranges only over admissible coordinate
  reexpressions that retain one-to-one correspondence and continuity. Einstein
  leaves further restrictions undiscussed, so these are necessary scope
  conditions rather than a complete definition of admissibility.
- Coordinate labels are not direct global rod and clock readings in the
  rotating system, but locally measured intervals still have physical
  content through the metric.
- Local inertial descriptions do not imply global flatness.
- The geodesic equation in a general gravitational field uses Einstein's
  explicitly qualified extension from the locally reducible case.
- The metric's unificatory role is established from the two local
  calculations and does not erase that qualification by treating the later
  general extension as calculated.
- The vacuum equation does not require the full curvature tensor to vanish.
- Mass-energy and universal gravitation motivate the matter source term, but
  do not uniquely determine its exact form. Einstein's strongest validation
  is the separately demonstrated total-conservation consequence.
- Equation (52) contains a trace-adjusted matter source. Coupling a candidate
  equation to the energy tensor does not by itself supply that adjustment.
- The total conservation equation applies to a coordinate-dependent complex
  combining matter energy with Einstein's gravitational pseudotensor and is
  derived using `sqrt(-g) = 1`. It is not an ordinary coordinate-free tensor
  conservation law.
- Covariant matter divergence is not ordinary matter-only conservation in a
  region exchanging energy and momentum with gravity.
- The field equations constrain material dynamics without further scope, but
  Einstein's stronger complete-determination statement is conditional on the
  material process being characterizable by four independent differential
  equations.
- The relativistic Euler route requires the pressure-density-velocity form of
  the fluid energy tensor, an equation of state, velocity normalization, and
  the covariant matter-balance equation; generic conservation does not by
  itself identify a fluid model.
- The generalized Maxwell route keeps the potential, field strength,
  metric-raised field, current, field-current force density, electromagnetic
  energy tensor, and `sqrt(-g) = 1` coordinate condition separate. The
  covariant formula bundle retains Einstein's printed potential-curl order,
  cyclic derivative identity, double metric raising, current divergence,
  field-current inner product, mixed electromagnetic energy tensor, and
  metric-exchange balance. The implication from equation (59) to equation
  (60) uses explicit derivative extensionality, subtraction, and commuting
  mixed-partials hypotheses rather than deriving calculus from a field label.
  Equations (61), (60b), (64), (63a), and (65a) are retained as the separate
  three-dimensional special-relativistic dictionary rather than being
  conflated with this covariant bundle. The sentence after (64), that the
  primed and unprimed fields agree in the special-relativistic metric case, is
  retained as an explicit conditional.
  free-charge condition is a later, explicit premise: only after its
  force-density-vanishing step does equation (66) recover the matter balance.
  The Maxwell-Poynting comparison is a separate output, not an input to that
  reduction.
  The route does not turn covariance into a settled theory of matter.
- Newtonian recovery requires both weak fields and slow, quasi-static matter.
  Agreement in this limit does not supply light bending or perihelion advance.
- The stellar-redshift consequence is a prediction whose definitive test
  Einstein records as outstanding.
- The perihelion formula is stated in the paper but its detailed calculation
  is referred to Einstein 1915 and Schwarzschild 1916.

## Lean Semantics

`PhysicsLogic/Papers/Einstein1916.lean` defines paper-local coordinate systems,
transformations, laws, situations, regions, metrics, worldlines, bodies,
sources, energy tensors and traces, field equations, coordinate-dependent
total energy complexes, approximation regimes, and phenomena. The structure
contains only physical data and proposition-valued predicates.

Named calculation propositions expose the exact outputs of the reference-
frame assessment, rotating measurement, coincidence-covariance argument,
metric identification, local and general geodesic routes, curvature
construction, vacuum equation selection, sourced-equation proposal,
conservation validation,
hydrodynamic Euler specialization, generalized Maxwell construction, Newtonian
approximation, and static-field calculation.
These implication-valued calculations and assessments are source-supplied
contracts: `SourceMap.lean` introduces them independently, and result steps
apply them to the local setups and certified predecessor outputs they consume.
In particular, `GeneralGeodesicExtension` is not derived from
`LocalMotionResult`; `deriveGeneralMotion` applies that independent
author-qualified bridge to the local result and free-body setup.
The covariance calculation separately consumes
`AdmissibleCoordinateReexpressionScope`: every reexpression admitted by the
paper-local framework is one-to-one and continuous, but the formalization does
not identify those two conditions with the whole admissibility predicate.
The sourced-equation calculation first returns the trace-adjusted source and
then an implication from that selected trace adjustment to equation (52)
under its displayed coordinate condition. The result step therefore consumes
the checked trace claim rather than projecting a bundled equation output.
Einstein's separate statement that the relativity postulate does not justify
the matter source insertion is an explicit source-mapped interpretive input,
not a calculation output. The following route likewise constructs the
selected matter-plus-gravity energy complex before applying its
implication-valued conservation contract to that checked complex. Validation
then composes the sourced equation, the retained insufficiency judgment, and
the established coordinate-scoped conservation law. Matter's covariant
balance equation is a separate output. The same conservation calculation also
retains two distinct material conclusions: an unconditional constraint claim
and Einstein's implication from four independent material equations to
complete determination by the field equations.
The matter-conservation reduction also realizes
`Framework.ConservationContext`: covariant divergence freedom is the balance
equation, absence of the gravitational field is the conservation scope, and
the paper-local reduction supplies the bridge to ordinary matter
energy-momentum conservation. The adapter records both premises and the
paper-local reduction bridge in a context that fixes all three unit-typed
shared indices, defines `selectedMatterConservationModel` as its
`selectedModel`, and proves
`matter_conservation_model_retains_paper_semantics`, and consumes that
certificate as part of the applicable selected route before the
named `absent_exchange_balance_realizes_shared_conservation` theorem yields
an output-led shared result containing the exact selected setup and direct
matter-only conservation output.
The theorem
`absent_exchange_balance_exhibits_nonvacuous_matter_conservation` additionally
records that covariant balance, absent gravitational exchange, the reduction
bridge, and ordinary matter conservation all hold for the selected tensor and
situation. It adds no premise to the established route.
The same route now yields
`absent_exchange_balance_realizes_theory_model_grounded_conservation`:
the model separately retains covariant matter balance, absent-exchange scope,
the reduction bridge, applicability, ordinary matter-only conservation, and
the established route, while
`selectedMatterConservationInterpretation` identifies general relativity and
the represented matter-energy situation. The named
`einstein_matter_balance_model_inputs_establish_theory_model_grounding`
theorem separately proves theory transfer and physical-world soundness from
`absent_exchange_balance_realizes_shared_selected_conservation_setup`: exact
selected model semantics, covariant divergence freedom, and absence of
gravitational exchange. It does not take the reduction bridge, ordinary matter
conservation, or an established result as input. No variational-symmetry origin
is inferred.
The complete absent-exchange route also transfers every shared conservation
claim to both the general-relativistic theory and represented matter-energy
situation.
The theorem
`einstein_source_inputs_realize_structural_balance_conservation_explanation`
additionally realizes the shared typed structural explanation directly from
covariant matter balance, absence of gravitational exchange, and the
paper-local reduction. It does not consume an established or nonvacuous
conservation endpoint and does not assign a variational-symmetry origin to
Einstein's reduction. The terminal-result projection remains a compatibility
theorem.

`Einstein1916BalanceConservationDerivation` names the source route as
`covariantMatterBalanceWithAbsentGravitationalExchange`.
`einstein1916BalanceConservationDerivationObtains` requires the selected
absence of gravitational field strength, covariant matter balance, and the
paper's reduction to ordinary matter conservation. The theorem
`absent_gravitational_exchange_realizes_source_structural_balance_conservation_explanation`
combines that proposition-valued relation with the applicable shared route;
it does not recover provenance from an established endpoint or ordinary
explanation.
The shared `BalanceModel` now stores the selected energy tensor as its
quantity and the selected physical situation as its system, rather than
closing over both values behind unit indices. The named
`selected_matter_conservation_model_retains_energy_and_situation` theorem
exposes these fields. The balance, absent-exchange scope, ordinary
conservation, theory-use, and world-representation relations all inspect the
same retained values; only the unused regime index remains `Unit`.

The paper-local material-phenomena layer now retains §§19-20 rather than
skipping from conservation directly to the Newtonian limit.
`FluidMaterialSetup` keeps the frictionless adiabatic fluid, pressure,
density, equation of state, four-velocity, velocity normalization, exact
pressure-density-velocity tensor form, and selected coordinate condition.
It does not own covariant matter balance: the explicit
`HydrodynamicMaterialCalculation` takes that balance as a second premise,
and the coverage route extracts it from the certified preceding conservation
route for the same selected energy tensor before yielding both the
equation-(57a) specialization and the determined relativistic Euler motion.
`ElectromagneticMaterialSetup` separately keeps the potential, field
strength, metric raising, current, and coordinate condition;
`ElectromagneticMaterialCalculation` first yields
`CovariantElectromagneticFormulaBundleAt`, containing the displayed
equations (59), (60), (62), (63), (65), (66), and (66a), then applies that
bundle before yielding both generalized Maxwell systems, the field-current
force density, the electromagnetic energy tensor, its force-density balance,
and the Maxwell-Poynting special-relativistic limit.
`ThreeDimensionalElectromagneticDictionaryBundleAt` separately
retains the component identifications in (61) and (64), the current
dictionary, the vector Maxwell equations (60b) and (63a), and the
force-component formula (65a), together with the conditional
special-relativistic agreement of primed and unprimed fields.
`equation_fifty_nine_yields_antisymmetric_field` checks that the
printed curl fixes field antisymmetry, while
`equation_fifty_nine_and_commuting_partials_yield_equation_sixty`
checks Einstein's stated (59)-to-(60) step from explicit imported derivative
laws. `electromagnetic_calculation_retains_covariant_formula_bundle`
projects the covariant bundle,
`electromagnetic_calculation_retains_three_dimensional_dictionary`
projects the vector dictionary, and
`named_electromagnetic_calculation_does_not_supply_covariant_formula_bundle`
prevents a calculation label from manufacturing the covariant formulas.
`covariant_electromagnetic_formula_does_not_supply_three_dimensional_dictionary`
separately prevents those covariant formulas from manufacturing the vector
dictionary.
`FreeChargeElectromagneticSetup` and
`FreeChargeElectromagneticBalanceCalculation` then retain Einstein's separate
free-charge condition, its vanishing-force-density consequence, and the
resulting recovery of the matter balance.
`MaterialTheoryScope` preserves Einstein's separate judgment that general
relativity supplies no new narrow-matter principle and does not establish
electromagnetism plus gravitation as a complete matter basis.

The geodesic and curvature routes retain explicit object dependencies:
the metric determines a connection; that connection enters the selected
geodesic equation and constructs the curvature tensor; a separate imported
contraction calculation consumes that constructed curvature and supplies the
tensor used by the vacuum-equation route. Lean checks this order of dependence
rather than receiving both outputs from one bundled premise.

The original p. 800 equation (43) is an actual full signed four-index component
identity, not a curvature-construction label:

`B^rho_(mu sigma tau) = -d_tau{mu sigma;rho} + d_sigma{mu tau;rho}`
`- sum_alpha {mu sigma;alpha}{alpha tau;rho}`
`+ sum_alpha {mu tau;alpha}{alpha sigma;rho}`.

The original Christoffel bracket arguments retain the two lower indices
before the upper index. Consequently p. 802 equation (45) is
`Gamma^tau_(mu nu) = -{mu nu;tau}`, not `-{tau mu;nu}`. A finite
off-diagonal witness has symmetric lower Christoffel indices but rejects
the latter index permutation, and a second real-valued witness rejects an
incorrectly signed equation-(43) curvature component. The imported tensor
calculation independently supplies this complete equation before the
separate equation-(44) contraction is used.

Einstein independently realizes the direct branch of
`Framework/MetricConnectionCurvature.lean` from an admissible coordinate
point, a nonzero metric-volume factor, the original equation-(45) connection
identity, the equation-(43) tensor calculation, and the separate
equation-(44) contraction. Its shared result retains the selected metric,
connection, contracted tensor, coordinate point, actual component identity,
and typed original derivation. It does not infer a vacuum equation, sourced
field equation, or Rosen-style auxiliary background.

The static-field output uses unit-bearing data rather than opaque “paper
value” predicates: solar-limb deflection is represented as 17 tenths of an
arcsecond, and Mercury's anomalous perihelion advance as 43 arcseconds per
century. The predicted perihelion rate and the observed residual are separate
relations evaluated at that same value.

Semantic coverage now recovers every inherited claim from the declared
`ClaimsHold` map of the result step that uses it. Route certificates establish
only predecessor availability; they are never mined for atom witnesses.
Exhaustive coverage starts from fifty-eight raw paper-local inputs and
constructs all ten routes in source order. The stellar-redshift prediction
remains a calculated output, while the paper's inconclusive-test status is a
separate premise-free open-evidential input rather than a consequence of the
prediction alone.

The paper-local semantics realize the neutral covariance, nonvacuous
weak-equivalence, local-geometry, dynamical-background, and unification
paradigms. The
unification adapter selects the metric as one scheme and distinguishes
rod-clock geometry from local free motion as two domains. Its applicability
premises are local special relativity, the invariant line element, the free
worldline, and local straight motion. Its two derivations are exactly the
metric-identification and local-geodesic calculations. The result includes
the metric's measurement, gravitational, geometrical, geodesic, connection,
and composition-independence content, while the separately source-mapped
general geodesic extension remains unused.

The weak-equivalence adapter keeps the universal composition-independence law
separate from an actual comparison setup. Two distinct test bodies, one trial,
and one region are explicit premises anchored to journal pp. 772-773. Their
combination realizes `NonvacuousWeakEquivalencePrinciple` and yields an equal-
fall witness. It does not claim that this paper realizes the complete shared
Einstein- or strong-equivalence packages: in particular, the paper adapter
does not supply the distinct-frame and distinct-place nongravitational
experiment scopes required by `NonvacuousEinsteinEquivalencePrinciple`.

After the independent
Schwarzschild 1916 reconstruction, Einstein's vacuum-selection and qualified
general-geodesic routes also realize the narrow shared
`Framework.VacuumMetricDynamicsContext`. This extraction covers only the
common inference from a physical dynamical metric, vacuum equation, and
metric-selected free motion. The adapter first constructs a named exact
calculation model retaining the paper's metric, situation, worldline, and all
nine route-used relation families. The paper context itself selects those
three objects, so changing any one produces a model that fails exact
semantics. A checked retention certificate is
required before it proves route applicability from the independent
vacuum-selection and geodesic-extension bridges. It then derives a combined
output-led shared result retaining exact paper semantics and direct realized
setup and outputs; the two bridges and complete route are reconstructed rather
than stored. The combined route also exhibits the model-native
`NonvacuousVacuumMetricDynamicsAt`, so the selected setup, governance,
vacuum equation, and metric-selected free motion are present as actual
propositions rather than only implication contracts;
Einstein's curvature, sourced equation, conservation, Newtonian limit, and
predictions remain local. The stronger theory/model/world result additionally
requires the paper-local propositions that the selected metric describes the
gravitational field and determines spacetime geometry. It transfers only the
ten claims declared by the shared dynamical-metric route to the selected
general-relativistic theory and represented situation, and its grounding
constructor consumes a named source-local `SelectedVacuumMetricSetupAt`
certificate containing exact selection, physical and dynamically relevant
metric status, absence of a fixed background, vacuum, and free worldline. That
certificate uses neither curvature/vacuum calculation nor geodesic-extension
bridge.

The adapter now also assigns the original combined route the typed
`Einstein1916VacuumMetricDynamicsDerivation.metricGravitationalFieldVacuumSelectionAndGeneralGeodesicExtension`.
Its proposition-valued realization relation retains the metric's
gravitational-field and spacetime-geometry meaning, covariance,
curvature/contraction inputs, matter-free selection, and the qualified
general geodesic extension from journal pp. 778-779 and 802-804. The source
theorem first reconstructs raw shared applicability and then realizes
`DirectSourceStructuralVacuumMetricDynamicsExplanationAt`; it consumes no
established shared endpoint or ordinary explanation.

The shared framework additionally contains a finite logical route witness and
direct activity theorems for all three selected objects and all nine relation
families. Those activity theorems now target the same direct nonvacuous result,
and a grounded countermodel with vacuously true bridges but missing governance
is rejected. It is explicitly not presented as Einstein's metric or curvature
calculation.
The established route must realize the exhaustive shared claim family, and a
named grounded Einstein theorem must transfer the complete claim family
through both theory and represented-situation bridges.
A checked
comparison with Einstein's original 1911 light-propagation paper also earns
the narrower `Framework.GravitationalFrequencyShiftContext`. The 1916
adapter uses the first-order static metric solution to establish a
local-clock frequency relation, a clock-rate interpretation, and the stellar
spectral displacement. It first proves a named complete shared-route
applicability theorem, and the established result retains the full
stationary same-clock signal-comparison route, including the static-metric
frequency calculation and both interpretation bridges. It does not import
the 1911 accelerated-frame Doppler derivation or identify the two papers'
light-deflection calculations. The adapter first constructs
`staticMetricFrequencyShiftModel`, retaining all six selected objects and
seven shared relation families, and proves exact semantic retention. For each
arbitrary approximation, situation, and redshift, the adapter constructs a
context that owns exactly those choices; this hardens selection without
restricting the paper's universal quantification. It also
derives the shared
theory-model-grounded result, distinguishing the static comparison model from
the relativistic theory and the represented clocks and signal. A paper-local
interpretation identifies the theory role as general relativity and the world
role as the selected static point-mass comparison. The independent grounding
theorem uses only the exact model certificate, static first-order metric
solution, point-mass representation, and conditional claim-transfer bridges.
It contains no frequency calculation, clock or spectral bridge, route, or
established result. The adapter proves this grounding separately before
combining it with the technical result. The paper-local clock-rate and
stellar-spectrum bridges remain necessary for the corresponding physical
claims, and the separate empirical qualification of the redshift test is
unchanged.
The shared source readout now additionally retains the original
equation-(70) temporal metric `g44 = 1 - alpha/r`, equation-(72) stationary
clock normalization, slower near-source clocks, and the explicitly
inconclusive stellar-redshift test. The companion ray readout separately
retains equation-(70)'s spatial metric components, equation-(73) null
propagation, the Huygens principle explicitly stated on p. 821, and
equation-(74)'s `B = 2*alpha/Delta`. Equal temporal and spatial contributions
make the unrounded prediction twice the 1911 result, while the rounded solar
reports `1.7` and `0.83` arcseconds are not exactly in a two-to-one ratio.
Jupiter's `0.02`-arcsecond report and the absence of a completed eclipse
observation remain independently explicit.
`static_metric_clock_and_null_ray_realize_source_sensitive_composed_solar_optics`
additionally retains three independent source derivations across the full
optical argument: the static-metric local-clock comparison, the passing
null-ray deflection calculation, and their paper-local optical handoff. The
handoff explicitly preserves the point-mass solution, radial rod
contraction, unchanged tangential rod length, slower near-source clock, and
the exact `1.7`-arcsecond report. Both child models are independently
certified against their selected contexts. The theorem does not reuse the
1911 accelerated-frame derivation or identify the rounded source values.
The p. 822 printed coordinate-speed expansion and the opposite-sign
first-order expansion implied by the displayed metric/null equations are
separately retained; a checked countermodel rejects replacing the historical
printed sign by its metric-consistent counterpart.
The separate paper-local technical setup retains that the near-source
emitter and distant observer are physically distinct locations, as required
by the stellar-surface-to-observer comparison on journal p. 820.
A second checked comparison with Einstein 1911 earns
`Framework.AcceleratedFrameGravityContext`. The 1916 adapter maps the
inertial/accelerated coordinate setup and the selected trial-region free-fall
premise into the shared route. Its paper-local accelerated-frame assessment
supplies reproduced gravitational motion and then description equivalence
through separate bridges. The shared
model retains the two coordinate systems, selected trial-region experiment,
regime, and all four paper-local relation families. The adapter proves an exact
semantic-retention certificate before route applicability. The result retains
that certificate and both exact assessment bridges. Its separate
`einstein_1916_route_exhibits_nonvacuous_shared_accelerated_frame_gravity`
projection directly retains the comparison setup, selected free-fall premise,
reproduced motion, and scoped description equivalence at one model. Its separate
theory/model/world grounding uses exact model identity, the selected
inertial/accelerated coordinate setup, universal free fall, and the selected
theory/world roles, but no assessment, bridge, output, or route. It does not
absorb the Machian reference-system argument, the
extension to the general relativity postulate, covariance, or the field
equations.

`Einstein1916AcceleratedFrameDerivation` names the independent
composition-free-fall and accelerated-coordinate route. Its realization
relation retains not merely the opaque `universalFreeFallIn` predicate but the
explicit `UniversalFreeFallBodyContentAt`: an inhabited distinct-body trial
and equality of acceleration for all selected test bodies. Together with the
coordinate setup and `AcceleratedFrameGravityAssessment`, these raw inputs
establish ordinary and source-sensitive shared explanations without consuming
the established endpoint.
A checked
downstream theorem uses coincidence-derived covariance to transport law
satisfaction across an admissible coordinate reexpression after consuming the
one-to-one-and-continuity scope. Another combines
detected curvature with the shared local-geometry theorem to exclude global
flatness. A third combines the paper-local dynamical-metric realization, a
present source, and an explicit source-response bridge to derive a changed
spacetime model.
Countermodels separate covariance from source-equation selection, local
inertia from global flatness, and Newtonian agreement from relativistic
predictions. Additional data-level countermodels show that calling a worldline
geodesic does not supply the metric-built equation and that declaring a
metric physical does not perform the connection-to-curvature calculation.
Constructing the curvature tensor likewise does not by itself perform its
contraction. A two-candidate countermodel shows that universal energy coupling
alone does not uniquely select the sourced equation. Further countermodels
show that generic energy coupling does not supply the trace adjustment and
that divergence freedom of one selected total energy complex is not
coordinate-free. A separate finite witness shows that coincidence preservation
alone does not supply the one-to-one and continuity scope on admissible
coordinate reexpressions.
The converse witnesses are value-level: source coupling and trace
coefficients distinguish candidate equations; nonzero source, curl, and
covariant-field values do not supply their reported component identities; two
nonsingular charts can carry different total-divergence residuals; metric,
tangent, connection, curvature, and contraction values remain independent;
and a coincidence-preserving map with equal point and image counts can still
have a continuity defect. Positive-density normalized fluid data, a
three-equation constrained material process, nonzero charge density, and a
zero Newtonian residual respectively coexist with nonzero matter-divergence,
undetermined-mode, free-charge, and relativistic-prediction residuals. They
use actual background/local-geometry contexts and indexed relations rather
than Boolean status flags.

`SourceMap.lean` records ten routes with original journal-page anchors and
preserves author expectation, physical input, deferred calculation,
controlled approximation, imported result, and open test status.

`Coverage.lean` interprets every source atom and proves
`RouteSemanticallyCertified` for every route. Each certificate preserves its
explicit paper-local inputs; dependent geodesic, vacuum, sourced,
conservation, Newtonian, and prediction routes recover inherited physics from
certified predecessor outputs.

The route graph now distinguishes local setup from inherited physics.
`MetricMeaningResult`, `LocalMotionResult`, `GeneralMotionResult`,
`VacuumEquationResult`, and `NewtonianLimitResult` are proposition-valued
paper-local outputs. The geodesic calculation consumes metric meaning and its
general extension consumes the local-motion result; curvature consumes the
metric's geometrical meaning; vacuum selection consumes covariance; source
insertion consumes both the vacuum result and covariance; Newtonian recovery
consumes general motion and the sourced equation; and static predictions
consume the Newtonian limit. Local setup steps no longer claim those
predecessors merely because they occur later in the article.

## Computed Pointwise Geometry

The original equation-(44) contract now retains both
`B_mu_nu = sum_rho B^rho_(mu nu rho)` and the independently evaluated `R+S`
formula. The vacuum selection consumes that formula, and its certified public
output retains the contracted-curvature equation as well as the displayed
unimodular equation (47). A downstream client can recover all these formulas
from the route certificate without restating them as hypotheses.

The shared `FiniteMetricGeometry` implementation supplies coherent rational
metric two-jets with a genuine Lorentzian-signature condition. Exact examples
distinguish flat curvature from nonzero curvilinear connection, vanishing
normal-coordinate connection from nonzero tidal curvature, and Ricci-flat
vacuum from full flatness. The original contraction has the opposite sign to
the modern Ricci index convention. A determinant of `-1` at one point does
not remove derivatives of `log(sqrt(-g))`; the spherical example has
`R_00=2` and `S_00=-2`. The independent fidelity certificate now has seventeen
inhabited boundaries, including an invertible Euclidean metric that cannot
realize a Lorentzian spacetime contract.

## Non-Goals

- rebuilding general differential geometry or tensor calculus in Lean;
- deriving curvature for arbitrary smooth metric fields internally;
- solving the field equations for a point mass internally;
- proving existence, uniqueness, or global properties of spacetime solutions;
- replacing Einstein's coordinate condition and notation with a later
  axiomatization of general relativity;
- importing later experimental evidence into the 1916 argument;
- treating cosmological solutions, gravitational radiation, black holes, or
  post-1916 formulations not present in this paper.

Each omitted mathematical, numerical, or physical calculation has a named
proposition and appears as an explicit theorem hypothesis where used.

## Acceptance

- The original German PDF is archived and source-audited.
- All ten routes terminate in substantive checked Lean theorems.
- Every dependent route extracts the inherited metric, covariance, motion,
  vacuum, sourced-equation, matter-balance, or Newtonian result from a
  predecessor certificate instead of restating it as a fresh theorem
  parameter.
- Local setup steps remain paper-local, while the derived steps name the
  exact inherited outputs they consume.
- General covariance, physical interpretation, metric dynamics, geodesic
  extension, source selection, and conservation remain distinct.
- The covariance route explicitly retains one-to-one correspondence and
  continuity for admissible coordinate reexpressions without claiming that
  those conditions exhaust Einstein's admissibility restrictions.
- The selected metric realizes unification only after both distinct local
  domains have substantive calculation outputs; cross-domain applicability
  alone is rejected by a neutral countermodel.
- The sourced-equation proposal does not contain total conservation as a
  bundled output; the following route derives and uses conservation to
  validate the proposal.
- The trace-adjusted source and `sqrt(-g) = 1` coordinate scope are explicit
  dependencies of the sourced-equation conclusion.
- Total conservation is represented through Einstein's coordinate-dependent
  matter-plus-gravity energy complex rather than as an unqualified tensorial
  conservation predicate.
- Material constraints and complete material determination remain distinct:
  the latter is available only after the four-independent-equations condition
  is supplied.
- The fluid and electromagnetic material routes remain separate
  proposition-valued calculations, and the open matter-theory scope is not
  promoted into a solved reduction claim.
- The sourced-equation calculation does not bundle the separate judgment that
  relativity alone fails to justify source insertion.
- Source-responsive geometry is obtained only through an explicit
  field-equation bridge consumed by the shared background theorem.
- Weak-field, slow-motion, quasi-static, and first-order scopes remain
  explicit.
- Redshift test status and imported perihelion calculation retain their
  epistemic qualifiers.
- The static metric calculation consumes the shared gravitational-frequency
  route through separate frequency, clock, and spectral bridges.
- `staticMetricFrequencyShiftModel` retains the exact thirteen-component
  shared semantics before route applicability. It is the context-owned
  `selectedModel` at the theorem's arbitrary approximation, situation, and
  redshift, not a model selected from candidate-owned indices.
- `static_metric_frequency_shift_model_retains_all_physical_indices` exposes
  the approximation, situation, two locations, signal, and redshift directly.
- `static_point_mass_inputs_realize_shared_selected_frequency_setup` maps the
  point-mass solution, distinct locations, stationary comparison, same-kind
  clocks, and signal transfer to the exact shared pre-output setup.
- The static-metric frequency route projects to
  `NonvacuousGravitationalFrequencyShiftAt`, anchored at journal pp. 819-820,
  especially equation (72), the slower near-source clock, and the stellar
  redshift consequence. The shared finite witness and vacuity countermodel
  prevent implication-valued bridges without an actual comparison setup from
  counting as a frequency shift.
- `static_metric_source_inputs_realize_structural_gravitational_frequency_shift`
  is the ordinary pre-endpoint explanation: it uses exact selected semantics
  and the applicable shared route without retaining provenance.
- `static_metric_source_inputs_realize_source_structural_gravitational_frequency_shift`
  separately retains the 1916 static-metric local-clock derivation, so the
  ordinary explanation cannot be mistaken for the paper's source route.
- `static_metric_frequency_shift_model_inputs_establish_theory_model_grounding`
  consumes that setup bridge but contains no frequency, clock-rate, spectral,
  route, or established frequency-shift output.
- The grounded frequency-shift certificate transfers every selected shared
  setup, calculation, clock-rate, and spectral claim to general relativity
  and the represented static point-mass comparison.
- The accelerated-frame route consumes
  `accelerated_frame_gravity_model_retains_paper_semantics`, and its grounded
  certificate transfers exact selected semantics, both bridges, both outputs,
  and the complete selected comparison route through
  `grounded_einstein_1916_accelerated_frame_gravity_transfers_every_shared_claim`.
- The complete route projects to
  `einstein_1916_route_exhibits_nonvacuous_shared_accelerated_frame_gravity`;
  the shared false-setup countermodel and direct eight-component mutation
  audit prevent vacuous bridge implications or inert retained data from
  counting as realized accelerated-frame gravity.
- `einstein_1916_model_inputs_establish_theory_model_grounding` consumes the
  source-declared inertial-coordinate setup, accelerated-relative setup, and
  universal free fall. It contains no accelerated-frame assessment, bridge,
  output, or completed technical route.
- The grounded ray-deflection certificate separately transfers every shared
  static-metric setup, calculation, nonzero, and established-result claim.
- The static-metric ray route projects to the direct
  `NonvacuousGravitationalRayDeflectionAt` proposition, anchored at journal
  pp. 819-822; the shared finite witness and vacuity countermodel prevent
  implication-valued bridges without a setup from counting as a deflection.
- `static_metric_ray_source_inputs_realize_structural_gravitational_ray_deflection`
  uses the point-mass source, selected ray passage, static metric solution,
  and null-ray calculation to realize the ordinary structural explanation
  independently of the established endpoint.
- `einstein_1916_ray_deflection_source_derivation_makes_shared_route_applicable`
  reconstructs the shared route from the typed 1916 static-metric/null-ray
  derivation, and
  `static_metric_null_ray_solar_deflection_realizes_source_structural_gravitational_ray_deflection_explanation`
  realizes the stronger source-sensitive explanation while remaining distinct
  from Einstein 1911's coordinate-speed/Huygens derivation.
- The ray-deflection route consumes an exact eight-component named model
  binding the approximation and situation; its grounding consumes the static
  first-order metric solution, point-mass source, and selected ray-passage
  fact, but no light-deflection calculation, nonzero result, route, or
  established-deflection premise. The original calculation is on pages
  821-822.
- `gravitational_ray_deflection_model_retains_all_physical_indices` exposes
  the approximation, situation, selected ray, and 1.7-arcsecond value. The
  lifted calculation must reject a description different from that
  approximation.
- The absent-exchange balance route transfers every shared conservation claim
  to general relativity and the represented matter-energy situation.
- The absent-exchange route establishes nonvacuous model-level balance,
  scope, bridge, and conservation content; it cannot be discharged through a
  false balance equation or vacuous reduction bridge.
- The source-input absent-exchange route realizes the shared structural
  balance explanation directly while remaining independent of Noether's
  variational-symmetry derivation and of the terminal conservation result.
- The source-sensitive route retains the absent-gravitational-exchange
  derivation as a typed value whose realization is exposed by the resulting
  explanation.
- The absent-exchange context fixes all three shared indices before
  constructing `selectedModel`; changing any retained index or relation fails
  that context's exact semantics.
- The vacuum-and-geodesic adapter transfers all shared dynamical-metric,
  vacuum-solution, and metric-selected-motion claims.
- The 1.7-arcsecond solar deflection and 43-arcsecond-per-century Mercury
  advance occur explicitly in the Lean semantics.
- The coordinate-current route now constructs the same matter-plus-gravity
  components and metric/connection potential used in (52a), with actual
  four-coordinate derivatives and finite sums. The differentiated field
  equation, separate identity (55), nonzero coupling, and differentiability
  on a nonempty selected coordinate domain yield (56).
- The `totalConservation` source output exports local balance together with
  the conditional integral consequence (49a), reused on p. 809. The charge is
  an actual spatial volume integral of that same current. Gauss's theorem,
  integrability, and differentiation under the integral remain explicit
  analytic inputs; the original inward normal gives positive inward flux
  on the right-hand side. Zero flux throughout an interval, not local
  divergence alone or zero flux at one instant, yields constant charge.
- Four kernel-checked fidelity boundaries reject zero-coupling inference,
  replacing the metric identity by an arbitrary potential, constant enclosed
  charge from local balance alone, and a zero surface readout without the
  Gauss bridge. The affine-current volume counterexample does not claim its
  unassigned surface data realize a geometric boundary.
- An independent stationary-current client proves the differential and
  integral inputs, nonzero charge on a positive finite volume, interval
  conservation, and source-certificate reuse. It does not reuse production
  countermodels or claim construction of a full Einstein solution.
- A second independent client constructs all six cube-face area measures and
  verifies inward unit normals on their open faces. For the test current
  `j = (-2(t-1)x, 0, 0)` and density `2+(t-1)^2`, it proves spatial and time
  derivatives, integrability, Gauss's identity, volume differentiation, and
  the actual nonzero boundary flux. These are continuity-equation test data,
  not an asserted solution of Einstein's metric equations.
- The source certificate also yields the finite-time budget
  `Q(b)-Q(a) = integral_a^b inwardFlux(t) dt`, with time-integrability
  explicit. This is marked as a reconstructed calculus consequence of
  (49a), not an additional printed formula. The client checks reversed-time
  orientation and outward-flux depletion. Its strictly positive charge is
  3, 2, 3 at times 0, 1, 2: zero instantaneous flux at time 1 and zero net
  transport from 0 to 2 do not establish constant charge on that interval.
- The coordinate derivative, divergence, regularity, and local balance now
  use the shared `Framework/Conservation.lean` API also realized by Noether
  1918. A metric-identity theorem derives its nonvacuous current result from
  the differentiated field equation. The metric origin and all volume,
  surface-normal, and boundary assumptions remain paper-local.
- Every claim and step has a primary-source anchor and semantic realization.
- All active source, policy, build, formal-logic, and axiom audits pass.
