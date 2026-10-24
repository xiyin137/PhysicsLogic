# Lemaitre 1927 Target

## Primary Source

G. Lemaitre, *Un Univers homogene de masse constante et de rayon croissant,
rendant compte de la vitesse radiale des nebuleuses extra-galactiques*,
Annales de la Societe Scientifique de Bruxelles A47 (1927), 49-59.

The exact original article and searchable OCR are stored in:

- `references/paradigm/cosmology/lemaitre-1927/`

The original scan on journal page 55 says **43** Stromberg radial velocities.
The archived OCR misrecognizes this as **48**. The scanned primary source is
authoritative: NGC 5194 is excluded because it is associated with NGC 5195,
leaving the **42** common Hubble-Stromberg nebulae.

## Actual-History Refinement

Equations (2)-(3) use one twice differentiable radius and differentiable
total-energy density on an open domain. Equation (4) is derived from their
differential compatibility; its converse retains a nonzero-rate condition.
The same function is used by the redshift calculation, with length-valued
proper time in (1) and explicit `c` in the velocity conversion.

The matter density is `rho-3p`, the simply elliptic volume is `pi^2 R^3`,
and equations (6) and (8) retain separate `alpha/R^3` and `beta/R^4`
scalings. Lean derives (9)-(10), actual matter-mass constancy, and radiation
energy proportional to `1/R`. The selected dust branch retains `beta=0`,
`alpha=2R0`, `lambda=1/R0^2`, actual past/future limits, and positive radius
derivative. The finite-time emission radius is strictly above the separate
asymptotic radius. Positive derivative and ordered physical times derive the
selected numerical radius increase; it is not supplied as another input.

Actual cosh solutions of (12) test turning-point and radius-only state
ambiguities. Actual kinematic histories replace the earlier scalar-only
local-recession witness without being asserted to solve the field equations.
The positive-mass implicit solution itself remains an imported mathematical
obligation, not an implemented existence proof. Integration anchors are
pp. 53-54 and 57-58; equations (22)-(23) are on p. 55, not p. 54.

## Formal Scope

`PhysicsLogic/Papers/Lemaitre1927.lean` must capture:

1. homogeneous positively curved space with no distinguished center;
2. the critique of the static de Sitter coordinate slicing;
3. a homogeneity-preserving slicing with time-dependent spatial radius;
4. uniformly distributed nebular matter, spatially uniform density and
   pressure, and neglect of local condensations;
5. the variable-radius line element, field equations, and energy-conservation
   equation;
6. radiation pressure retained generally and material pressure neglected in
   the astronomical application;
7. the constant-total-mass specialization and density scaling;
8. the selected asymptotically Einstein radius history containing the chosen
   radius-time points, with a positive emission radius strictly smaller than
   the observation radius, and increasing without limit;
9. the light-ray equation and exact equation-(22) chain
   `v/c = observedPeriod/emittedPeriod - 1 = laterRadius/earlierRadius - 1`;
10. the separate near-source equation-(23) approximation
    `R'/R = v/(c r)`, tied to the selected expansion-rate parameter;
11. positive spectral redshift and positive apparent recession velocity
    derived from the strictly increasing radius and exact equation (22),
    together with the interpretation of recession as a cosmic expansion effect;
12. the original 43-object radial-velocity catalog, explicit exclusion of
    NGC 5194 because it is associated with NGC 5195, and selected common
    42-nebula distance and radial-velocity datasets;
13. assumed absolute magnitude `-15.2`, the distance law
    `log_10(r/parsec) = 0.2m + 4.04`, maximum distance `3.3 Mpc`, and
    decreasing distance weight `1/sqrt(1+r^2)` for `r` in megaparsecs;
14. absolute-magnitude scatter `+/-2`, relative distance factors `0.4` to
    `2.5`, `300 km/s` peculiar motion, and solar motion `300 km/s` toward
    right ascension `315` degrees and declination `62` degrees;
15. separately rounded weighted means `0.95 Mpc` and `600 km/s` with
    reported fit `625 km/s/Mpc` and nonzero residual `6.25 km/s`, alongside
    unweighted means `1.16 Mpc` and `670 km/s` with reported fit
    `575 km/s/Mpc` and nonzero residual `3 km/s`;
16. the distinct Einstein static radius `2.7e10 pc`, current expanding
    radius `6e9 pc`, asymptotic initial radius `2.7e8 pc = 9e8 light-years`,
    and separately rounded ratio `y = 0.0465`, which is not exactly the ratio
    of the independently rounded published radii;
17. assumed proportionality, restricted-sample rough relation, considerable
    observational errors, and absence of an exact empirical universal law;
18. radiation-pressure work, the open cause of expansion, and the
    unestablished suggestion that radiation initiated expansion.

## Shared Framework Boundary

Friedmann 1922 supplies the independent comparison for
`Framework/HomogeneousCosmicExpansion.lean`. Hubble 1929 supplies the
independent comparison for
`Framework/NebularDistanceVelocityCalibration.lean`.

The Lemaitre adapter maps only the homogeneous setup, radius representation,
field-equation reduction, one selected nonstationary radius history containing
both radius-time points, its increase, and the expansion
interpretation. The interpretation is retained as a callable bridge from the
selected history and increase, distinct from the later
nebular-recession-as-expansion claim. Constant mass, pressure bookkeeping,
asymptotic history, redshift, and causal suggestion remain paper-local.

The source-facing adapter executes the homogeneity-preserving setup,
field-equation/conservation calculation, and constant-mass increasing-solution
calculation before deriving
`RouteStructuralHomogeneousExpansionExplanationAt`. It consumes neither
`EstablishedConstantMassExpansion` nor a shared terminal bundle. The older
constant-mass-result adapter remains a compatibility path. Both preserve the
selected equation/branch/interpretation route and establish neither the
suggested radiation-pressure cause, deterministic evolution, nor uniqueness.

The calibration adapter maps only the selected 42-nebula sample, assigned
distance and radial-velocity data, assumed proportional model, calibrated
coefficient, large-error qualification, restricted sample, absence of an
exact empirical law, and rough relation. Lemaitre's prior homogeneous
expansion derivation, typed equation-(22) period/radius redshift, typed
equation-(23) nearby-source approximation, cosmic-expansion interpretation,
and radius estimate are not generalized.
The shared finite source diagnostic uses the original 43-object Stromberg
catalog. Weighted and unweighted selections retain the same assigned catalogs
but have distinct printed coefficients. They are not different cosmic
realizations, independent validation datasets, or evidence for an assigned
ensemble target. The actual finite-mean calculation remains paper-local.
The separate `NebularRadialData` adapter shares only the actual corrected
velocity, radial residual, and fixed-weight loss arithmetic. It takes a
prescribed coefficient, so its scale transport is not recomputation of the
weighted mean. The established calibration supplies positive selected
photometric data to the shared nonvacuous comparison. An actual two-object
control rejects equating the recomputed-mean adapter with that prescribed
transport. No shifted report-error or astronomical-regime hypotheses follow.
The source explicitly says that observational imprecision permits assuming
velocity proportional to distance while trying to avoid systematic error.
The adapter fixes all seven corresponding values in the paper-local context,
obtains its unique `selectedModel`, proves exact retention of those values and
all ten relation families, and combines that certificate with the selected
sample and assigned data in
`lemaitre_calibration_setup_realizes_shared_selected_setup`.
The output-led established result must additionally expose
`qualified_observational_calibration_exhibits_nonvacuous_shared_calibration`.
Its direct proposition keeps valid description, selected sample, assigned
data, proportional selection, calibrated coefficient, considerable errors,
restricted sample, denial of exact universality, and rough relation together
at the same selected model. The finite shared audit must show that every one
of the seven values and ten relation families affects that direct proposition.
Its theory/world interpretation additionally requires only the selected
42-nebula sample with assigned distance and radial-velocity data. A named
grounding theorem consumes this setup and explicit semantic bridges without
using proportional fitting, coefficient calibration, uncertainty or range
assessment, non-universality, or the rough-relation interpretation.

The source-facing calibration adapter now begins at the paper-local
redshift/velocity-distance result and observational calibration calculation.
`lemaitre_source_inputs_make_shared_calibration_route_applicable` constructs
the raw shared route before a shared established calibration is used, and
`lemaitre_source_inputs_realize_structural_qualified_calibration_explanation`
explains only the selected qualified rough relation. The typed
`LemaitreQualifiedCalibrationDerivationObtains` relation retains this
redshift-calibration source, while
`lemaitre_source_inputs_realize_source_structural_qualified_calibration_explanation`
keeps it distinct from Hubble's sample-fit-validation route.

## Actual Finite Mean Calibration

`NebularMeanCalibration.SourceData` retains a finite catalog and selected
identifier set, whole apparent-magnitude and observed-velocity functions,
sky directions, and the selected absolute-magnitude and solar-motion data.
Distances are computed as `10^(1+(m-M)/5)` parsecs and converted to Mpc.
They obey the logarithmic source formula and are positive. The original
43-object catalog and removal of NGC 5194 derive the actual 42-object sample;
NGC 5195 remains in the selected set.

The directed solar motion is projected onto each sky direction. Solar motion
towards the source gives a negative reflex in the observed recession
velocity, so its projection is added back. This is an explicit first-order
observer model, not a relativistically exact calculation of each nebula's
cosmic velocity. The uniform absolute magnitude is also a model assumption,
not a separate luminosity determination for every object.

The source weights `1/sqrt(1+r^2)` are computed from the actual assigned Mpc
distances. Positive common normalization cancels from the weighted means.
Both weighted and unweighted calculations use the same selected objects and
corrected velocities. Their ratio coefficients are derived from finite sums,
not supplied as independently assigned summaries.

The printed weighted and unweighted means remain separate reports. Four
explicit mean-to-report bounds imply conditional coefficient bounds with
their own positive mean-distance denominator. The bounds retain the printed
rounding residuals `600-625*0.95=6.25` and `670-575*1.16=3`. Neither the
historical data nor statistical coverage of the assumed bounds is newly
certified, and neither reported coefficient is silently changed.

The inhabited two-object diagnostic has distances `(3/4,4/3)`, corrected
velocities `(500,1000)`, and actual source weights `(4/5,3/5)`. Its mean
coefficient is `5000/7`; the comparison least-squares coefficient is
`66000/91`. Their quadratic residual sums are respectively `50000/21` and
`200000/91`, so zero weighted mean residual does not imply minimization of
that functional. These are logical diagnostics, not the historical sample.
No proof of absence of systematic error or independent validation from the
reused data is inferred.

`ObservationalCalibrationCalculation` now supplies actual sample selection
and mean-to-report controls. The main conclusion derives and retains
`EstablishedActualNebularMeanCalibration`; it cannot merely receive that
completed mean inference as another calculation input.

## Calibration Sensitivity

`SourceData.shiftStandardMagnitude` changes the one assumed common magnitude
while retaining the observed magnitudes, velocities, directions, and identifier
sets. Its complete `toData` record is exactly a common positive distance
rescaling by `magnitudeDistanceScale shift = 10^(-shift/5)`. Conversely every
positive distance factor has an explicit magnitude shift. The forty-two-object
selection and positive assigned distances survive, and the actual unweighted
coefficient scales inversely.

For the weighted estimator, a common positive transport factor for all selected
weights is a sufficient additional hypothesis, not a necessary one. The
original distance-dependent formula does not automatically supply that
hypothesis. The established calibration route derives the data transport and
the unweighted response, and exposes weighted inverse scaling only under the
explicit sufficient condition.

The new finite control uses `r=(3/4,12/5)`, corrected velocities `(500,1000)`,
and `lambda=5/9`. The source weights change from `(4/5,5/13)` to `(12/13,3/5)`.
Its mean changes from `17000/33` to `69000/77`, not to the reciprocal-scaled
`10200/11`. The latter coefficient has new weighted residual `-480/13`;
the recomputed mean has residual zero. All individual radial residuals and
the fixed-weight loss remain invariant under reciprocal coefficient scaling.
An exactly proportional control with the same distances and `u_i=500*r_i`
has coefficients `500` and `900` despite the same nonuniform weight change,
so the sufficient transport condition must not become a necessity claim.

These are sensitivity and non-implication results, not a reanalysis of the
historical catalog. They distinguish a common calibration change from both
individual luminosity scatter and changing distance units. They do not certify
new report-error bounds, preserve the full astronomical regime, change the
reported `M=-15.2` or `625` and `575`, or establish a new physical expansion rate.

## Acceptance Criteria

- Every source-map atom has proposition-valued semantics.
- Every named route has a checked semantic realization.
- The coordinate argument, implication-valued field/expansion/redshift/
  calibration calculations, and near-source approximation remain premise-free
  source contracts; result steps apply them only to exact checked inputs.
- The field-calculation and redshift-calculation assembly steps combine raw
  contracts before the selected setup or expansion result is applied, rather
  than pretending those contracts were produced by predecessor routes.
- The radiation-origin suggestion and its not-derived qualification remain
  independent author-expectation/open-obligation inputs; the causal-scope
  step consumes all four checked causal claims without inferring the
  suggestion from radiation-pressure work.
- The all-routes theorem reconstructs every route certificate from raw paper
  inputs and `ClaimsHold`, not from completed route-certificate assumptions or
  predecessor-output replay.
- General field equations and the astronomical pressure approximation remain
  epistemically distinct.
- Exact radius-ratio redshift and the near-source approximation remain
  separate calculations.
- The exact redshift result retains typed periods, radii, equivalent Doppler
  velocity, positive light speed, and the displayed equation-(22) chain;
  abstract period-ratio naming alone cannot supply that formula.
- The source-selected constant-mass branch requires strictly increasing
  numerical radius values, and Lean derives both the positive period shift
  and positive apparent recession velocity from that growth and equation (22).
- A contracting universe with positive radii, periods, and light speed
  satisfies the exact equation-(22) chain while producing blueshift and
  negative apparent velocity; the equation alone cannot imply redshift.
- The nearby-source result retains a differentiable radius history, positive
  source distance, and the displayed equation-(23) relation; the exact
  equation-(22) chain alone cannot supply that approximation.
- The calibration retains the scanned original's 43-object velocity catalog,
  42-object common sample, and explicit associated NGC 5194/5195 exclusion;
  the archived OCR's erroneous 48-object reading is rejected by both the
  paper-local fidelity boundary and shared-framework governance.
- The original assumed absolute magnitude, actual logarithmic distance law,
  strictly decreasing weight, directed solar correction, asymmetric distance
  uncertainty, and peculiar-velocity scale are value-bearing Lean relations.
- Weighted `625` and unweighted `575` are distinct source estimates, and their
  independently rounded reported means retain nonzero residuals `25/4` and
  `3`; neither fit is replaced by exact division of the printed means.
- The Einstein static, current expanding, and asymptotic initial radii retain
  their distinct original values and strict ordering; `y = 0.0465` is not
  falsely identified with the ratio of the rounded radii.
- The established calibration and complete-paper result consume the original
  numerical readout directly, and its complete source formula has a concrete
  inhabited witness.
- Twenty concrete fidelity boundaries preserve the catalog, exclusion,
  magnitude, weighting, solar direction, separate estimates, fit and radius
  rounding, uncertainty, radius scales, redshift, pressure, and causal scope.
- Radiation pressure remains a suggestion, not an established cause.
- The shared expansion model retains all eight selected indices and all nine
  paper-local relation families. The context owns those eight selections;
  changing any index or relation fails its exact-semantics certificate, which
  the route and the selected shared setup consume.
- Its retained finite audit model has distinct ordered times and radii,
  realizes the complete route, and directly proves activity for every selected
  index and relation family independently of whole-model equality. The
  output-led established result and the Lemaitre adapter expose
  `NonvacuousHomogeneousCosmicExpansionAt`; the paper adapter constructs the
  complete route directly, and every one-field mutation falsifies the direct
  proposition itself.
- The shared route rejects an increasing radius pair that is not established
  to belong to the selected constant-mass solution.
- The shared adapter must feed the selected solution history and its increase
  into Lemaitre's explicit radius-increase-to-expansion bridge; it may not
  obtain the interpretation by weakening a bundled conclusion.
- The shared calibration model retains all seven selected indices and ten
  paper-local relation families, including the exact-universality predicate;
  changing any one fails the original context's exact semantics.
- The established calibration route and Lemaitre adapter separately expose
  `NonvacuousQualifiedDistanceVelocityCalibrationAt`, preserving large errors,
  restricted scope, and non-universality as part of the direct result; every
  one-field mutation falsifies that proposition itself.
- Calibration-model grounding is constructible from exact model retention,
  the selected sample/data setup, and explicit theory/world bridges before
  the calibration route is established.
- Exact model retention without the selected sample/data setup cannot ground
  the calibration model.
- A typed countermodel grounds a selected sample and declares every
  theory/world claim while the proportional fit and complete route are false.
- Expansion-model grounding consumes exact model retention, the selected
  homogeneous relativistic setup, explicit theory use, world representation,
  and conditional claim transfers without an established expansion result or
  radius calculation.
- A checked converse model has setup-complete expansion-model grounding while
  radius evolution and the expansion route are false; a false setup cannot be
  grounded.
- Both shared adapters prove their retention certificates, established
  results, direct nonvacuous propositions, grounding, and exhaustive claim
  transfer as separate obligations.
- The raw Lemaitre calibration route separately realizes ordinary and
  source-sensitive structural explanations of the qualified rough relation
  without exporting homogeneous expansion, the exact redshift derivation, or
  the radius estimate.
- The expansion adapter exposes a direct applicable-route theorem and derives
  a typed structural explanation without consuming either shared terminal
  bundle. The result excludes the suggested radiation-pressure cause and does
  not imply deterministic uniqueness.
- The source-facing explanation theorem executes the field/conservation and
  constant-mass calculations before applying the history-indexed expansion
  interpretation; it consumes neither the terminal constant-mass result nor a
  shared expansion endpoint.
- Source, policy, build, formal-logic, and axiom audits pass.

## Non-Goals

- proving the metric, field equations, integrations, or data reduction;
- replacing the original nebular data with modern measurements;
- attributing the later Hubble-law formulation to the paper;
- treating the radiation-origin suggestion as a causal derivation.
