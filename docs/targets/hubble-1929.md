# Hubble 1929 Target

## Primary Source

Edwin Hubble, *A Relation between Distance and Radial Velocity among
Extra-Galactic Nebulae*, Proceedings of the National Academy of Sciences 15
(1929), 168-173, DOI `10.1073/pnas.15.3.168`.

The original six-page article and searchable OCR are stored in:

- `references/paradigm/cosmology/hubble-1929/`

## Formal Scope

`PhysicsLogic/Papers/Hubble1929.lean` must capture:

1. the 46 available radial velocities and selection of 24 nebulae with
   individual distance estimates;
2. the dependence of the distance scale on the Cepheid zero point;
3. resolved-star, brightest-star, and cluster-mean-luminosity distance
   criteria, including their stated caution and probable errors;
4. the indicated distance-velocity correlation;
5. introduction of distance as the coefficient of the solar-motion `K`
   term;
6. the separate 24-object and 9-group solutions, each with its own solar
   reflex coefficients and inhabited sample; the grouped equation is not
   evaluated with the individual or adopted solar correction;
7. the reported coefficients `465 +/- 50` and `513 +/- 60` km/s/Mpc and the
   adopted round value `500`, retaining central values and optional quoted
   uncertainties as real equalities; the derived inequality `465 < 500 < 513`,
   the overlapping quoted probable-error bands `[415,515]` and `[453,573]`,
   and the distinct shared candidates `475` and `500` do not turn the reused
   observations into independent samples or uniquely determine the adoption;
8. the distinct residual means of 150 and 110 km/s interpreted as individual
   and group peculiar motions, respectively, with their numerical distinction
   checked rather than stored as opaque labels;
9. the inhabited four-object Virgo subset, actual object-by-object membership
   in the 24-nebula sample, the printed common distance of two million
   parsecs, its universally checked most-distant status and shared cluster
   motion, its special influence on the fit, and the need for more distant
   data;
10. the all-22-nebula mean check, kept distinct from the velocity-derived
    absolute-magnitude-distribution comparison, whose sample excludes the
    low-velocity object from that 22-object pool. Table 2 reports `v=-25 km/s`
    and `v_s=-65 km/s`, hence corrected central velocity `v-v_s=40 km/s`.
    The conditional peculiar-motion comparison uses `v-v_s-K*r`, an
    independently assigned distance, and an explicit relative tolerance;
    neither the observed sign alone nor the table supplies that distance.
    An admissible assignment still keeps motion and magnitude in range, so
    the object need not be an exception;
11. the conclusion of a roughly linear relation dominating the selected
    velocity distribution;
12. the downstream NGC 7619 check, retained as consistency with the already
    stated conclusion rather than as a premise establishing it;
13. the first-approximation and restricted-distance-range qualifications;
14. the possibility, but not establishment, of a de Sitter interpretation
    and the decision that detailed consequences are premature.

The individual coefficient's `+/-50` is a quoted probable error, not a
validated modern coverage interval. Its direct foundational
`UncertaintyAssessmentContext` selects the quoted fit assessment while
retaining both shared Virgo peculiar motion and distance-scale uncertainty as
relevant unquantified sources. It proves that the assessment is open and
nonexhaustive and explicitly withholds a statistical-coverage license. The
separately adopted `500` lies in both quoted bands but has no quoted
uncertainty of its own.

## Observer And Fit Semantics

`RadialVelocityReadout` computes corrected velocity `u=v-v_s` and peculiar
velocity `w=u-D`, where `D=K*r`. The actual angular solar reflex is
`X*cos(alpha)*cos(delta)+Y*sin(alpha)*cos(delta)+Z*sin(delta)`.
The residual-aware equation derives both `epsilon=w` and `u=D+epsilon`.
A consistent observer change subtracts the same projected velocity from
`v` and `v_s`; both `u` and `w`, and the relative-smallness condition, survive.

The individual Cartesian report is `(-65,226,-195)`, the grouped one
`(3,230,-133)`, in km/s. Their printed apex reports `(A,D,V0)` are
`(286 degrees,40 degrees,306 km/s)` and `(269 degrees,33 degrees,247 km/s)`;
the adopted report is `(277 degrees,36 degrees,280 km/s)`.
Distinct reported speeds force distinct selected solar solutions.
The individual and grouped Cartesian squared norms are `93326` and `70598`,
not the corresponding printed speed squares `93636` and `61009`.
The formalization preserves this discrepancy without repairing the source
or asserting that all central values are jointly exact physical parameters.
The original does not give the nine group memberships, all sky coordinates,
or a fitting algorithm: the numerical reductions remain explicit inputs.

To interpret the qualitative comparison, assume `D>0`, `0<=eta<1`, and
`|u|<=eta*D`. Lean derives `w<0` and
`(1-eta)*D <= |w| <= (1+eta)*D`. The tolerance is an explicit formal parameter,
not a numerical bound attributed to Hubble. For the positive corrected NGC 404
central velocity, these conditions actually imply `0<|w|<D`, not `D<|w|`.
The validation calculation supplies comparison inputs, not the derived
peculiar-motion conclusion.

Controls retain the original tabulated velocities while using constructed
distance effects: `D=40` gives `w=0`, and `D=400` gives `w=-360` with
`eta=1/10`. Neither is asserted to determine NGC 404's distance. The separate
NGC 278 check reproduces Table 2's `1.52 Mpc` from `(650-(-110))/500`,
fixing the solar-correction sign. An independent thirteen-theorem client
uses a different sky direction, Cartesian correction, coefficient, distance,
and observer shift; it does not reuse the production countermodel witnesses.

## Shared Framework Boundary

Lemaitre 1927 supplies the independent comparison for
`Framework/NebularDistanceVelocityCalibration.lean`.

The Hubble adapter maps only:

- the selected nebular sample and assigned distance and velocity data;
- selection and calibration of a proportional relation;
- observational uncertainty and restricted distance range;
- non-establishment of an exact universal law;
- the paper's roughly linear relation.

Solar-motion components, grouping, residual values, peculiar motions,
Virgo-cluster influence, luminosity-distribution checks, the downstream NGC
7619 consistency check, the low-velocity exclusion and its peculiar-motion
qualification, and the
possible de Sitter interpretation remain paper-local. The shared framework
does not infer homogeneous cosmic expansion.
Its finite individual/grouped diagnostic retains the same assigned catalogs
and distinct printed coefficients. It supplies neither cosmic sampling
variation nor an ensemble target. The original pp. 170-171 do not specify a
precise least-squares algorithm; the shared label is only an individual fit.
The actual solar-corrected radial-product and fixed-weight loss identities now
use `NebularRadialData`. Its paper-local adapter retains the selected angular
solar-reflex projection exactly. A finite physical-fit hypothesis derives the
shared nonempty positive-distance scale comparison; the shared comparison
alone neither supplies a fit nor transports its tolerance or stellar distance
calibration. Grouping and fitting procedures are not part of this component.
The two historical probable-error bands, their real-valued overlap and
nonunique candidates, the independent adoption of `500`, and the
Virgo/distance-scale open-source assessment likewise remain paper-local; they
must not become assumptions of Lemaitre's shared calibration interface.
The paper itself concludes only a roughly linear relation and emphasizes that
it is a first approximation over a restricted distance range. The adapter
fixes all seven corresponding values in the paper-local context, obtains its
unique `selectedModel`, proves exact retention of those values and all ten
relation families, and combines that certificate with the selected sample and
assigned data in `hubble_calibration_setup_realizes_shared_selected_setup`.
The qualified conclusion must additionally prove
`qualified_conclusion_exhibits_nonvacuous_shared_calibration`. The direct
shared result retains the selected sample, assigned data, proportional fit,
adopted coefficient, uncertainty, restricted range, non-universality, and
rough relation at one model. The finite shared audit must show that changing
any of the seven selected values or ten relation families destroys that
direct qualified result.
Its theory/world interpretation additionally requires only the selected
24-nebula sample with assigned distance and radial-velocity data. A named
grounding theorem consumes this setup and explicit semantic bridges without
using proportional fitting, coefficient calibration, independent validation,
uncertainty or range assessment, or the rough-relation conclusion.

The source-facing calibration adapter begins earlier than the completed
qualified conclusion. `hubble_source_inputs_make_shared_calibration_route_applicable`
constructs the shared raw route from the observational setup, the
distance-weighted `K`-term model selection, the separate 24-object/9-group
fit calculation, the adopted-coefficient calculation, independent-validation
calculation, and qualified assessment.
`hubble_source_inputs_realize_structural_qualified_calibration_explanation`
therefore explains only the selected qualified rough relation. The typed
`HubbleQualifiedCalibrationDerivationObtains` relation retains this
sample-fit-validation-assessment chain, and
`hubble_source_inputs_realize_source_structural_qualified_calibration_explanation`
preserves that provenance without turning it into Lemaitre's redshift route
or a cosmological explanation.

## Printed-Formula Domain Audit

The distance-weighted solar-motion countermodel retains a positive selected
nebular distance while withholding the residual-aware equation of condition.
No constant named-output predicate replaces this distinction.

## Actual Distance Calibration

The original pp. 168 and 170 distinguish the externally supplied distance
scale from fitting the observed radial velocities. `DistanceScaleCalibration`
contains actual object-indexed distances, velocities, sky angles, solar reflex
and coefficient values. Its selected-data adapter uses the paper framework's
whole functions, not detached numerical readouts. The individual, grouped,
and adopted coefficient/solar pairs remain separate.

For lambda>0, `r'=lambda*r` and `K'=K/lambda` preserve the actual radial
readout, corrected velocity, peculiar residual and finite weighted residual
sum. For positive K and lambda!=1 the coefficient changes. This is fit-only
calibration degeneracy: it does not say that every transformed assignment
satisfies the independently supplied Cepheid calibration. The fitted output
retains this distinction for all three selected source solutions.

An exact nonzero distance anchor fixes this rescaling parameter, but not
every other fitting ambiguity. A controlled positive reference distance gives
`|lambda-1|<=e_r/r_ref`. With `0<ell<=lambda`, the corresponding coefficient
bound is `|K/lambda-K|<=K*e_r/(ell*r_ref)`. These are explicit sufficient
conditional reconstructions, not the reported probable-error estimates or a
recalculated zero point. No group membership or fitting algorithm is supplied.

An inhabited two-object control has distances (1,2), observed velocities
(700,1050), actual solar reflex 100 and K=500. Its residuals are (100,-50).
The lambda=2 calibration has distances (2,4) and K=250 with the same readouts
and tolerance. These are physical inference diagnostics, not historical
measurements. The individual/grouped solutions' shared observations are not
reinterpreted as independent validation data.

## Observational Scope Countermodel Audit

A proof-free numerical readout separately retains the selected 24-nebula
sample and 9 groups, positive assigned distance and velocity, the
distance-weighted model residual, the individual/grouped `465 +/- 50` and
`513 +/- 60` fits, adopted `500` coefficient, `150` and `110` km/s peculiar
motion scales, restricted distance domain and a nonzero residual function,
two proposed de Sitter displacement components and a nonzero prediction
residual, the downstream `7.8` versus roughly `7` million parsec distance
comparison, Virgo perturbation and explicit four-object count, and the
all-22 mean check at `1.4` million parsecs and `745` km/s separately from
the excluded low-velocity object's large peculiar-motion ratio.

Checked value-level witnesses show that assigned observations do not
calculate a fit, a selected model does not produce two fits, the two fits do
not select `500`, overlapping probable-error bands contain both `475` and
`500` and therefore do not uniquely select a coefficient, a restricted noisy
relation is not an exact universal law,
possible de Sitter effects are not a verified explanation, independent checks
do not erase quoted uncertainty, a distant consistency check does not
establish the original relation, individual residuals do not establish the
grouped scale, generic Virgo influence does not select four objects, and the
all-22 mean does not imply the distinct low-velocity exclusion scope. No
enum-to-Prop truth table supplies these physics distinctions.

## Acceptance Criteria

- Every source-map atom has proposition-valued semantics.
- Every named route has a checked semantic realization.
- Distance construction, proportional fitting, validation, conclusion, and
  cosmological interpretation remain distinct routes.
- Both reported fits and the adopted round coefficient remain explicit.
- The coefficient reports are formula-level: the selected coefficient value
  equals the quoted central value and its optional uncertainty equals the
  quoted uncertainty. The adopted `500` has no quoted uncertainty.
- "Intermediate" means strict ordering of the actual coefficient values,
  rather than an unconstrained proposition-valued structure field. The fit
  route independently derives its non-singleton probable-error-band overlap
  before consuming a separate `500` adoption decision, and the completed
  result retains the open foundational uncertainty assessment.
- The two residual means are formula-level real values, and a checked theorem
  derives their inequality. A central coefficient value alone does not supply
  an uncertainty report.
- The indicated correlation and distance-weighted solar-motion model, the
  24-object/9-group solutions, and the adopted round coefficient are three
  source-ordered contracts. The checked model feeds the two-solution
  intermediate; the final calibrated fit consumes that intermediate plus the
  adoption calculation through
  `established_individual_and_grouped_fit_and_adoption_calibrate_distance_coefficient`,
  rather than obtaining all three stages from one opaque calculation.
- The residual-aware p. 170 equation of condition is a separate source-map
  output between the selected model and the numerical fits. Coverage
  reconstructs it from `EstablishedProportionalModel`, and a finite
  countermodel shows that merely naming a distance-weighted solar-motion
  model does not supply the displayed equality.
- Route certificates establish predecessor availability only; every
  premise-bearing result is reconstructed from its checked source-map premise
  list before the paper-local theorem is applied.
- Exhaustive semantic coverage starts from eight raw data, calculation,
  assessment, and interpretation-scope inputs rather than accepting completed
  route certificates as extra hypotheses.
- The individual and grouped residual profiles remain distinct, retain their
  reported 150 and 110 km/s means, and carry separate peculiar-motion
  interpretations.
- The Virgo qualification retains an actual four-object subset of the
  individual sample, a proof that the subset is inhabited, the printed
  two-million-parsec distance for every member, object-by-object parent
  membership, universally maximal parent-sample distance, and the
  shared-motion influence on the fitted relation. A selected
  two-megaparsec Virgo member with a three-megaparsec parent object proves
  that correct subset assignment alone does not establish maximality.
- The all-22-nebula mean check does not silently supply the separate
  velocity-derived luminosity-comparison scope: that scope retains the
  excluded object's membership in the 22-object pool, the large-relative-
  peculiar-motion comparison derived from solar-corrected relative smallness,
  the explicit distance-assignment and tolerance inputs, and the statement
  that the object need not be an exception. The original `-25` and `-65`
  tabulated contributions admit zero peculiar motion for a constructed
  distance effect `40`. Small raw velocity, even with the original negative
  sign, does not supply the required relative-peculiar-motion inference.
- The NGC 7619 check is a separate downstream route that consumes the
  qualified rough-linear conclusion; it does not help establish that
  conclusion.
- The final relation retains its uncertainty, restricted-range, and
  first-approximation scope.
- The raw de Sitter possibility, non-establishment, and two-redshift-source
  scope is a premise-free author hypothesis. The qualified interpretation
  reconstructs both that scope and the certified rough relation from checked
  premises; the raw scope alone is not the interpretation route's output.
- A possible de Sitter effect is not promoted to an established explanation.
- The shared epistemic-status adapter realizes exactly possibility without
  establishment for the de Sitter interpretation; it does not infer falsity,
  evidential support, or an author-level acceptance stance.
- Calibration-model grounding is constructible from exact model retention,
  the selected sample/data setup, and explicit theory/world bridges before
  any proportional fit or qualified conclusion.
- Exact model retention without the selected sample/data setup cannot ground
  the calibration model.
- A typed countermodel grounds a selected sample and declares every
  theory/world claim while the proportional fit and complete route are false.
- The shared adapter proves exact model retention, applicability, the
  established result, direct nonvacuous qualified calibration, grounding, and
  exhaustive claim transfer.
- The raw Hubble calibration chain independently realizes ordinary and
  source-sensitive structural explanations of the qualified rough relation
  without consuming the shared established endpoint.
- Source, policy, build, formal-logic, and axiom audits pass.

## Non-Goals

- recomputing Hubble's distances, solar motion, residuals, or fit;
- replacing the 1929 measurements with modern data;
- treating the adopted coefficient as the modern Hubble constant;
- inferring homogeneous expansion from Hubble's paper alone;
- treating a rough restricted relation as an exact universal law.
