# Riess et al. 1998

## Primary Source

- A. G. Riess et al., *Observational Evidence from Supernovae for an
  Accelerating Universe and a Cosmological Constant*, original
  `astro-ph/9805201v1` manuscript, submitted May 15, 1998 and published in
  *The Astronomical Journal* 116, 1009-1038.
- `references/paradigm/cosmology/riess-et-al-1998/` contains the original v1
  PDF, complete author source archive, extracted TeX, provenance, and hashes.

## Target

Parse the paper's principal logical routes:

1. construct the high-redshift sample from discovery, spectral Type Ia
   classification, redshift measurement, calibrated photometry, and host-light
   subtraction, while excluding the unclassified highest-redshift object from
   the primary result;
2. convert observations to rest-frame quantities with color- and phase-aware
   cross-band corrections and derive luminosity distances through the MLCS,
   template, and separately qualified snapshot methods, retaining the printed
   definition `D_L = sqrt(L / (4 pi F))` on its positive-flux domain;
3. compare the corrected distance-redshift data with the scoped
   Friedmann-Robertson-Walker family, retaining the physical parameter-domain,
   including both nonnegative matter and exclusion of bouncing non-big-bang
   models, together with Gaussian-independence, peculiar-velocity, and prior
   assumptions used by the likelihood calculation, while retaining the printed
   curvature-dependent FRW luminosity-distance integral,
   `mu_p = 5 log D_L + 25`, and weighted-residual `chi^2` equations;
4. distinguish preference for positive `Omega_Lambda` from the further
   two-component-model interpretation `q_0 < 0` as current acceleration,
   retaining the printed relation
   `q_0 = Omega_M / 2 - Omega_Lambda`;
5. derive the paper's eternal-expansion and dynamical-age conclusions from
   separate imported calculations rather than treating them as synonyms for
   acceleration;
6. retain the cross-method, sample-cut, extinction, selection, local-void,
   lensing, and contamination checks, together with the explicit statement
   that evolution remains a serious concern for future study;
7. assemble the complete scoped conclusion without promoting statistical
   preference to unconditional physical truth.

## Logical Cautions

- Corrected apparent magnitude is not definitionally luminosity distance.
- A named luminosity-distance relation does not by itself supply the printed
  positive-flux formula `D_L = sqrt(L / (4 pi F))`.
- Calibrated distance data are a certified predecessor result, while the FRW
  family, likelihood, priors, and domain restrictions are local fit
  assumptions; they are not bundled into one setup proposition.
- A fitted FRW parameter region depends on the selected model family,
  likelihood, priors, sample, and calibration.
- A named predicted-distance-modulus or chi-square relation does not by itself
  supply the source-printed logarithmic or weighted-residual equation.
- The nonflat `sinn` form of the FRW distance equation has a removable
  zero-curvature singularity; the flat-universe branch is retained as an
  explicit continuous-limit clause rather than literal division by zero.
- The paper excludes both negative matter density and the bouncing/non-big-
  bang region where its luminosity-distance equation is not solvable; these
  are distinct domain restrictions.
- In the two-component model, acceleration requires
  `Omega_Lambda > Omega_M / 2`. With nonnegative matter this implies positive
  `Omega_Lambda`; positive `Omega_Lambda` alone does not imply acceleration.
- The primary MLCS and template probabilities use their own chi-square
  functions, data, and proper normalizers. Marginalizing `H_0` retains the
  joint acceleration event, not merely the positive-Lambda event.
- The printed weak boundary and strict `q_0 < 0` probability agree because
  these posterior densities give the coasting line zero measure. They do not
  agree for an arbitrary posterior with a coasting atom. A flat prior is a
  separate one-dimensional measure with acceleration threshold `1/3`.
- The two-component deceleration relation is a separate physical premise, not
  hidden inside the acceleration-interpretation bridge.
- A named two-component deceleration relation does not by itself supply the
  printed equation `q_0 = Omega_M / 2 - Omega_Lambda`.
- Two distance estimators agreeing does not prove that both are unbiased.
- Failure of the assessed systematics to remove the signal does not prove that
  no unmodeled systematic or alternative explanation exists.
- The finite countermodels retain fifteen calibrated distances and positive
  variances, scoped fit stages, the actual two-component acceleration
  relation, six assessed systematic classes, and an explicitly unmodeled
  alternative; the distinctions are not encoded by renamed truth-value
  features.
- The high-redshift sample and its quoted confidence levels are historical
  paper outputs, not modern observational inputs.
- Eternal expansion and the age estimate require additional cosmological
  calculations beyond the acceleration inference.

## Lean Semantics

The selection refinement follows original author TeX lines 1438-1525.
`StandardCandleSelection.Population` separates apparent peak magnitude,
phase-dependent detection magnitude, the modeled light-curve correction,
and residual scatter. Nonnegative population weights and efficiencies in
[0, 1], with strictly positive detected weight, realize selected weighted
means. After standardization the distance error is the residual; selection
changes its mean, not the canceled shape term. Two actual populations retain
the difference of their residual shifts in the relative distance comparison.

A sharp-limit control selects the bright tail but has exactly zero distance
bias after correction. Another control rejects an empty detected population
despite Lean assigning a value to its totalized mean. Constant residuals have
zero selection shift without necessarily giving zero absolute calibration
error, as the independent consumer demonstrates. These are finite physical
diagnostics, not reconstructed survey populations. The Gaussian intrinsic
and residual laws, cadence, limiting magnitudes, and the reported 0.02/0.04
cosmological-parameter biases remain simulation inputs outside these new
deductions. The main robustness route still keeps its empirical assessment
and the unmodeled selection concerns explicit.

The posterior refinement rereads original author TeX lines 757-841 and
1004-1050. `AccelerationPosteriorCalculation` supplies the method-specific
weighted residual representation, restricted uniform prior, nonzero finite
normalization, and separate reported acceleration bounds. The main theorem
derives and retains `AccelerationPosteriorEvidence`; both the interpretive
bridge and the shared standard-candle route require it. The 99.5-percent
MLCS and greater-than-99.9-percent template bounds remain explicit imported
numerical calculations, not a new refit or a derivation from quoted sigmas.
Constructed measures distinguish positive-Lambda mass from acceleration,
pointwise Gaussian weights from proper normalization, and weak from strict
boundaries. None is identified with the historical fitted posterior.

`PhysicsLogic/Papers/RiessEtAl1998.lean` defines paper-local supernova
samples, observations, calibration procedures, distance data, cosmological
models, likelihood output, systematic assessment, and physical
interpretations. Every empirical reduction and numerical fit is represented
as a proposition-valued calculation hypothesis used by a checked theorem.
The established results retain the resulting physical outputs, not those
implication-valued calculation hypotheses. They also retain five source-printed
value-level formulas: equation (1),
`D_L = sqrt(L / (4 pi F))`, conditional on nonnegative intrinsic luminosity
and positive observed flux; equation (2), the curvature-dependent FRW
luminosity-distance integral with explicit curvature identity, positive
radicand/integrability domain, nonflat `sinh`/`sin` branch, and flat-limit
clause; equation (3),
`mu_p = 5 log D_L + 25`, conditional on a positive Mpc distance;
equation (4), the finite weighted-residual `chi^2` sum with positive
variance denominators; and the selected two-component relation
`q_0 = Omega_M / 2 - Omega_Lambda`. They now include the 15-object
spectroscopic sample, 0.25-0.28 magnitude distance excess, 3-4 sigma
positive-`Lambda` preference, the two flat-universe `Omega_Lambda` estimates,
2.8-3.9 sigma acceleration range, `q_0 = -1.0 +/- 0.4`, the
`14.2 +/- 1.5` Gyr age, and the 3-4 sigma eternal-expansion result.
The cosmological fit and acceleration bridge consume certified distance data
separately from the local cosmological-model setup, so the observational
reduction is not hidden inside a fit wrapper.
`Coverage.lean` now treats route certificates only as predecessor-
availability witnesses. Every nontrivial result step recovers its exact
selected atoms from `ClaimsHold` before applying the matching paper-local
theorem. In particular, the scoped acceleration step recovers calibrated
distance data, the FRW setup, printed FRW luminosity-distance formula,
printed distance-modulus formula, chi-square formula, fit calculation,
interpretation bridge, the
two-component deceleration relation, and its printed value-level equation as
nine distinct checked premises. The calibrated-distance step likewise
recovers the printed luminosity-distance definition separately from its
empirical reduction contract.

The paper and Perlmutter et al. 1999 independently realize only the narrow
`Framework/StandardCandleAccelerationInference.lean` route. The shared model
retains the selected sample, calibration, corrected observation, scoped model
family, nonaccelerating reference model, fit, systematic assessment,
interpretation, and regime. Riess-specific filters, light-curve algorithms,
confidence values, age, fate, and named systematic mechanisms remain local
to the Riess formalization rather than being generalized into the shared
component.
The Sections 4-6 adapter additionally derives the direct nonvacuous shared
proposition from the paper's established distance, inference, and robustness
routes. This proposition retains all five physical stages without using the
exact-model certificate as physical evidence.
The stronger source-sensitive adapter starts instead from the raw sample,
distance-reduction, FRW likelihood, two-component deceleration, and
robustness premises. Its typed source token retains the combined
MLCS/template/snapshot route and cannot be reconstructed from the shared
acceleration endpoint alone.

## Non-Goals

- proving the FRW luminosity-distance formula or statistical asymptotics;
- recomputing photometry, cross-band corrections, light-curve fits, or
  confidence levels;
- validating Type Ia explosion models or dust distributions;
- asserting that the 1998 analysis exhausts modern dark-energy evidence;
- identifying a positive fitted cosmological constant with literal truth
  independently of the paper's model and interpretation bridges.

## Acceptance

- The domain of equation (2) is the image of the allowed posterior parameters,
  not all cosmology objects. Finite-path radicand positivity is not identified
  with a complete big-bang history; the source's nonbouncing restriction stays
  a separate input.
- Equation (3) supplies an actual Mpc unit, positive distance, and the exact
  logarithmic relation at every selected model and fit observation. A unit
  implication whose antecedent never holds cannot substitute for this input.
- Each method's actual posterior chi-square is derived to be the nonnegative
  weighted sum computed from those same physical distances. An independent
  two-observation API client obtains chi-square 2 with unequal variances;
  this is a contract diagnostic, not a historical refit.
- The actual flat and nonflat FRW equations cancel the explicit H0
  normalization, and the Mpc distance-modulus relation consumes that same
  positive physical distance rather than an independently assigned logarithm.
- Positive scale changes retain relative magnitude predictions only when
  absolute calibration is shifted with them; at fixed FRW shape and absolute
  calibration, equal distance moduli identify H0. This is not a claim of
  uncertainty-free measurement or freedom within the Cepheid-calibrated fit.
- Nuisance-coordinate invariance pushes forward the same probability law;
  it does not silently replace the original prior in new coordinates.
- Original v1 PDF and author TeX are archived and source-audited.
- Every main route terminates in a substantive Lean theorem.
- Fit assumptions, imported calculations, systematic checks, and residual
  concerns remain explicit.
- Every implication-valued calculation contract is introduced independently;
  established distance, fit, robustness, and consequence results retain only
  their setup and terminal outputs.
- The fit-model setup is premise-free, while the established inference
  explicitly consumes certified distance data and the calculation outputs.
- The two-component deceleration relation is an explicit premise-free
  source-map claim, its printed equation is a second premise-free claim, and
  both are selected premises of the acceleration-inference step.
- The luminosity-distance definition is a premise-free source-map claim and a
  selected premise of the calibrated-distance step.
- The predicted-distance-modulus and chi-square equations are premise-free
  source-map claims and selected premises of the acceleration-inference step.
- The curvature-dependent FRW luminosity-distance equation is a premise-free
  source-map claim and a selected premise of the acceleration-inference step.
- Coverage uses certificates only for dependency availability and reconstructs
  every substantive result's exact selected `ClaimsHold` atoms.
- The scoped fit retains both physical-domain restrictions, and the shared
  adapter's model-family validity consumes them rather than silently dropping
  them.
- The exact shared model is retained before route applicability.
- `riess_inputs_realize_selected_standard_candle_setup` maps established
  calibrated distance data and the scoped FRW comparison setup to the exact
  shared pre-fit setup used by grounding; it consumes no likelihood,
  acceleration, or robustness output.
- The paper derives the inhabited direct shared inference, and exhaustive
  framework tests make all ten selected data and eighteen relations active.
- The source-sensitive explanation is derived from raw paper calculations,
  not from `EstablishedDistanceData`, `EstablishedCosmologicalInference`,
  `EstablishedRobustnessAssessment`, or a shared terminal result.
- A shared converse countermodel proves that a complete acceleration route
  and ordinary explanation do not determine Riess's source derivation.
- Technical output and theory/model/world grounding remain independent, while
  grounding requires the physically instantiated evidence/model setup.
- Named systematics realize a scoped uncertainty assessment while evolution
  and unexcluded alternatives remain explicitly relevant and unquantified.
- Every source-map route has an exhaustive semantic realization theorem.
- Vacuity countermodels show that a true implication with absent setup cannot
  establish a terminal paper or shared-framework result.
- Formula countermodels show that named luminosity-distance,
  FRW-distance, predicted-distance-modulus, chi-square, and deceleration
  relations do not determine the source-printed equations.
- Route countermodels use source-shaped numerical and count witnesses; no
  constant-proposition premise or `InferenceFeature` truth table substitutes
  for the flux, FRW, variance, fit, acceleration, or systematic distinctions.
- Source, policy, build, formal-logic, and axiom audits pass.
