# Scott-Srednicki-White 1993

## Primary Source

- D. Scott, M. Srednicki, and M. White, *"Sample Variance" in Small-Scale
  CMB Anisotropy Experiments*, original `astro-ph/9305030v2` manuscript
  (May 25, 1993).
- `references/paradigm/cosmology/scott-srednicki-white-1993/` contains the
  complete original PDF, compressed author Plain TeX, extracted TeX, version
  note, provenance, and checksums.

ArXiv `v1` is a withdrawn 1 KB placeholder. The complete original submission
is `v2` from later on the same day.

## Target

Parse the paper's principal logical routes:

1. distinguish a theory's ensemble prediction from the value obtained on our
   one observed sky and represent finite sky coverage explicitly;
2. retain the statement that sample variance is independent of instrumental
   measurement precision;
3. under the paper's Gaussian-fluctuation assumption, expose the imported
   fourth-moment calculation, unbiased estimator, second-moment variance
   integral, positive variance, third moment, and positive skewness, while
   retaining author-TeX equations (3)-(6) as value-level relations:
   `<Delta_A> = C_0`, the raw and Wick-reduced fourth moment, the
   `2/A^2` squared-correlation variance integral, the
   two-point-expectation identity and `1/(4 pi)` multipole/window
   series beginning at `ell = 2`, and the
   `8/A^3` cyclic third moment;
4. realize the shared power-spectrum sampling-variance route and derive that
   distinct possible sky estimates prevent exact ensemble recovery from every
   realization;
5. retain equation (7)'s beam-convolved, rather than unconvolved, Gaussian
   autocorrelation and the circular-cap area `A = 2 pi (1 - cos theta_0)`;
6. retain equation (8)'s exact circular double integral, its integration
   limits, exponential integrand, and modified-Bessel `I_0` factor;
7. keep equation (9)'s `2 C_0^2` one-measurement limit distinct from the
   controlled `(1/2)(4 pi/A) C_0^2 theta_c^2` large-area approximation and
   the full-sky cosmic variance `(1/2) C_0^2 theta_c^2`;
8. retain the approximate enhancement factor `4 pi / A` and the conclusion
   that sampling additional sky continues to reduce sample variance;
9. encode the idealized single-multipole, Harrison-Zeldovich,
   independent-patch argument leading to the rough requirement
   `N >= approximately ell`;
10. retain both lines of equation (10), including the exact linear double
    integral, Gaussian approximation, error function, exponential correction,
    large-scan leading variance, and `sqrt(pi) theta_c alpha` effective area;
11. retain actual MAX values `theta_c = 0.5 degrees`, `alpha = 6 degrees`
    and SP91/ACME values `theta_c = 2 degrees`,
    `alpha = 9 * 2.1 = 18.9 degrees`, with explicit degrees-to-radians
    conversion and experiment-specific cosmological-model dependence;
12. distinguish the roughly 50-60 percent uncertainty in the squared
    temperature estimator from the linearized 25-30 percent uncertainty in
    predicted temperature amplitude, not an exact finite square-root shift;
13. retain the source's COBE `|b| > 20 degrees` galactic cut and reported
    `23 percent` relative amplitude-error increase;
14. retain the final claims about reconciling reported results, transparent
    comparison, and experiment design as qualified interpretive expectations.

## Logical Cautions

- An ensemble mean is not the value on every possible sky.
- Removing instrumental noise does not remove realization sampling variance.
- Gaussianity is an explicit physical assumption, not a logical consequence
  of finite sky coverage.
- Positive variance alone does not supply the paper's inverse-area formula.
- The `4 pi / A` relation is a controlled approximation beyond several
  correlation lengths, not an exact identity for arbitrary survey geometry.
- The independent-patch rule is an idealized rough guide.
- The circular region is not asserted to represent the actual MAX or
  SP91/ACME scan strategies.
- The linear-scan geometry and representative CDM correlation angles are
  explicit approximations.
- Experiment-specific uncertainty values depend on the cosmological model.
- Possible reconciliation of contemporary experiments is not a demonstrated
  empirical resolution.

## Lean Semantics

`PhysicsLogic/Papers/ScottSrednickiWhite1993.lean` defines paper-local models,
skies, patches, estimators, experiments, scan geometries, correlation models,
and multipoles. Imported Gaussian integrals, limiting formulas, scan
calculations, and numerical uncertainty conversions are proposition-valued
functions whose exact outputs are consumed by checked theorems.

The main `GaussianMomentCalculation` requires an actual measured field on a
normalized sky ensemble and a finite positive angular observation measure.
`MeasuredPatchObservationAt` identifies the selected estimator with the
average squared temperature, including the experiment's beam and chopping,
and supplies physical support on possible accessible skies.
`MeasuredPatchMomentReadoutAt` ties all first, second, two-point, four-point,
and angular-integral readouts to that same field. The shared regularity and
Wick inputs then derive `<Delta_A> = C_0`, equations (3)-(4), positive actual
variance, and distinct possible sky estimates. These results are no longer
independent outputs supplied to the main calculation.

The general variance keeps the integrated raw Wick defect explicitly; it
reduces to the source's `2/A^2` formula only when that defect vanishes.
An actual centered two-state field has nonzero power but a constant squared
estimate and zero variance. This counterexample separates nonzero signal
power from Gaussian sample variance. The third-moment/skewness,
multipole/window, and finite-area calculations remain separate inputs.
`ActualGaussianEstimatorMomentsAt` and
`MeasureGroundedGaussianMomentCalculation` remain lower-level moment
utilities; they reconstruct outputs, not the required field-level source
calculation or a full Gaussian law.

The paper and Knox 1995 independently realize
`Framework/PowerSpectrumSamplingVariance.lean`. That shared component contains
only the repeated route from one accessible realization, an unbiased
estimator-law calculation, and positive noise-independent sampling variance
to generic realization variation and failure of exact ensemble recovery.
The paper constructs a named `samplingVarianceModel` retaining the selected
model, sky, patch, experiment, estimator and ensemble maps, and every shared
relation family. Its exact semantic-retention theorem is consumed by
`SamplingVarianceRouteApplicableAt` before the established shared result is
derived. The named
`single_realization_setup_realizes_shared_sampling_variance_setup` theorem
maps the observed finite-patch setup to the shared grounding boundary without
using Gaussian moments. The established proposition is output-led: it directly
retains exact selection, the setup, estimator outputs, sampling variation, and
recovery exclusion, while reconstructing the implication-valued Gaussian
calculation and complete route. Its model-native endpoint is
`NonvacuousPowerSpectrumSamplingVarianceAt`, directly retaining the observed
noise-free sky setup, realized estimator outputs, distinct possible sky
estimates, sampling variation, and exclusion of exact ensemble recovery.
The typed `gaussianFourthMomentFinitePatchVariance` derivation separately
retains the paper's observed-patch setup, Gaussian premise, and
`GaussianMomentCalculation`. It realizes both the mechanism-neutral
structural explanation and a source-sensitive explanation. The latter cannot
be reconstructed from the shared established result.
The shared context fixes the paper's selected cosmological model, observed
sky, patch, and finite-coverage experiment; its named model is the unique
calculation at those indices, and changing any one fails exact retention.
The theory/model/world adapter keeps the selected model, observed sky, patch,
and experiment distinct. Its theory-use bridge retains finite coverage, the
zero-lag estimator, beam/chopping treatment, the predicted-distribution versus
realized-value distinction, and Gaussian primordial fluctuations; its world
bridge identifies the accessible noise-free observed sky. The shared
grounding delegates to the generic exact-model and one-realization setup
constructor. It does not assume the Gaussian fourth-moment calculation,
positive variance, finite-area scaling, or scan-specific conclusions.
Gaussian fields, chi-square distributions, CMB multipoles, correlation
functions, finite-area scaling, beams, and scan strategies remain paper-local.

`SourceMap.lean` records six routes with author-TeX line anchors and epistemic
status. `Coverage.lean` gives every atom semantics and proves a semantic
certificate for every route. Raw source assumptions and calculation contracts
are premise-free. Measurement-precision independence is its own source claim,
and the finite-area setup is assembled only from the checked sample-variance
result plus separately sourced circular-geometry and correlation-model
conditions.

All four paper-local countermodels now use physical readouts. Two positive
normalized sky weights give distinct detector-noise-free patch estimates and
their unbiased ensemble target. The reduced Gaussian-moment readout retains
positive patch area, the selected mean/zero-lag identity, correlation series,
and third-moment relation while failing equation (4)'s central-moment
identity. The finite-area readout keeps a several-correlation-length domain
and positive variance while violating equation (9)'s
`(1/2) (4 pi / A) C_0^2 theta_c^2` branch. The linear-scan readout keeps the
large-scan domain and equation (10)'s leading
`2 C_0^2 (theta_c / alpha) sqrt(pi)` variance and
`sqrt(pi) theta_c alpha` effective area for two different correlation angles,
so model-independent uncertainty fails. No constant proposition, truth
table, or altered framework field is used.

## Non-Goals

- proving Wick's theorem or the Gaussian moment integrals;
- deriving the CMB angular power spectrum from a cosmological model;
- validating the Gaussian-autocorrelation model for all experiments;
- proving the survey-area asymptotics;
- reconstructing Bayesian or Monte Carlo likelihood methods;
- updating the 1993 experimental comparison with modern CMB data;
- treating the authors' phenomenological outlook as an observed fact.

## Acceptance

- The actual original v2 PDF and author TeX are archived and source-audited.
- `GaussianMomentFormulaReadout` retains a nonempty direction domain,
  positive patch area, the selected ensemble mean and zero-lag value,
  equations (3)-(6)'s raw four-point and two-point expectation identities,
  coefficients and correlation integrands, and the explicit multipole/window
  sum. The
  source-map sample-variance result retains that formula package beside the
  generic estimator conclusion.
- Thirteen inhabited physical countermodels retain distinct noise-free sky
  estimates, partial Gaussian formulas without the full moment chain,
  positive variance without equation (9), model-dependent linear scans,
  convolved correlation without actual beam distinction, the exact circular
  integral without equality to its large-area approximation, distinct
  one-measurement and large-area limits, finite-patch enhancement above
  full-sky cosmic variance, squared-estimator uncertainty distinct from
  amplitude uncertainty, linearized conversion distinct from the exact
  finite square-root shift, nine SP91 strips distinct from one strip, the
  experiments' distinct correlation angles, and the nonzero COBE cut effect.
- Every main route terminates in a substantive Lean theorem.
- The shared sampling-variance route is realized by both this paper and Knox
  1995.
- The named calculation model retains all fourteen shared components and proves
  exact equality with the paper-induced semantics.
- The selected model, sky, patch, and experiment are context-owned, and all
  four indices directly affect route-used predicates while all fourteen
  component mutations fail the shared exact-semantics predicate.
- The Gaussian-moment route exhibits the shared direct nonvacuous
  sampling-variance proposition rather than relying on an implication whose
  setup could be absent.
- The ensemble-target map remains part of exact retention and exact-recovery
  meaning, while direct sampling variation correctly remains invariant under a
  target-only change.
- Independent-patch sampling remains in the paper-local inverse-area
  approximation rather than becoming a premise of the shared one-sky route.
- The selected calculation is grounded in the paper's statistical theory and
  represented observed sky without erasing its finite-coverage and Gaussian
  premises.
- The generic grounding certificate requires the observed, possible,
  accessible, noise-free sky setup but not the estimator calculation or its
  variance result; grounding can therefore hold while the technical route is
  false.
- Exact calculations, controlled approximations, and author expectations
  remain distinct.
- Measurement-precision independence cannot be silently imported from the
  Gaussian moment calculation or instrumental-noise exclusion.
- The finite-area setup must consume the checked sample-variance result and
  separately sourced local model conditions; independent-patch and linear-scan
  setups remain premise-free rather than inheriting unrelated prior outputs.
- Every nonempty result step reconstructs its exact `ClaimsHold` premises
  before applying the corresponding paper-local theorem, and route
  dependencies name only directly consumed predecessor outputs.
- Every claim and step has a primary-source anchor and semantic realization.
- Source, policy, build, formal-logic, and axiom audits pass.
