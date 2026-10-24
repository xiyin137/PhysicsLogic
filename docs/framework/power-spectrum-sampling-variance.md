# Power-Spectrum Sampling Variance

`PhysicsLogic/Framework/PowerSpectrumSamplingVariance.lean` is the narrow
technical component independently earned by Scott-Srednicki-White 1993 and
Knox 1995.

Its proof-free calculation model retains four selected physical indices: a
cosmological model, realization, observable, and experiment. It also retains
exactly the ten route-used semantic components: possible-realization and
observable-access relations, realization-estimate and ensemble-target maps,
observed-realization and noise-exclusion predicates, and unbiasedness,
estimator-law, variance-calculation, and positive-variance predicates. It has
no independent-replica relation: Scott-Srednicki-White use independent sky
patches only in their later paper-local area-scaling approximation.

The context owns all four indices and constructs one `selectedCalculation`
at exactly those values. A candidate calculation cannot change its ensemble
model, realization, observable, or experiment and then certify itself against
indices read back from that candidate.

Route applicability requires an exact selected-semantics certificate, the
single-realization setup, and the paper-local estimator calculation. The setup
requires both an observed selected realization and a proof that every observed
realization is that selected one; observing one member of a larger family is
not enough. A checked
theorem derives an output-led established result: exact selection plus the
actual setup, unbiasedness, calculated law and variance, positive sampling
variance, distinct possible realization estimates, sampling variation, and
failure of exact ensemble recovery. The implication-valued estimator
calculation and complete route are reconstructible eliminators, not stored
premises of the endpoint. Every established result realizes all seven shared
claims. Separate bridges are required before these model claims transfer to a
theory or represented world.

The ordinary structural explanation records only this complete common route.
The source-sensitive explanation additionally requires a typed paper-local
derivation relation. Scott-Srednicki-White's source token retains the observed
finite patch, Gaussian primordial fluctuations, and the fourth-moment/sample-
variance calculation. Knox's token retains a Gaussian full-sky, noise-free
setup and the chi-square estimator-variance calculation. Neither token is
recoverable from the established endpoint or the ordinary explanation.

The model-native endpoint is
`NonvacuousPowerSpectrumSamplingVarianceAt`. Unlike the implication-valued
estimator calculation, it directly contains a selected realization that is
the only observed one and is possible, accessible, and noise-excluded;
realized unbiasedness, law, variance,
and positive-variance outputs; two possible realizations with different
estimates; sampling variation; and exclusion of exact ensemble recovery. The
generic established result contains this direct endpoint, and both paper-local
adapters construct it.

The optional actual-measure API now gives those predicates a statistical
realization. `ActualEstimatorMomentsAt` requires a normalized probability
measure, a square-integrable real reading of the selected estimator, and its
actual first and raw second integrals. Lean derives Mathlib's variance from
those moments. `EstimatorMeasureSupportedAt` separately requires almost every
sample to be a physically possible realization with the observable available.
Positive actual variance then produces two distinct possible estimates and
excludes exact recovery. This does not require the real reading to be
injective, and it does not infer a Gaussian law from moments.

The two primary routes now require the stronger `QuadraticFieldSampling.Readout`.
It contains one actual ensemble, an observation measure, and a real measured
field. The estimator is the integral of the field's square, divided by the
observation mass, with a noise-power subtraction before the calibration gain.
Correlations and fourth moments are integrals of that same field, not
independently assigned scalars. Explicit convergence inputs yield the general
variance `gain^2 / mass^2 * (2 * integrated_C_squared + integrated_Wick_defect)`.
Only the separate Wick fourth-moment identity removes the defect. Centering,
positive gain, nonnegative noise power, and a positive squared-correlation
integral give the direct `NonvacuousQuadraticSampling` contract.

Scott-Srednicki-White's main calculation now supplies the measured-field
identification, angular measure, correlation readouts, convergence, and Wick
moments. Lean derives the mean, equations (3)-(4), positive variance, and
distinct possible accessible sky estimates. The multipole/window expansion,
sixth-moment/skewness calculation, and finite-area approximations remain
separate inputs. The older moment-only API reconstructs estimator outputs,
not the stronger source calculation.

Knox's main calculation now uses `2*l+1` actual real modes. A joint sky and
detector ensemble supplies a separately identified sky marginal. The noisy
map is the beam-smoothed signal plus detector amplitude; noise subtraction
and beam deconvolution define its quadratic estimator. Actual mode
correlations and Wick moments derive equation (4) and its noise-free limit.
The full Gaussian mode law is needed separately to derive the affine
Gaussian-square estimator law. The likelihood retains arbitrary `l >= 2`,
the lower endpoint `-w^-1 exp(l^2 sigma_b^2)`, and its Jacobian normalization;
it is not restricted to a nonnegative quadrupole estimate.

Independent consumer fields use the same finite product ensemble and two
observation slots. Equal observation mass and equal point power yield
variance 2 for perfectly correlated slots and variance 1 for independent
slots. Both satisfy the Wick fourth-moment identity, while their underlying
three-point modes are not Gaussian. Thus the test checks actual public
correlation logic without claiming a spherical sky or a full Gaussian law.

The calculation model also has a deliberately forgetful
`toObservableAvailabilityContext` projection into the philosophy layer. It
retains only that the selected observable is available on a realization that
is possible under the selected ensemble model. A
`SingleRealizationEstimatorSetup` therefore realizes a nonempty singleton
availability sector, while a countermodel with an available possible
realization but no observation shows that this weak fact does not reconstruct
observation uniqueness, noise exclusion, or the sampling setup. No observer,
procedure, apparatus, performed measurement, or physical-existence claim is
introduced by the projection.

Theory and world membership require
`SelectedPowerSpectrumSamplingVarianceSetupAt`: the same exact named model and
its single-realization setup, consisting of one selected realization that is
observed and exhausts the observed scope, is possible under the ensemble
model, supports the selected observable, and excludes instrumental noise. The generic
`theory_model_inputs_establish_grounding` theorem uses only that setup,
paper-local theory use and world representation, and conditional claim
transfers. It does not consume the estimator-law calculation, unbiasedness,
positive variance, distinct estimates, sampling variation, or failure of
exact ensemble recovery.

Scott-Srednicki-White use one context fixed by their selected model, observed
sky, patch, and finite-coverage experiment. They retain their Gaussian premise,
zero-lag estimator, beam and chopping treatment, and distribution-versus-value
distinction locally. Knox's theorem remains experiment-parameterized: each
theorem instance constructs a context whose selected experiment is that
instance's argument. Knox retains Gaussian perturbations, the full-sky
premise, and the chi-square calculation locally. Each paper constructs a named shared model and proves
exact semantic retention; neither paper-local calculation is generalized.

Countermodels distinguish missing setup, missing calculation, nonpositive
variance, absent sampling variation, experiment scope, multiple observed
realizations, and absent
theory/model/world grounding. Exact selection without an observed realization
cannot ground a model. One countermodel makes the implication-valued
estimator calculation true only because no realization is observed, then
proves that it does not exhibit the direct nonvacuous result. A positive
converse model grounds an exactly selected noise-free one-realization setup
while the estimator calculation, technical route, and direct result are false.
Declaring every theory and world claim true also does not reconstruct that
route. A separate Bool countermodel completes the technical route and ordinary
explanation while making the selected source relation false, proving that
successful sampling-variance outputs do not identify their derivation.

The retained sensitivity model has an actual observed setup and two possible
realizations with different estimates. The separate
`observed_selected_realization_without_uniqueness_is_not_single_realization_setup`
countermodel keeps both the selected and an alternative realization observed
while refuting the shared setup. Direct activity theorems show that
changing any selected physical index or any of nine route-truth-sensitive
semantic components destroys the nonvacuous result. The `ensembleTarget` map is
deliberately different: it remains observable under exact selected-semantics
equality and changes what exact recovery means, but changing it alone cannot
erase sampling variation, which excludes exact recovery for every target. The
fourteen-component audit therefore remains an exact-retention test, not a
false claim that all fourteen components are direct-truth-sensitive.

The two paper-local countermodel families now retain their quantitative
boundaries instead of using sky-label truth tables or altered framework
fields. Knox keeps the physical multipole/beam/noise domain, two positive
normalized sky weights with distinct detector-noise-free estimator values, a
positive conditional forecast uncertainty versus a larger nuisance shift, and
a valid tensor consistency relation below experimental resolution.
Scott-Srednicki-White keeps the corresponding two-sky ensemble mean, the
positive-area Gaussian-moment domain and partial equations, equation (9)'s
finite-area coefficient and several-correlation-length regime, and equation
(10)'s large-scan variance and effective-area dependence on the correlation
angle. These are source-shaped paper distinctions, not apparatus-label truth
tables.

The framework's separate `PhysicalCosmologicalSamplingReadout` audit now
retains the original source values without moving either derivation into the
common calculation model. Scott-Srednicki-White have distinct finite-patch,
zero-area-limit, large-area-approximation, qualified independent-patch, and
linear-scan branches. The finite-patch witness checks the Gaussian fourth
moment, subtraction of the squared ensemble mean, the `2/A^2` squared-
correlation integral, the experiment-convolved `1/(4 pi)` window
normalization, and the nonvanishing `8/A^3` third central moment. Its separate
limits retain `2 C_0^2` at zero patch radius and the qualified
`(1/2)(4 pi/A) C_0^2 theta_c^2` large-area approximation. Two equal-length
scans with different cosmological correlation angles have different
`sqrt(pi) theta_c alpha` effective areas and sampling variances. A `50%`
squared-temperature uncertainty is not a `50%` temperature-amplitude
uncertainty.

Knox's independent branches retain the Gaussian and isotropic full-sky
assumptions, one actually observed sky, the chi-square law with `2l+1` modes,
and the strictly positive `2 C_l^2/(2l+1)` noise-free limit. The noisy branch
retains finite positive detector weight, the Gaussian beam-deconvolved
`w^{-1} exp(l^2 sigma_b^2)` term, the exact estimator variance, and a strict
smaller-beam improvement at fixed detector weight. Foreground degradation is
retained, but the unmodeled foreground correlations are not invented. Separate
conditional forecasts keep scalar-tilt uncertainty `0.016`, tensor-ratio
uncertainty `0.11`, pivot-amplitude uncertainty `0.003`, and a larger
cosmological nuisance shift. The lowest-order `r = -7 n_T` relation is
distinguished from its scalar/tensor cosmological-constant correction.

Independent controls make the Gaussian premise, fourth-moment coefficient,
central subtraction, window normalization, beam convolution, third moment,
large-area qualification, correlation-length regime, independent-patch
qualification, scan effective area, and temperature interpretation active.
The Knox controls separately erase mode count, Gaussianity, isotropy,
full-sky coverage, the chi-square law, residual cosmic variance, one-sky
semantics, detector weight, beam deconvolution, fixed-weight comparison,
foreground qualification, fixed cosmology, nuisance dominance, tensor-order
qualification, and the cosmological correction. Epistemic contexts reject
universal inverse-area or independent-patch claims, elimination of cosmic
variance, unconditional inflationary measurements, fully modeled foreground
correlations, universal tensor consistency, and exact cosmological parameter
determination. Resolution of parameter degeneracies using higher multipoles
remains a possibility rather than an established result.
