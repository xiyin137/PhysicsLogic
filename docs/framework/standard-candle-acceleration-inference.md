# Standard-Candle Acceleration Inference

## Independent primary-paper clients

- A. G. Riess et al., *Observational Evidence from Supernovae for an
  Accelerating Universe and a Cosmological Constant* (1998), original
  `astro-ph/9805201v1` author manuscript and AJ 116, 1009-1038.
- S. Perlmutter et al., *Measurements of Omega and Lambda from 42
  High-Redshift Supernovae* (1999), original `astro-ph/9812133v1` author
  manuscript and ApJ 517, 565-586.

The papers use distinct but partially overlapping samples, different
light-curve reductions, fit progressions, and systematic-error analyses. They
independently realize one narrower inference from calibrated standard-candle
evidence to a qualified current-acceleration interpretation; independence of
their search and analysis chains does not imply statistical independence of
the observations.

## Shared route

`PhysicsLogic/Framework/StandardCandleAccelerationInference.lean` retains:

1. a selected description, sample, calibration, magnitude-redshift
   observation, cosmological model family, nonaccelerating reference model,
   fit, systematic assessment, acceleration interpretation, and regime;
2. a paper-local observational setup establishing sample selection,
   calibration, constructed data, and accessible evidence that obtains;
3. a scoped cosmological model setup selecting a valid family and the
   nonaccelerating reference;
4. a paper-local fit calculation supporting the selected model family,
   disfavoring the reference model, and selecting a preferred fit region;
5. a separate paper-local bridge interpreting that region as current
   acceleration; and
6. a paper-local robustness calculation that both preserves the result under
   assessed systematics and retains unquantified alternatives.

The established result is output-led: it retains setup and direct fit,
acceleration, and qualified-robustness outputs, while the implication-valued
calculation contracts and complete route are reconstructed by checked
theorems. It realizes `Philosophy.Evidence.SupportsModel` without asserting
theory truth, and it realizes `Paradigm.ScaleAndRegime` validity only in the
selected regime.

The complete route also realizes an ordinary
`Paradigm.ExplanationModes.StructuralExplanationContext`. Its proof-free
constraint and phenomenon independently retain all ten selected physical
objects. A source-sensitive refinement adds a typed paper-local derivation
and proposition-valued realization relation, so equality of the fitted
acceleration endpoint does not identify the calibration, fitting, and
robustness argument that produced it. Its accessor exposes that relation, and
its conservative projection forgets only the provenance while retaining the
ordinary standard-candle explanation.

Theory/model/world grounding requires the exact
`SelectedStandardCandleSetupAt`: exact selected semantics, calibrated and
constructed observational evidence, a valid scoped cosmological family, and
the selected nonaccelerating reference. Riess supplies it through
`riess_inputs_realize_selected_standard_candle_setup`; Perlmutter supplies it
through `perlmutter_inputs_realize_selected_standard_candle_setup`. Grounding
assumes no likelihood fit, reference disfavor, acceleration interpretation,
systematics assessment, or robustness output.

## Paper realizations

Riess realizes the observational route through spectral classification,
calibrated photometry, cross-band corrections, MLCS and template distances,
and assigned distance uncertainties. Its fit route uses the scoped FRW
luminosity-distance likelihood and a two-component deceleration relation.
Its robustness route retains evolution as a serious unresolved concern.

`two_method_distance_likelihood_realizes_source_structural_acceleration_explanation`
starts from the raw observational setup, distance-reduction calculation,
model setup, likelihood calculation, deceleration relation, interpretation
bridge, and robustness calculation. It accepts no established distance,
cosmological-inference, robustness, or shared terminal result.

Perlmutter realizes the observational route through matched low- and
high-redshift samples, cross-filter corrections, stretch standardization,
and corrected effective magnitudes. Its Fit A/B/C progression supplies the
primary Fit C likelihood; the accelerating-region interpretation and the
identified-error-budget refit are separate inputs. Grey dust and luminosity
evolution remain unquantified.

`stretch_fit_progression_realizes_source_structural_acceleration_explanation`
starts from the raw sample setup, standardization calculation, fit-model
setup, A/B/C progression, cosmological interpretation, and systematic
assessment calculation. It accepts no established standardized data, primary
fit, systematic assessment, or shared terminal result.

## Source-Valued Historical Controls

The neutral route remains unchanged, but separate proof-free source readouts
retain the original teams' actual selections and qualifications.

Riess et al. report 10 newly observed high-redshift supernovae, 16 total distant
objects, and 34 nearby objects; 15 distant events have spectroscopic Type Ia
confirmation, while SN 1997ck at `z = 0.97` is excluded from the preferred
spectroscopic result. The main source window is `0.16 <= z <= 0.62`.
Independent controls retain `mu_p = 5 log10(D_L) + 25`, the positive
observational-plus-peculiar-velocity variance in the weighted residual,
and the separate flat-prior results `(Omega_M, Omega_Lambda) = (0.32, 0.68)`
and `(0.16, 0.84)`. The respective acceleration significances are `2.8 sigma`
and `3.9 sigma`; the age `14.2 +/- 1.5` Gyr remains an estimate.

Perlmutter et al. instead use 42 high-redshift and 18 low-redshift objects.
Their Fit A/B/C sequence contains 60, 56, and 54 supernovae after distinct
residual/stretch and reddening exclusions. Primary Fit C gives
`Omega_M = 0.28 +0.09/-0.08` statistically and `+0.05/-0.04` from identified
systematics, conditional on the flat prior; its positive-Lambda probability
is `0.9979`, not certainty. Separate controls retain reddening, selection,
K-correction, and identified-evolution budgets while keeping grey dust and
unquantified population evolution open. Perlmutter explicitly states that the
teams shared a substantial nearby Calan/Tololo calibration sample and exactly
two high-redshift supernovae, despite their separate high-redshift search and
analysis chains. Independent countermodels reject erasing either overlap or
promoting the cross-check to statistical dataset independence. Neither finite
sample proves flatness, a unique Lambda ontology, unconditional confidence,
or the absence of all unknown systematics.

## Calibration Normalization And Nuisance Coordinates

The shared `StandardCandleCalibration.Calibration` computes, from numerical
H0 in km/s/Mpc, positive luminosity distance in Mpc, and absolute magnitude,
`calD = H0 * d_L`, `calM = M - 5 log10(H0) + 25`, and
`m = M + 5 log10(d_L) + 25 = calM + 5 log10(calD)`.
These are relations between the actual values, not separately assigned
"Hubble-free" or "log-distance" readouts. The original definitions are in
Perlmutter author TeX 439-458; Riess equations (2)-(3) are at 739-747.

Positive rescaling by s sends `(H0, M, d_L)` to
`(s*H0, M + 5 log10(s), d_L/s)`. Lean derives unchanged calD, calM, and
apparent magnitude, while the distance modulus shifts by `-5 log10(s)`.
Every positive calibration has a physically admissible alternative with a
different H0 and the same relative prediction. Fixing the absolute magnitude,
Hubble-free distance, and apparent magnitude instead identifies H0.
This exact conditional identifiability result is not a claim of zero
experimental uncertainty.

Perlmutter's existing fitted calM and calD now reconstruct a positive physical
normalization for **every** positive H0. No new mandatory H0 or independently
measured M has been added to that paper's inputs. This derived freedom is
retained in its source-mapped magnitude claim and primary fit. Riess instead
cancels H0 in the actual flat and nonflat branches of its printed FRW distance,
then retains the physical distance-modulus normalization. The comparison
allowing M to move must not be confused with Riess's Cepheid-calibrated
absolute scale (author TeX 842-882). At fixed FRW shape and fixed absolute
calibration, equal distance moduli identify the H0 value.

A separate measure theorem preserves the cosmological marginal when a
measurable map changes only nuisance coordinates **and the same probability
law is pushed forward**. Riess instantiates it with positive H0 rescaling;
Perlmutter uses its actual nuisance order (alpha, calM). It does not prove
that choosing a new prior in transformed coordinates gives the same result,
or identify the papers' likelihoods and priors. The two-dimensional density
and any necessary change-of-variables Jacobian remain properties of the
chosen law, not conclusions of the magnitude identity.

Independent consumer tests use their own positive calibration and finite
posterior, without importing paper or control witnesses. They retain the
computed acceleration probability 3/4 under nuisance pushforward, while a
new normalized law in the changed coordinates has acceleration probability
zero. Paper fidelity adds an explicit unequal-H0/same-magnitude pair and a
readout whose modulus/residual arithmetic remains correct but whose stored
logarithm fails to equal the logarithm of its actual distance.

## Deliberate exclusions

The common inference does not define or assert:

- a universal Type Ia supernova model or a shared light-curve algorithm;
- a particular FRW metric, luminosity-distance formula, likelihood, prior,
  nuisance-parameter treatment, or confidence level;
- statistical independence of the Riess and Perlmutter datasets;
- a unique cosmological ontology or an unconditional cosmological truth;
- exhaustive exclusion of systematic error; or
- the papers' separate age, fate, flatness, and cross-paper comparison
  conclusions.

## Countermodels and sensitivity

Checked countermodels establish that calibrated evidence does not perform a
cosmological fit, a preferred fit region does not supply an acceleration
interpretation, robustness to identified systematics does not close all
alternatives, and model support does not establish theory truth. A selected
evidence/model setup can be grounded with no fit output, while even true fit,
acceleration, and robustness outputs cannot ground a model whose selected
setup is false. The vacuity boundary is route-native as well: with only
observational validity false, the fit, acceleration-interpretation, and
robustness calculation contracts all hold vacuously, yet the selected setup,
complete route, established inference, and direct nonvacuous result all fail.
Technical establishment still does not manufacture external theory/world
bridges.
Riess and Perlmutter now instantiate the same route-native vacuity model in
their paper-local audits, replacing the former setup/output truth-value tokens
and independently exercising the fit, interpretation, and robustness
boundary.
Their remaining paper-local countermodels are source-shaped as well. Riess's
finite witnesses retain the luminosity/flux, FRW-distance, distance-modulus,
and positive-variance domains, then distinguish fifteen calibrated distances,
a scoped likelihood, the actual two-component deceleration equation, six
assessed systematic classes, and an explicitly open alternative. Perlmutter's
witnesses retain positive stretch, nonnegative extinction, exactly two
marginalized nuisance variables, fifty-four standardized Fit-C observations,
positive-`Lambda` preference without unique ontology, identified versus
unmodeled systematics, and the shared low-redshift, two high-redshift, and
cross-filter-correction inputs that prevent statistical disjointness. Neither
paper relies on a feature-label truth table to establish these boundaries.
Another finite model completes the selected route and ordinary structural
explanation while making an independent source-derivation relation false.
Thus the shared endpoint cannot erase the difference between Riess's
MLCS/template/snapshot likelihood route and Perlmutter's stretch/Fit-C
systematic-refit route.
Mutation audits change every selected index and every one of the eighteen
retained relation families independently.
