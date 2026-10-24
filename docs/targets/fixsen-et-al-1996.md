# Fixsen et al. 1996

## Primary Source

- D. J. Fixsen et al., *The Cosmic Microwave Background Spectrum from the
  Full COBE FIRAS Data Set*, The Astrophysical Journal 473 (1996), 576-587.
- DOI: `10.1086/178173`; arXiv: `astro-ph/9605054v1`.
- `references/paradigm/cosmology/fixsen-et-al-1996/` contains the original
  author PDF, source archive, extracted `fir96.tex` and `figures.ps`, a
  layout-preserving text extraction, provenance, and checksums.

The formalization uses the original author TeX for semantic extraction and
the stable PDF for pagination, not a later COBE review.

## Target

Parse the paper's complete logical structure:

1. retain the differential FIRAS instrument, internal and external
   calibrators, `2-21 cm^-1` band, `320` rather than `256` spectral samples,
   external emissivity above `0.99997`, sub-`1 mK` calibrator temperature
   variation, cold-instrument reflectance below `3 / 10^5`, near-null
   operation, full low-frequency data set, selected contaminants,
   alternate-analysis suite, and uncertainty;
2. expose sorting, rejection, deglitching, covariance, calibration,
   barycentric correction, destriping, and pixel-spectrum production;
3. retain frequency-by-frequency spatial separation of monopole, dipole, and
   Galactic components;
4. retain alternate templates, cuts, subsets, and chi-square thresholds as
   the robustness route underlying the systematic cloud;
5. derive a scoped microwave-background monopole detection through the shared
   calibrated-background route;
6. keep the frequency-indexed Planck-plus-residual fit, the printed Section 6
   equation-(3) linear model
   `I_0 = B_nu(T_0) + Delta T partial_T B_nu + G_0 g + p partial_p S_c`,
   and the sub-50-ppm weighted RMS/peak bound, three numerically distinct
   temperature methods with shared color/dipole frequency calibration,
   and beam-corrected dipole analysis as independent paper-local routes;
   retain the adopted CMBR temperature as a recorded, qualified estimate
   only through the recorded calibrated spectra, component separation,
   detected monopole, Planck fit, and qualified three-method assignment;
7. retain chemical-potential and Comptonization bounds with residual Galactic
   qualification, together with equations (4)-(7): the Bose-Einstein
   spectrum, its chemical-potential derivative, the optical-depth definition
   of `y`, and the Compton distortion shape;
8. expose the Wright et al. energy-release conversion as an imported
   interpretation; and
9. preserve the full external-calibrator account as deferred work.

## Logical Cautions

- A separated monopole does not by itself establish a Planck spectrum.
- A sub-50-ppm Planck fit does not assert exact blackbody equality; the
  frequency-indexed residual remains part of the formal result.
- A named blackbody fit does not supply equation (3), and named distortion
  limits do not supply equations (4)-(7).
- A performed FIRAS observation and Planck fit establish a recorded estimate,
  not equality of the actual temperature to its reported center. The physical
  temperature relation is independent; exact-value strengthening requires an
  additional faithfulness premise not supplied by the uncertain source result.
- A small fitted residual does not erase Galactic-model systematics.
- The color and dipole temperature estimates share their frequency
  calibration; they are not independent statistical observations.
- The three temperature methods are numerically distinct, and the dipole
  method's central value is not the adopted temperature.
- The raw dipole amplitude is not the published beam-corrected amplitude;
  its rounded quoted uncertainty is not exact quadrature.
- A one-sigma angular uncertainty is not the 95-percent directional interval,
  and a measured thermal dipole does not imply a peculiar velocity without
  the separate Doppler interpretation.
- The chemical-potential and Compton distortions belong to different
  redshift ranges and are fitted separately, not jointly.
- Distortion limits do not imply an energy-release bound without the imported
  cosmological conversion.
- The adopted temperature uncertainty is systematics-dominated and is not a
  true statistical uncertainty; additional systematic errors remain explicit.

The source graph's later observational routes are consumed compositionally.
The established full-data reduction retains its calculation contract, so the
monopole route can use a certified reduction output without replaying the raw
pipeline. The temperature route retains both its three-method calculation and
its recorded estimate. Route certificates establish transitive
availability only: reduction, monopole, blackbody, temperature, dipole,
distortion, energy-release, and complete-paper result steps reconstruct their
exact declared atoms from checked premise maps before applying the paper-local
calculation contracts.

The semantic route boundary is now uniform across the full FIRAS graph.
Every route is certified through its declared dependency closure; the
whole-graph theorem starts from the fourteen raw setup, calculation, imported,
and deferred-scope propositions and constructs the nine route certificates in
source order. It never accepts a predecessor route certificate as an
independent physics premise.

## Printed-Formula Domain Audit

The FIRAS countermodels retain positive physical and frequency scales together
with nonzero Bose-Einstein and hyperbolic distortion denominators while
withholding the linear-fit and distortion equations. No constant named-output
predicate replaces these distinctions.

## Original-Source Measurement And Confidence Audit

The instrument selects `2-21 cm^-1` and `320` spectral samples rather than
the earlier `256`. Its external aperture-filling blackbody has emissivity
above `0.99997`, temperature variation below `1 mK`, and cold-instrument
reflectance below `3 / 10^5`. A separate concrete witness shows that the
approximately `0.98` emissivity of the internal reference cannot replace
that external absolute calibrator.

Section 4 retains three distinct methods: external thermometry
`2.730 +/- 0.001 K`, spectral color `2.7255 +/- 0.0009 K`, and thermal
dipole `2.717 +/- 0.007 K`. The color and dipole methods share a frequency
calibration. Their agreement is therefore a qualified consistency
assessment, not independent statistical coverage or equality of central
estimates.

The original Section 4 reports `2.728 +/- 0.004 K` at 95-percent
confidence and explicitly identifies the uncertainty as systematics
dominated. Table 4's `2.27 cm^-1` row independently records a residual of
`5 kJy/sr`, a `14 kJy/sr` one-sigma uncertainty, and a nonzero Galactic
foreground of `4 kJy/sr` at the pole. The caption's approximately
`400 MJy/sr` peak supplies only an approximate scale witness; it is not an
exact calibrated measurement.

The original dipole calculation corrects `3.369 + 0.003 = 3.372 mK` for
finite beam width. Its `0.004 mK` statistical and `0.006 mK`
Galactic-model systematic contributions yield the rounded `0.007 mK`
reported uncertainty, not an exact quadrature equality. Its Galactic
direction `(264.14, 48.26)` degrees has a `0.15` degree one-sigma error and
a distinct `0.30` degree 95-percent interval. The quoted `371 km/s`
peculiar velocity additionally requires the Doppler interpretation.

The chemical-potential fit applies to `10^5 < z < 3 * 10^6`; the separate
Comptonization fit applies to `z < 10^5`. The source explicitly does not
license a joint fit of the two similar templates.

The finite distortion countermodel uses values inside the source's
95-percent limits `|mu| < 9 / 10^5` and `|y| < 15 / 10^6` while withholding
both separately imported Wright conversions, `Delta U / U = 0.71 mu` and
`Delta U / U = 4 y`. Those witness values demonstrate logical independence;
they are not reported experimental central estimates.

Eighteen independently inhabited fidelity boundaries distinguish calibration,
explicit fit formulas, retained residuals and foregrounds, correlated
temperature methods, nonstatistical confidence qualification, corrected
dipole amplitudes, rounded error propagation, angular confidence levels,
Doppler interpretation, distortion epochs, separate fit modes, and imported
energy-release conversions.

## Acceptance

- The original author paper and TeX source are archived and source-audited.
- The observation route retains the printed frequency band, sample counts,
  external-calibrator emissivity, temperature-uniformity bound, and
  cold-instrument reflectance bound as value-level Lean relations.
- The temperature route retains all three source-reported method values,
  their distinct uncertainties, the shared color/dipole frequency scale,
  and the systematics-qualified adopted temperature.
- The dipole route retains the raw amplitude, finite-beam correction,
  published amplitude, separate statistical and Galactic uncertainties,
  rounded uncertainty relation, distinct angular confidence intervals,
  and separate Doppler-to-velocity bridge.
- The distortion and interpretation routes retain the separate original
  redshift intervals, independent fit modes, confidence bounds, and the
  separately imported epoch-dependent energy-release conversions.
- Data reduction, detection, blackbody, temperature, dipole, distortion,
  imported interpretation, and deferred-scope routes remain distinct.
- The Section 6 fit retains a nonempty fitted-frequency domain,
  `I_0(nu) = B_nu(T_0) + residual(nu)`, positive peak brightness,
  nonnegative weighted RMS residual, and the strict
  `RMS / peak < 50 / 10^6` bound as real-valued Lean relations.
- The selected source-formula readout additionally retains equation (3)'s
  temperature-shift, residual-Galactic, and one selected distortion-derivative
  terms; equations (4)-(7)'s Bose-Einstein spectrum, chemical-potential
  derivative, optical-depth `y` integral, and `cosh/sinh` Compton shape; and
  explicit positive/nonzero denominator conditions.
- The formula readout is tied to the selected FIRAS fit frequency domain,
  monopole and Planck spectra, selected temperature, Galactic contaminants,
  and chemical-potential or Compton distortion objects before either route
  may consume it.
- A value-level countermodel satisfies the Planck-plus-residual equation and
  sub-50-ppm bound while refuting exact blackbody equality.
- Separate value-level countermodels keep named blackbody or distortion
  outputs true while falsifying equation (3) or equation (6), respectively.
- Reduction, component-separation, uncertainty, robustness, detection,
  blackbody, temperature, dipole, distortion, and energy-release calculations
  remain independent paper-local contracts; only their result steps apply
  them to selected predecessor outputs.
- Established data reduction retains the reduction calculation needed by later
  component-separation logic, and the established temperature scale retains
  both the three-method calculation and recorded estimate.
- Downstream semantic coverage rebuilds predecessor outputs from `ClaimsHold`
  instead of unpacking route certificates or replaying the full FIRAS setup,
  reduction, monopole, and blackbody pipeline.
- `routes_have_exact_predecessor_graph` audits the direct source graph, and
  `all_routes_are_semantically_realizable` rebuilds its transitive semantic
  closure from raw paper-local inputs rather than assumed route certificates.
- `calculation_contracts_are_independent_hypotheses` and
  `result_steps_apply_exact_semantic_inputs` audit the independent contracts,
  both formula-retention steps, and the eight result rules.
- The shared calibrated-background component retains exact selected semantics
  and consumes all route inputs. Its context owns the selected description,
  FIRAS instrument, full-mission observation, external calibrator, calibrated
  spectra, monopole, contaminants, analysis suite, uncertainty, and regime;
  the shared model is that context's `selectedModel`. Its established result
  exposes every exact observational output without collapsing monopole
  detection into the paper-local Planck fit or cosmological interpretation.
  The same full-mission route derives the direct
  `NonvacuousCalibratedResidualBackgroundDetectionAt` proposition, retaining
  the actual FIRAS setup and all eight completed outputs at one shared model;
  the six implication-valued calculations or bridges are reconstructed.
- `firas_setup_realizes_shared_selected_setup` combines exact model retention
  with the actual full-mission FIRAS setup before theory/model/world grounding.
  No calibration, separation, or detection output is a grounding premise.
- Every shared calibration, component-separation, uncertainty, and robustness
  stage rebuilds the FIRAS setup from shared validity, observation, reference,
  raw-record, contaminant, and check-suite facts plus the paper-local
  differential-interferometer, black-calibrator, near-null, and full-mission
  facts before invoking its calculation; no stage accepts and ignores the
  shared setup.
- `full_firas_analysis_realizes_structural_monopole_detection_explanation`
  realizes the ordinary explanation from the completed shared route.
  `fixsenResidualDetectionDerivationObtains` separately identifies
  `differentialInterferometryFullMissionTemplateSeparation` with the raw FIRAS
  setup, full-mission reduction, spatial-template separation, uncertainty,
  alternate-analysis robustness, interpretation, and detection bridge.
- `full_firas_inputs_realize_source_structural_monopole_detection_explanation`
  starts from the raw setup and reduction calculation and reconstructs the
  intermediate established-reduction package internally. It does not consume
  the established shared detection, ordinary explanation, Planck fit,
  operational temperature, distortion result, or energy-release reading.
- A generic countermodel proves that complete calibrated detection and its
  ordinary explanation do not recover the FIRAS derivation.
- The neutral experimental-inference realization uses the selected FIRAS
  instrument and full-mission observation as one explicit experimental run;
  both indices remain visible in calibration, record, control, and alternative
  relations.
- Every source claim and route has semantic coverage.
- The shared direct-detection witness makes all ten selected data and
  fourteen relation families route-active independently of exact-model
  equality.
- Covariance, alternate-analysis variation, and method agreement realize a
  selected scoped uncertainty assessment without promoting it to exhaustive
  source closure or statistical coverage.
- The temperature route realizes `Philosophy/OperationalValue`: the selected
  mathematical temperature functional is value-bearing
  under the calibrated full-mission record, separated and detected monopole,
  Planck fit, all three temperature methods, and every source-stated
  systematic qualifier. The resulting recorded estimate is retained by the
  complete paper theorem. Changing the independent physical-temperature
  relation leaves this theorem's proposition definitionally unchanged. An
  inhabited alternative physical value excludes exact-value establishment
  while preserving the same performed estimate; compatibility with a chosen
  error model remains an additional condition, not an inferred confidence law.
- Source, policy, build, formal-logic, and axiom audits pass.
