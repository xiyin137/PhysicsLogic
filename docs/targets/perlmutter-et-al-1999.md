# Perlmutter et al. 1999

## Primary Source

- S. Perlmutter et al. (The Supernova Cosmology Project), *Measurements of
  Omega and Lambda from 42 High-Redshift Supernovae*, original
  `astro-ph/9812133v1` manuscript, submitted December 8, 1998 and published in
  *The Astrophysical Journal* 517, 565-586.
- `references/paradigm/cosmology/perlmutter-et-al-1999/` contains the original
  v1 PDF, complete author source archive, extracted TeX, provenance, and
  hashes.

## Target

Parse the paper's principal logical routes:

1. construct the 42-object high-redshift and 18-object low-redshift input from
   spectral classification, redshift measurement, calibrated photometry, and
   consistently restricted low/high-redshift procedures;
2. produce corrected rest-frame peak magnitudes using cross-filter,
   Galactic-extinction, time-dilation, and stretch-width standardization;
3. fit the corrected magnitude-redshift relation to the scoped FRW family
   while simultaneously treating absolute-magnitude and width-slope nuisance
   parameters, retaining the printed two-dimensional probability obtained by
   integrating the joint four-parameter density over both nuisance variables,
   and comparing Bayesian, frequentist, flux, and magnitude fits;
4. retain the progression from inclusive Fits A and B to the reddening-robust
   primary Fit C rather than projecting the preferred result directly from a
   stored field;
5. represent the identified extinction, Malmquist, cross-filter, and
   metallicity error budget and the alternative subset/model checks;
6. preserve the authors' explicit unquantified grey-dust and luminosity-
   evolution loopholes even after the identified-systematic refit;
7. derive positive-cosmological-constant preference, current acceleration,
   and Hubble-time age as distinct scoped conclusions;
8. record that the Riess analysis is an important independent high-redshift
   search and analysis cross-check while its low-redshift data and two
   high-redshift objects are not statistically independent of this paper;
9. assemble the complete paper result without converting model-relative
   evidence into unconditional truth.

## Logical Cautions

- Standardization is an empirical calibration, not a theorem that every Type
  Ia supernova has one luminosity.
- Marginalizing nuisance parameters does not remove model-family dependence.
- Bayesian and frequentist agreement is a robustness check, not an identity
  of inferential meanings.
- Rejecting the flat `Lambda = 0` reference model does not by itself identify
  a unique ontology or equation of state.
- Identified systematic uncertainty is not total possible systematic
  uncertainty.
- The two supernova-team papers repeat the technical inference independently,
  but their observational inputs are only partially statistically independent.
- The finite countermodels retain fifty-four standardized observations,
  positive-`Lambda` preference with multiple compatible ontologies, six
  identified and two open systematic mechanisms, and the shared low-redshift,
  two high-redshift, and K-correction inputs; these distinctions are not
  encoded by renamed truth-value features.

## Lean Semantics

The selection refinement follows original author TeX lines 915-1027.
`malmquistBiasReadout` supplies four numerical means: the population and
selected distance-error means for low and high redshift. The former opaque
`malmquistDifferenceBoundedAt` field is now a defined inequality on their
actual difference of selection shifts. With sign convention high minus low,
the bound is [-0.01, 0.03] mag. Explicit component assumptions (low shift in
[-0.04, 0] and high shift -0.01 mag) derive this source envelope; the established
systematics theorem carries it to the selected-minus-reference contrast.
Those numerical assumptions are the paper's conservative estimates, not
guarantees obtained from the stretch histograms or a new survey calculation.

The shared finite-population API realizes these means through nonnegative
weights and detection efficiencies with positive detected mass. It derives
the residual shift after shape standardization. Two inhabited populations
with identical full two-category selected shape distributions still have
different negative distance biases; a common bias does cancel in the relative
comparison. A separate consumer constructs different populations and obtains
a nonzero relative shift through the public API. Matching shape distributions
alone cannot certify cancellation. Detection phase and peak magnitude remain
distinct, but the historical completeness tests, numerical correlation 0.35,
continuous population model, and simultaneous slope/zero-point refit are not
reconstructed here. No cosmological-parameter error or confidence level is
deduced from a magnitude bound alone.

The posterior refinement rereads original author TeX lines 461-502 and
1344-1378. `PrimaryPosteriorCalculation` supplies normalization of the
selected Fit C joint density, its nonnegative-matter domain, the reported
99.8-percent positive-Lambda bound, and a separate acceleration-region
bound. The acceleration threshold is declared explicitly; no exact
acceleration probability is invented from the positive-Lambda percentage.
`PrimaryPosteriorEvidence` retains an actual marginal measure, proved equal
to the existing printed inner `cal M_B` and outer `alpha` integrals. Both
the main interpretation and shared route require this evidence. The
correlated-error fit is not replaced by Riess's independent-error Gaussian
likelihood. Identified-systematic refits and their at-least-99-percent
positive-Lambda conclusion remain separate. Constructed posterior controls
test positive Lambda versus acceleration and maximization versus nuisance
integration; they are not historical PDFs or refits.

`PhysicsLogic/Papers/PerlmutterEtAl1999.lean` defines paper-local samples,
standardization data, corrected magnitudes, fit variants, nuisance parameters,
systematic assessments, and cosmological interpretations. Imported empirical
and numerical work appears as proposition-valued theorem parameters. The
established results retain their direct outputs rather than storing those
implication-valued parameters. They include the 54-object primary Fit C,
`0.8 Omega_M - 0.6 Omega_Lambda = -0.2 +/- 0.1`, the flat-universe
`Omega_M = 0.28` estimate with separate statistical and identified-systematic
errors, at least 99 percent confidence for positive `Lambda`, the
0.15-magnitude/15-percent dimming required of a zero-`Lambda` alternative,
and the `H_0 t_0` estimates `0.93 +/- 0.06` and
`0.96 +0.09/-0.07` for a flat universe.

The selected low/high samples are now also indexed by paper-local supernovae.
For every selected sample member, the formalization retains author-TeX
equation (1),
`m_B^effective = m_R + Delta_corr - K_BR - A_R`. For every primary-fit
member it retains the labeled FRW relation,
`m_B^effective = m_R + alpha(s-1) - K_BR - A_R` together with the
parameter-indexed prediction
`M_B + 5 log D_L(z; Omega_M, Omega_Lambda)`. Because the paper fits
noisy data, Lean keeps their residual explicit rather than asserting every
observation equals every model prediction. The base-ten logarithm and
positive Hubble-free luminosity distance are explicit in Lean: the former is
`Real.log d / Real.log 10`, while the latter remains an imported
physics value map.

The fit-model setup also retains the author-TeX nuisance formula
`P(Omega_M, Omega_Lambda) =
 integral integral P(Omega_M, Omega_Lambda, cal M_B, alpha)
 d cal M_B d alpha`.
`PrintedNuisanceMarginalizationFormulaAt` uses an explicit selected-fit joint
probability-density readout, nonnegativity, inner and outer
`MeasureTheory.Integrable` hypotheses, and a nested Lebesgue integral whose
inner variable is `cal M_B` and outer variable is `alpha`, matching the printed
differential order. `AllPrintedPrimaryFitNuisanceMarginalizationFormulae` is
owned by `FitModelSetup`, consumed by the primary-fit route, and retained by
`EstablishedPrimaryCosmologicalFit`; a reduced countermodel proves that a
named nuisance fit alone does not imply the integral equality.

Together with Riess et al. 1998, the paper realizes only
`Framework/StandardCandleAccelerationInference.lean`. The shared component
does not identify the two teams' light-curve methods, sample cuts, error
budgets, confidence values, or remaining loopholes.
The Sections 3-6 adapter additionally derives the direct nonvacuous shared
proposition from the established standardized-magnitude, primary-fit, and
systematic-assessment routes, while retaining the open grey-dust and
luminosity-evolution outputs.
The stronger source-sensitive adapter starts instead from the raw sample,
cross-filter/stretch standardization, Fit A/B/C progression, acceleration
interpretation, and systematic-refit premises. Its typed source token cannot
be reconstructed from the shared acceleration endpoint alone.

At the paper-route boundary, the selected FRW family and nuisance-fit
procedure are now an explicit `FitModelSetup` atom rather than a hidden Lean
parameter folded into a conclusion. Standardization, fit progression,
interpretation, systematic, and consequence calculations remain premise-free
source contracts. Each dependent result reconstructs its meaning from checked
`ClaimsHold` premises, and the whole six-route graph is built from the seven
raw paper-local hypotheses instead of assumed route certificates.

## Non-Goals

- reproducing the 60-supernova likelihood table or observational reductions;
- proving statistical coverage or Bayesian consistency;
- deciding among a cosmological constant and other negative-pressure models;
- erasing the historical sample overlap between the two teams;
- updating the paper's measurements with later supernova or CMB data.

## Acceptance

- The source definitions calD = H0*d_L and calM = M - 5 log10(H0) + 25
  reconstruct the same fitted prediction and residual for every positive
  H0. No independently measured H0 or absolute magnitude is required as a
  new premise. The derived freedom is retained in the primary fit.
- An inhabited unequal-H0 pair retains both Hubble-free quantities and the
  apparent magnitude, rejecting unique H0 inference from relative photometry.
- Nuisance pushforward preserves the original cosmological law with the
  paper's actual (alpha, calM) order; no equality of reassigned priors or of
  the Riess and Perlmutter probability laws is asserted.
- Original v1 PDF and author TeX are archived and source-audited.
- Every main route terminates in a substantive Lean theorem.
- The exact primary Fit C route and residual loopholes are semantically visible.
- The selected FRW/nuisance fit model is an explicit source-map premise.
- The printed corrected-magnitude and FRW magnitude-redshift relations are
  sample-indexed value equalities, retained from established standardized
  data plus the exact fit-model setup and consumed by the primary fit; a
  reduced countermodel rejects a name-only substitute.
- The printed nuisance-parameter marginalization is an admissible-parameter,
  selected-Fit-C equality between a marginal cosmology density and the
  nested integral of the joint four-parameter density, with integrability and
  nonnegativity explicit; a separate countermodel rejects a name-only
  nuisance-fit substitute.
- Calculation contracts are independent source hypotheses; established
  standardized data, primary fit, systematic assessment, and consequences
  retain only setup and direct outputs.
- Dependent route conclusions consume exact checked premises, and exhaustive
  coverage reconstructs every route from raw hypotheses.
- The exact shared model is retained before route applicability.
- `perlmutter_inputs_realize_selected_standard_candle_setup` maps established
  standardized magnitudes and the Fit C model setup to the exact shared
  pre-fit setup used by grounding; it consumes no likelihood, acceleration,
  or systematic-robustness output.
- The paper derives the inhabited direct shared inference, and exhaustive
  framework tests make all ten selected data and eighteen relations active.
- The source-sensitive explanation is derived from raw paper calculations,
  not from `EstablishedStandardizedMagnitudeData`,
  `EstablishedPrimaryCosmologicalFit`, `EstablishedSystematicAssessment`, or
  a shared terminal result.
- A shared converse countermodel proves that a complete acceleration route
  and ordinary explanation do not determine Perlmutter's source derivation.
- Technical output and theory/model/world grounding remain independent, while
  grounding requires the physically instantiated evidence/model setup.
- The identified error budget realizes a scoped uncertainty assessment while
  grey dust, luminosity evolution, and other unmodeled loopholes remain open.
- Every source-map route has an exhaustive semantic realization theorem.
- A vacuity countermodel prevents a true implication with absent setup from
  counting as a terminal result.
- Formula and route countermodels use source-shaped domains and count
  witnesses, including positive stretch, nonnegative extinction, and exactly
  two nuisance parameters; no constant-proposition premise or `FitFeature`
  truth table substitutes for the fit, ontology, systematic, or input-overlap
  distinctions.
- Source, policy, build, formal-logic, and axiom audits pass.
