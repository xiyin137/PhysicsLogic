# Penzias-Wilson 1965

## Primary Source

- A. A. Penzias and R. W. Wilson, *A Measurement of Excess Antenna
  Temperature at 4080 Mc/s*, The Astrophysical Journal 142 (1965), 419-421.
- DOI: `10.1086/148307`.
- `references/paradigm/cosmology/penzias-wilson-1965/` contains the complete
  ADS scan of the original three-page article, a layout-preserving text
  extraction, provenance, and checksums.

No author TeX is known. The formalization follows the original article,
including its note added in proof, rather than later discovery narratives.

## Target

Parse the paper's complete logical structure:

1. retain the horn antenna, maser radiometer, liquid-helium reference,
   observing frequency, selected signal, contaminants, checks, uncertainty,
   and regime;
2. expose reference calibration and retain the established measured total
   antenna temperature, including the literal `6.7 K` report;
3. retain atmospheric, ohmic-loss, and backlobe accounting as a separate
   calculation, together with the literal `2.3 K` atmospheric contribution,
   central `0.8 K` ohmic loss, nonnegative actual back-lobe strictly below
   `0.1 K`, rounded conservative `0.9 K` antenna allowance, distinct
   `0.3 K`, `0.3 K`, and `0.4 K` uncertainty components, and
   `3.5 plus or minus 1.0 K` residual at `4080 Mc/s`;
4. expose the residual uncertainty and the instrumental, directional,
   polarization, temporal, and frequency checks;
5. derive only a scoped excess-background detection after an explicit
   interpretation and detection bridge, then distinguish support for the
   residual model from support for the calibrated observational theory;
6. retain the isotropic, unpolarized, and seasonally stable characterization
   only as actual finite-sample inequalities: two distinct observed sky
   directions, two distinct observed polarization orientations, positive
   Kelvin tolerances, and the ten sampled months from July 1964 through
   April 1965; neither unobserved directions nor future months are covered;
7. retain the proof-stage 404 Mc/s, 16 K minimum, the 4080 Mc/s, 3.5 K
   residual, the no-steeper-than `lambda^0.7` two-frequency ratio, and only
   then the exclusion of known radio-source types; and
8. preserve the companion-letter cosmological explanation as possible, not
   as a conclusion derived by this article.

## Logical Cautions

- A total antenna temperature is not yet an unexplained sky residual.
- An implication-valued calibration, accounting, uncertainty, robustness,
  detection, sky, or spectrum calculation is a sourced experimental contract,
  not a conclusion earned merely by naming its antecedent observation. The
  downstream result step is where selected inputs and the contract are
  applied.
- Isotropy alone does not perform atmospheric or antenna accounting.
- Agreement within the selected directional tolerance does not imply global
  isotropy; a concrete unseen direction can exceed that tolerance. Stability
  over the selected July-to-April interval does not imply future stability;
  a concrete later month can exceed the independently declared time tolerance.
- Failure of the selected contaminants to explain the residual is scoped to
  the stated checks and uncertainty.
- The actual reported uncertainty matters: the entire reported 2.5-to-4.5 K
  uncertainty interval remains positive. A merely positive central estimate
  does not suffice when its uncertainty interval still reaches zero.
- The source's back-lobe is an actual nonnegative unknown strictly below
  `0.1 K`, not the upper-bound value itself. Therefore the rounded `0.9 K`
  antenna allowance strictly exceeds the central `0.8 K + back-lobe`
  contribution. Subtraction of the central estimates lies strictly
  above `3.5 K` and no higher than `3.6 K`; the printed `3.5 K` is the
  conservative rounded accounting result, not this central-component subtraction.
- The source-reported `0.3 K`, `0.3 K`, and `0.4 K` uncertainties sum
  arithmetically to `1.0 K`. This does not claim a confidence level,
  statistical independence, quadrature rule, or historically stated
  uncertainty-propagation prescription.
- The horn setup establishes that the selected procedure is available and
  that a raw signal was actually recorded. Neither fact alone establishes
  that the excess background physically exists.
- Operational access is indexed by the selected zenith observation and
  measurement regime. It is not a free-standing property of the background
  quantity independent of the observed system.
- The article says the companion cosmological explanation is possible; it
  does not identify its cosmological origin by the observational argument.
  This is not a claim that the evidence fails to support cosmology.
- The earlier-frequency consistency remarks do not by themselves exclude
  radio sources; the note added in proof needs the 404 Mc/s minimum, the
  4080 Mc/s residual, the inferred spectral bound, and the comparison with
  known source spectra.
- The note's `lambda^0.7` statement is a sourced two-frequency inequality
  using the inverse-frequency wavelength ratio; the formalization must not
  replace it by a bare spectral-bound name or silently upgrade it to a fitted
  broadband spectrum.

## Original-Source Accounting And Proof-Note Audit

The p. 420 readout retains the `4080 Mc/s` observing frequency, `6.7 K`
total with `0.3 K` calibration uncertainty, `2.3 +/- 0.3 K` atmospheric
contribution, `0.8 +/- 0.4 K` ohmic loss, strict below-`0.1 K` ground
back-lobe bound, rounded `0.9 K` combined antenna contribution, and
`3.5 +/- 1.0 K` residual. The positive accounting witness satisfies the
printed `6.7 = 2.3 + 0.9 + 3.5` balance. The negative witness keeps the
same measured inputs and uncertainty while substituting a zero candidate
residual, so the residual conclusion must still be supplied.
The central `0.8 K` ohmic contribution and an unknown nonnegative back-lobe
strictly below `0.1 K` are retained inside the paper's real
`ReportedAccountingValuesAt` proposition, not only inside a detached
countermodel. Lean proves that the rounded `0.9 K` allowance is strictly
larger than this central-value sum and that central-component subtraction lies
in `(3.5, 3.6] K`. A finite `0.05 K` back-lobe is only an inhabited logical
witness; the original paper did not report that particular value.
The separate `0.3 K` calibration, `0.3 K` atmospheric, and `0.4 K` ohmic
uncertainties are also retained by the reported-values and complete-paper
claims. Their additive agreement with `1.0 K` is checked arithmetic, not a
reconstructed statistical prescription.
Six independent countermodels distinguish saturated versus strictly bounded
back-lobes, rounded allowances versus central foreground sums, rounded
allowances versus measured ohmic loss, aggregate error versus its actual
source components, source components versus the reported aggregate, and
rounded residuals versus central-component subtraction.
The reported `3.5 +/- 1.0 K` values additionally imply that the entire
reported 2.5-to-4.5 K uncertainty interval remains positive. A separate
physical countermodel shows that the interval around a positive 1 K central
estimate with 2 K uncertainty still includes zero, so positivity of the center
alone does not certify a genuine excess throughout its measurement interval.
No confidence level, statistical coverage, or cosmological explanation is
inferred. Central-component subtraction is not an exact physical residual.

`ForegroundErrors` now distinguishes central estimates from actual-value
offsets. The actual paper readout supplies all three centers, the bounded
backlobe, and the three reported error magnitudes. Under an explicit
simultaneous component-error-bound premise, Lean bounds the deviation from
central subtraction by `1 K`. Its conditional actual residual lies in
`(2.5, 4.6] K`, not `(3.5, 3.6] K`. This is an additive hard-bound model,
not a historical confidence or uncertainty-propagation prescription.

Concrete offsets preserve every center and error bound while changing the
physical ohmic loss from `0.8 K` to `1.2 K`, making the actual antenna loss
`1.25 K` and the residual `3.15 K` at a diagnostic `0.05 K` backlobe.
Opposed endpoint offsets produce `4.55 K`, outside the independently
reported `3.5 +/- 1.0 K` interval. This does not refute that source report:
it proves that a freely varying component-error box does not logically
supply the reported aggregate error model. Three new fidelity boundaries
retain these distinctions without assigning a probability distribution.

`ResidualRecord.recordAccess` keeps the physical residual and its additive
record error separate. `RecordConstrainsValueAt` requires a realized record
and positivity for every compatible residual. The established accounting
exports this shared constraint through
`established_accounting_constrains_residual_without_exact_temperature`.
Diagnostic pairs `(3 K, 0.5 K)` and `(4 K, -0.5 K)` give the same `3.5 K`
record within the stated `1 K` bound. They rule out exact temperature
determination without refuting the positive excess. A dedicated fidelity
boundary retains this distinction. These are error-model alternatives, not
additional historical observations or proof that the actual sky belongs
to the reported interval.

The p. 421 proof note separately retains the `404 Mc/s`, `16 K` minimum
and the `4080 Mc/s`, `3.5 K` residual. Its countermodel preserves both
frequencies, both temperatures, and the positive formula domain while
substituting a zero candidate exponent for the source's `lambda^0.7` bound.
The zero candidate residual and zero candidate exponent are logical
countermodel values, not claims that the original paper measured either.

## Acceptance

- The complete original article is archived and source-audited.
- Calibration, contaminant accounting, residual detection, sky
  characterization, proof-stage spectrum, and tentative interpretation remain
  explicit routes.
- The all-routes theorem reconstructs all seven route certificates in source
  order from ten raw setup, calibration, accounting, uncertainty, robustness,
  interpretation, bridge, sky, spectrum, and companion-possibility inputs. Its
  exhaustive corollary accepts no completed route certificate.
- Source-map calculation contracts are independent hypotheses; result steps
  apply them to selected inputs, and every semantic coverage result is rebuilt
  from its checked premise map. Route certificates establish predecessor
  availability but are never mined for output witnesses.
- `EstablishedCalibrationAndAccounting` retains the calibrated accounting
  facts together with the background-separation conclusion needed by later
  uncertainty, robustness, interpretation, and detection steps. The complete
  paper result separately retains `EstablishedCalibratedMeasurement` rather
  than silently dropping the calibrated route output.
- `ReportedAccountingValuesAt` assigns real values to the selected observing
  frequency, total temperature, atmospheric contribution, combined antenna
  contribution, residual, and residual uncertainty, and additionally retains
  the separate central `0.8 K` ohmic loss, strict actual sub-`0.1 K`
  back-lobe, and all three distinct source uncertainty components. The
  accounting result and complete paper result retain this bundle, and
  `reported_accounting_values_balance_total_temperature` checks the literal
  `6.7 = 2.3 + 0.9 + 3.5` budget without pretending to reprove calibration.
- `reported_allowance_bounds_central_ohmic_plus_backlobe` proves
  `0.8 K + actual_backlobe < 0.9 K`;
  `reported_components_bound_central_subtraction` proves
  central-component subtraction lies in `(3.5, 3.6] K`;
  `reported_component_uncertainties_sum_to_residual_budget` checks only the
  source-value arithmetic `0.3 + 0.3 + 0.4 = 1.0 K`.
- `reported_calibration_and_foregrounds_realize_measured_residual` realizes
  the complete source-valued calibration and foreground budget together with
  the literal `3.5 K` residual. The countermodel
  `named_accounting_does_not_supply_reported_residual_value` preserves those
  physical calibration and foreground inputs while withholding the reported
  residual; it does not replace measured physics by a Boolean label.
- The proof-stage route keeps the lower-frequency minimum temperature,
  comparison frequency, maximum spectral index, two-frequency bound, and
  known-source steepness comparison as explicit propositions rather than one
  opaque exclusion predicate.
- `ProofStageSpectrumFormulaAt` ties the selected comparison to the literal
  `404 Mc/s`, `16 K`, `4080 Mc/s`, `3.5 K`, and `lambda^0.7` values and retains
  the corresponding positive-domain two-frequency inequality. The established
  proof-stage exclusion and its coverage projection keep that formula package;
  a finite countermodel blocks a named spectrum calculation from supplying it.
- The spectral-exclusion calculation must not assume its own final exclusion.
  Candidate populations have two actual antenna-temperature values, and
  whole-residual accounting equates the high-frequency value to the residual
  while bounding the nonnegative low-frequency value by the observed sky.
  The separately supplied, inhabited known-source comparison is a strict
  temperature-ratio inequality. The main paper theorem derives exclusion by
  combining that inequality with the source's two-frequency bound.
  Classification and spectral values are not deduced from the residual.
  Positive, correctly ordered frequencies are domain conditions, not merely
  suggested by names; they fix the direction of the wavelength-power comparison.
  Equality at the bound and a possible smaller steep contribution remain
  explicit diagnostic boundaries; no broadband power law or absence of all
  radio contributions may be inferred.
- The shared calibrated-background component retains exact selected semantics
  and consumes all route inputs. Its context owns the selected description,
  horn instrument, zenith observation, helium reference, antenna signal,
  excess residual, contaminants, checks, uncertainty, and regime; the shared
  model is that context's `selectedModel`. Its established result exposes
  every exact observational output without promoting the possible
  cosmological explanation. The same paper-local route derives the direct
  `NonvacuousCalibratedResidualBackgroundDetectionAt` proposition, retaining
  the actual horn setup and all eight completed outputs at one shared model;
  the six implication-valued calculations or bridges are reconstructed.
- `horn_setup_realizes_shared_selected_setup` combines exact model retention
  with the actual horn setup before theory/model/world grounding. No
  calibration, separation, or detection output is a grounding premise.
- Every shared calibration, foreground-separation, uncertainty, and robustness
  stage rebuilds the horn setup from shared validity, observation, reference,
  raw-record, contaminant, and check-suite facts plus the paper-local horn,
  switching, and impedance facts before invoking its calculation; no stage
  accepts and ignores the shared setup.
- `horn_accounting_inputs_realize_structural_residual_detection_explanation`
  realizes the ordinary explanation from the complete shared route.
  `penziasWilsonResidualDetectionDerivationObtains` separately identifies
  `hornReferenceSwitchingAndForegroundAccounting` with the raw horn setup,
  reference calibration, foreground accounting, uncertainty, robustness,
  interpretation, and detection-bridge inputs.
- `horn_accounting_inputs_realize_source_structural_residual_detection_explanation`
  consumes those raw inputs directly and does not use the established shared
  detection, ordinary explanation, operational residual-temperature value, or
  tentative companion cosmology.
- A generic countermodel proves that complete calibrated detection and its
  ordinary explanation do not recover the horn derivation.
- The neutral experimental-inference realization uses the exact selected horn
  instrument and zenith observation as one explicit experimental run; the
  observation is not substituted for the experiment and the instrument is not
  hidden by the adapter.
- The philosophy adapter realizes three separate propositions: operational
  accessibility, actual performance of the recorded horn-radiometer
  procedure, and physical existence of the detected background. The first two
  follow from the horn setup; the third follows only from the complete
  calibration, foreground-accounting, robustness, interpretation, and
  detection route.
- The residual-temperature functional and its assigned numerical output are
  mathematical. The pp. 419-420 foreground-separation and detection route
  establishes a value-bearing recorded estimate, not exact physical equality
  to its center. The physical-temperature relation is independent of the
  calculation. Exact-value establishment requires a separately supplied
  faithfulness premise; neither detection nor uncertainty supplies it.
- The performed horn-radiometer procedure is explicitly linked to the raw
  antenna-signal state consumed by the residual functional. Operational value
  establishment requires that record link and the faithful representation;
  availability, performance, or subtraction alone does not supply the
  physical residual value.
- The retained-accounting eliminators reconstruct both established detection
  and the recorded residual estimate from the accounting proposition plus the
  declared uncertainty, robustness, interpretation, and detection-bridge
  contracts. They do not replay the raw calibration and accounting route.
- The support-only evidence adapter keeps evidence for the detected residual
  model separate from evidence for a theory. The latter follows only through
  an explicit model-to-theory transfer bridge and reaches the calibrated
  observational theory. Cosmological support has a separate assessment
  relation, whose value no route assumes or negates. Under performed horn
  setup, `companion_support_iff_separate_assessment` identifies exactly that
  remaining input, rather than excluding a theory constructor by definition.
- The tentative companion result contains detection and the author's
  possibility claim, without a negated-support conjunct. Its shared
  epistemic-status adapter retains only that possibility.
- Companion model assignment is also independent: it is equivalent to the
  existing `theoryUsesBackgroundModel` relation for the selected shared model,
  not excluded by a theory-constructor test. Neither model use nor possibility
  is silently converted into support.
- `complete_result_does_not_depend_on_companion_support_assessment` proves
  definitional invariance under any replacement of the assessment relation;
  the full shared detection context is also unchanged. This is a structural
  independence result, not evidence for or against cosmology.
- The source's scalar residual is exported from actual established accounting
  to `ResidualOrigin.originRecordAccess`. Nonnegative components `(3.5, 0)`
  and `(0, 3.5)` have the same total but different cosmological contributions.
  The record determines neither presence, absence, nor an exact cosmological
  temperature. A separate strict upper bound on all other residual
  contributions would entail a positive cosmological remainder; this bound
  is not supplied by the possibility statement.
- These are scalar-attribution controls, not full competing cosmologies or
  countermodels to every premise of the paper. The unspecified other residual
  is not the already-subtracted atmosphere or antenna loss, nor a known
  radio-source population excluded by the independent spectral route.
  Seventeen fidelity boundaries now have unconditional concrete witnesses;
  the former conditional unsupported-possibility boundary is removed.
- Every source claim and route has semantic coverage.
- The shared direct-detection witness makes all ten selected data and
  fourteen relation families route-active independently of exact-model
  equality.
- Source, policy, build, formal-logic, and axiom audits pass.
