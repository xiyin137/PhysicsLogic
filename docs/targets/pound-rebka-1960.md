# Pound-Rebka 1960 Formalization Target

## Primary Source

R. V. Pound and G. A. Rebka, Jr., *Apparent Weight of Photons*, Physical
Review Letters **4** (1960), 337-341.

The original APS paper and a searchable extraction are archived under
`references/paradigm/spacetime/pound-rebka-1960/`.

The original cited temperature study, Pound and Rebka, *Variation with
Temperature of the Energy of Recoil-Free Gamma Rays from Solids*, PRL **4**,
274-275, is archived under
`references/paradigm/spacetime/pound-rebka-temperature-1960/`.
Josephson's separate *Temperature-Dependent Shift of Gamma Rays Emitted by a
Solid*, PRL **4**, 341-342, is archived under
`references/paradigm/spacetime/josephson-temperature-shift-1960/`.
Its mass-change explanation is separately attributed, not treated as a
reference cited by the main experimental article. Article boundaries are
explicit because the original page scans include adjacent papers.

## Required Formal Content

`PhysicsLogic/Papers/PoundRebka1960.lean` must distinguish:

1. the recoil-free source, absorber, detector, and physical 74-foot vertical
   tower baseline, kept distinct from the reversal-effective 148-foot
   two-way height difference;
2. opposite-Doppler sensitivity calibration from the target observation;
3. temperature correction, monitor, source-absorber interchange, and a
   close-baseline offset control that is distinct from the tower baseline;
4. genuinely distinct upward and downward directions and records from their
   corrected shifts, followed by a
   separate calibrated observed-shift extraction that consumes Doppler
   sensitivity calibration, temperature/systematic controls, and reversal
   data;
5. the average of the upward and downward shifts as a diagnostic of an
   offset of other origin, the short-baseline offset estimate, their reported
   agreement, and the explicit qualification that the short-baseline test is
   inexact because only part of each absorber area is involved;
6. the assumption that the inherent source-absorber offset is unchanged by
   inversion from the calculation isolating gravity;
7. the observed two-way shift and uncertainty from the Einstein prediction,
   with the prediction consuming the reversal-effective baseline and retaining
   the literal `148 = 2 * 74` feet relation, the cited Einstein 1911
   weak-field potential law `DeltaPhi = g h`, the fractional frequency law
   `delta_nu / nu = -DeltaPhi / c^2`, positive local gravity and reference
   light speed, the doubling of the one-way potential under reversal, the
   negative predicted sign, and the reported
   `-(5.13 plus or minus 0.51) x 10^-15` and predicted
   `-4.92 x 10^-15` fractional shifts;
8. finite-uncertainty agreement and the literal reported ratio
   `1.05 plus or minus 0.10` from exact equality;
9. the redshift interpretation bridge from the calculations it interprets;
10. support for the selected terrestrial model from support for a complete
   gravity theory, with an explicit transfer required between them, while
   exact local position invariance remains unclaimed;
11. the paper's stated limit on substantially higher precision.

`Coverage.lean` now treats route certificates only as predecessor-
availability witnesses. Reversal records, calculation contracts, the
interpretation bridge, precision scope, evidence accessibility, evidence
obtention, and the model-support bridge are explicit premise-free source
claims. Every nontrivial result step recovers its exact selected atoms from
`ClaimsHold` before applying the matching paper-local theorem. The reported
value bundle is derived from the calibrated observed shift, predicted shift,
and agreement calculation, then consumed by the controlled result.

## Acceptance Criteria

- Every control relation used by the final result is explicit.
- A relation merely named as upward/downward propagation cannot realize
  reversal when the selected directions or records collapse to one value;
  the final qualified result retains the distinct reversal geometry.
- The short-baseline offset check cannot be the same selected baseline as the
  tower experiment; a named close-baseline relation at an equal baseline is
  rejected, and the final result retains that distinction.
- Reversal observations remain independent empirical evidence rather than a
  logical consequence of apparatus construction alone.
- The reversal average, short-baseline offset estimate, their qualified
  agreement, and the partial-absorber-area limitation are explicit and remain
  distinct from gravity isolation.
- The inversion-stability premise remains visible as a theorem parameter.
- Qualified offset-diagnostic agreement does not imply inversion stability.
- The shared `ControlledResonanceModelTest` realization selects the actual
  recoil-free gamma resonance, distinct rising/falling configurations,
  opposite-Doppler calibration, finite reported uncertainty, and affirmative
  redshift-agreement branch; its source calculation separately retains the
  independent inversion-stability premise and 74-to-148-foot geometry.
- The source-sensitive shared explanation retains the original reversal
  arithmetic, two-way baseline formula, and reported finite shift/ratio
  values; the qualified realization preserves its precision limitation, and
  selected-model support still requires an independent evidence bridge.
- Prediction and observed-shift calculations remain separate hypotheses.
- `OriginalTwoWayBaselineFormulaAt` keeps the physical 74-foot tower
  baseline distinct from the 148-foot reversal-effective comparison and
  retains the value-level doubling relation; `PredictedShiftCalculation`
  applies the imported Einstein prediction to the effective baseline rather
  than silently reusing the tower baseline.
- `LocalTerrestrialPotentialDifferenceAt` retains positive local gravity,
  positive selected height, and the actual potential equation `DeltaPhi = g h`;
  `gravitationalPredictionCalculatedAt` retains this equation at both the
  physical tower and reversal-effective baselines, positive reference light
  speed, and `delta_nu / nu = -DeltaPhi / c^2` at the effective baseline.
- Checked deductions prove that reversal doubles the one-way gravitational
  potential, that the effective prediction uses twice the one-way potential,
  and that the selected prediction has the negative sign retained by the
  final qualified experimental result.
- The prediction atom exposes the full potential-height equation, frequency
  formula, doubled potential, and redshift sign to independent semantic
  coverage rather than retaining only an opaque imported relation.
- Actual value-backed countermodels separate correct 74-to-148-foot geometry
  from the potential law, the potential law from the Einstein frequency law,
  an incorrectly substituted one-way prediction from the two-way prediction,
  the reported `-4.92 x 10^-15` mantissa from the actual potential-frequency
  equation, and an unsigned potential-frequency calculation from the required
  negative redshift sign; a separate witness realizes every positive-scale,
  height, potential, frequency, and sign condition simultaneously.
- Einstein's weak-field formula is accurately identified as imported from
  the original 1911 paper cited by Pound and Rebka, rather than represented
  as a verbatim equation printed in the 1960 experimental article.
- A named reversal-effective-baseline relation cannot manufacture the
  74-to-148-foot formula; the checked countermodel keeps the relation true
  while assigning the wrong effective length.
- `ReportedTwoWayShiftValuesAt` retains the measured shift, measured
  uncertainty, prediction, agreement ratio, and ratio uncertainty as real
  values rather than names attached to opaque predicates; the dimensionless
  ratio has its own `Ratio` carrier rather than reusing `Shift`.
- `agreement_calculation_retains_reported_two_way_shift_values` derives that
  bundle only from the selected observed shift, prediction, and agreement
  calculation; the controlled result must consume it explicitly.
- The observed-shift calculation contract is applied only after calibration,
  controls, and reversal records are available; raw reversal records do not
  directly become the calibrated two-way shift.
- The controlled agreement retains that the selected redshift model is a
  model of the Einstein gravity theory.
- Inversion stability remains an independent premise rather than a
  consequence of the experimental controls.
- The established result retains uncertainty and precision scope.
- `qualified_result_retains_inversion_stability_uncertainty_and_scope`
  projects the inversion-stability premise, finite-uncertainty agreement, and
  reported precision limitation from the final qualified result.
- `qualified_result_retains_inexact_offset_diagnosis` projects the offset
  diagnostic, including its partial-area qualification, from the final result.
- Checked countermodels separate reversal records from inversion stability,
  short-baseline diagnostic agreement from inversion stability,
  finite-uncertainty agreement from exact shift equality, a named agreement
  predicate from the literal reported ratio, a named two-way-baseline
  relation from the original height arithmetic, and support for the selected
  terrestrial model from support for the containing gravity theory.
- These countermodels are value-backed rather than case-label truth tables:
  distinct rising/falling records retain the Table-I `-19.7` and `-15.5`
  corrected averages while an inherent offset drifts; the qualified diagnostic
  retains their `-17.6` half-sum, a nearby short-baseline estimate within a
  positive uncertainty, and half-area sampling; raw records retain observed
  values and temperature corrections but fail the sensitivity, `0.03 C`
  resolution, corrected-shift, and positive-uncertainty requirements; and the
  reported `-5.13`, `-4.92`, and `0.51` shift values satisfy the explicit
  uncertainty inequality without becoming equal.
- The remaining named-relation witnesses are value-backed as well: the
  named-ratio witness retains `-5.13`, `-4.92`, `0.51`, and `0.10` while its
  ratio value is zero; the arithmetic witness retains the distinct Table-I
  records and `-19.7`/`-15.5` while both named residuals vanish and the
  half-sum/difference outputs are wrong; the geometry witnesses retain signed
  directions, record indices, and zero observation residuals while collapsing
  exactly one selected pair; and the baseline witness retains the 74-foot
  tower and six-inch close control while an incorrectly retained 74-foot
  effective baseline fails the 148-foot doubling formula.
- The evidence witness retains zero accessibility, acquisition, model-support,
  and model-theory residuals but theory-support residual one. It therefore
  exercises the shared evidence contract with an actual selected experiment
  and model while rejecting transfer to the containing theory, without
  `Unit` carriers or constant support predicates.
- The generic evidence result requires an explicit support bridge and does
  not manufacture theory support.
- Accessible and obtained experiment evidence are explicit source-map atoms,
  not hidden parameters of the model-support theorem.
- Route certificates establish dependency availability only; substantive steps
  reconstruct their exact selected `ClaimsHold` premises.
- Every source-map atom and route has exhaustive semantic coverage.
- Source, policy, build, formal-logic, and axiom audits pass.

## Count-Level Acceptance

The current refinement must additionally retain:

- Integer gated counts with separate positive live exposures; raw count
  subtraction becomes a rate contrast only after exposure normalization.
- An actual normalized source/transmission convolution and opposite
  quarter-cycle gate integrals for sinusoidal Doppler modulation. Positive
  scales, response integrability, and an actual local derivative are
  explicit; no universal Lorentzian shape is silently imposed.
- Measured opposite-Doppler gain and its nonzero condition. The first-order
  convention `q=v/c` is not an exact odd finite-velocity relativistic shift.
  Calibration differences retain nonlinear and counting residuals; the sum
  retains the unknown common zero offset.
- Recoil-free phonon occupation conservation separately from the first-order
  mass-loss lattice-energy change. The negative coefficient
  `-C_L/(2*m*c^2)` additionally requires harmonic sharing and the actual
  internal-energy derivative in a consistent mass normalization.
- Counting-weighted source and absorber temperature histories, separate
  material laws, positive temperatures, and a correction error budget
  containing both local linearization and thermometer errors. Equal mean
  temperatures alone need not cancel a nonlinear thermal shift.
- The actual corrected period estimator `contrast/gain-estimatedThermal`.
  Its identity retains zero contrast, gain-transfer, line-nonlinearity,
  count, and thermal residuals. Normalized nonnegative period weights imply
  at least one actual positive-weight period.
- The computed identity
  `difference = 2*oneWayGravity + offsetDrift + reconstructionResidual`.
  Inversion stability removes only intrinsic-offset drift. A deterministic
  gravity-error bound needs a separate residual bound, not a reported RMS.
- A proper partial absorber-area sample with normalized illumination
  weights. An inhabited half-area example agrees exactly with the reversal
  average while the full weighted offset changes under inversion.
- A supplied probability law on actual counting/calibration experiments,
  finite first, second, and cross moments, and an actual estimator variance.
  Its identification with reported RMS is an explicit statistical input.
  Covariance is retained in the reversal variance. Neither unbiasedness of
  inverse calibration nor confidence coverage follows automatically.
- The literal fourteen Table-I rows, including simultaneous-calibration
  markers, kept distinct from the final ten-day report. Undocumented raw
  counts, weights, covariance, and unrounded reductions are not invented.
- The printed last-row nonexact addition, together with a constructed
  possible unrounded sum within the displayed precision. This is not an
  author-approved correction or a recovery of the actual raw reduction.
- The printed ratio `1.05 +/- 0.10`, separate from `513/492`, the exact
  quotient of the printed shifts. Their compatibility is proved without
  assuming an exact quotient or a rounding certificate.
- Offset diagnosis, gravity isolation, observed extraction, and agreement
  inputs stated as lower physical data, statistical domains, or empirical
  numbers, never as the conclusion they are meant to derive. Coverage
  exposes actual records, RMS, and the residual identity.
- Fourteen new inhabited fidelity boundaries, giving 33 overall. Counting
  diagnostics are explicitly distinguished from a fully controlled mean
  response or the historical noise distribution.
- Actual use of the public measurement decoder and ambiguity APIs, with a
  separate consumer importing no paper or production countermodels. Its
  calibrated affine mean-response example has positive gain and absolute
  temperatures; it does not claim a noise-free historical reconstruction.

The response and lattice representations, quantitative approximation
controls, sampling model, imported gravity law, and interpretation remain
visible conditional inputs. Completing this logical reconstruction does not
prove a microscopic material theory or reconstruct unpublished data.
