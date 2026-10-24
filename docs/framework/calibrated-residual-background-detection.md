# Calibrated Residual-Background Detection

## Independent Primary-Paper Realizations

- A. A. Penzias and R. W. Wilson, *A Measurement of Excess Antenna
  Temperature at 4080 Mc/s*, The Astrophysical Journal 142 (1965), 419-421.
- D. J. Fixsen et al., *The Cosmic Microwave Background Spectrum from the
  Full COBE FIRAS Data Set*, The Astrophysical Journal 473 (1996), 576-587.

Both papers independently use one narrow observational inference. A selected
instrument and calibration reference produce a calibrated signal. A
paper-local calculation separates a candidate background from selected
contaminants, assigns uncertainty, applies selected robustness checks, and
finds those contaminants insufficient within the stated scope. Separate
interpretation and detection bridges then establish the selected background
in the declared regime.

## Retained Semantics

`Framework/CalibratedResidualBackgroundDetection.lean` retains:

- ten selected indices: description, instrument, observation, calibration
  reference, raw signal, background signal, contaminants, check suite,
  uncertainty, and regime;
- fourteen relation families for validity, observation, calibration,
  component separation, uncertainty, checks, residual stability, contaminant
  insufficiency, admissible interpretation, and detection;
- separate calibration, component-separation, uncertainty, robustness,
  interpretation, and detection-bridge calculations;
- an output-led established result that is exact selected semantics plus the
  actual setup, calibrated signal, separated
  background, assigned uncertainty, applied checks, stable residual,
  contaminant insufficiency, admissible interpretation, and scoped detection;
- a direct `NonvacuousCalibratedResidualBackgroundDetectionAt` proposition
  retaining the actual setup and all eight
  consumed outputs at one model without exact-context equality;
- a shared `CalibratedResidualObservationProcedure`, operational-access
  context, measurement-performance context, and operational-value adapter in
  which the selected observation is the procedure, the selected instrument
  implements it, and the selected raw signal is its performed record;
- a parameterized paper-local quantity representation, rather than a generic
  identification of residual-background detection with a temperature value;
- exact selected-model semantics before route applicability; and
- separate technical establishment and theory/model/world grounding.

The explanatory interface has two levels. The ordinary
`DirectStructuralCalibratedResidualBackgroundExplanationAt` requires the
complete exact technical route and explains the direct nonvacuous detection,
including setup, calibration, separation, uncertainty, applied checks,
residual stability, contaminant insufficiency, admissible interpretation, and
scoped detection. The source-sensitive
`DirectSourceStructuralCalibratedResidualBackgroundExplanationAt` requires
that same route plus a typed paper-local observational derivation. A checked
projection exposes the derivation, and another proves that every
source-sensitive explanation entails the ordinary explanation.

The shared context owns all ten selected indices and constructs one
`selectedModel`. Exact semantics is equality with that model; it cannot be
satisfied by rebuilding a model from a candidate's own instrument,
observation, calibrator, residual, uncertainty, or regime.

The adapter to `Paradigm/ExperimentalInference` exposes an explicit
`CalibratedResidualExperimentalRun` containing both the selected instrument
and selected observation. Calibration, record, control, and alternative
relations are scoped through this same run. An observation is therefore not
used as a surrogate for an experiment, and changing either the instrument or
the observation changes the foundation-level experimental setup.

The operational-value adapter captures a second independently repeated
boundary. Penzias-Wilson and Fixsen both treat the selected observation as a
performed instrument procedure whose raw record supplies the mathematical
state used in a represented temperature assignment. The framework derives a
`RecordedMeasurementAssignmentAt` only from the direct nonvacuous detection
and an explicit paper-local represented assignment. It derives an
`OperationallyEstablishedValueAt` only with an additional explicit
`FaithfullyRepresentsAt` premise. Neither paper's uncertain source route
supplies that exact-value premise: both now terminate at recorded estimates,
and their actual-temperature predicates are independent of the calculations.
Penzias-Wilson retain their residual-temperature
functional and foreground bridge; Fixsen retain their multi-method CMBR
temperature functional, Planck fit, and systematic qualifications.

The substantive theorem derives detection from the complete route. The
established result stores direct setup and outputs; checked projections
reconstruct the six implication-valued calculations and bridges. Neither
the desired background nor the conclusion is stored as proof data. Both
papers now project their complete routes to the direct model-native
nonvacuous proposition.

The paper adapters also replay the shared selected setup at every calculated
stage instead of accepting it and then using a cached local setup. Penzias-
Wilson rebuild the horn setup from shared validity, observation, reference,
raw-record, contaminant, and check-suite facts while retaining horn geometry,
maser switching, and impedance matching locally. Fixsen et al. rebuild the
FIRAS setup from the same shared observational facts while retaining
differential interferometry, black-calibrator, near-null, and full-mission
selection facts locally. Calibration, separation, uncertainty, and robustness
all run on those rebuilt setups.

The source relations retain the distinct physical procedures rather than a
renamed shared route. Penzias-Wilson's
`hornReferenceSwitchingAndForegroundAccounting` requires the horn setup,
manual switching against the helium reference, atmospheric and antenna
accounting, residual uncertainty, instrumental and sky checks, and the
interpretation and detection bridges. Fixsen's
`differentialInterferometryFullMissionTemplateSeparation` requires the FIRAS
setup, raw full-mission reduction calculation, spatial-template separation,
uncertainty assignment, alternate-analysis systematic cloud, and the two
detection bridges. Its source theorem reconstructs the established reduction
bundle from those raw setup and reduction inputs; it does not accept that
bundle as provenance.

The named `horn_setup_realizes_shared_selected_setup` and
`firas_setup_realizes_shared_selected_setup` theorems additionally combine
exact model retention with those inhabited observational setups before
theory/model/world grounding. No calibration or detection output is a
grounding premise.

## Paper-Local Content

Penzias-Wilson retain horn radiometry, antenna temperature, atmospheric and
antenna losses, isotropy, polarization, seasonal tests, frequency bounds, and
the tentative companion cosmology explanation.

Fixsen et al. retain interferometry, full-mission data reduction, Galactic
templates, Planck fitting, temperature methods, dipole analysis, spectral
distortions, the imported energy-release conversion, and deferred calibrator
detail.

The component therefore does not define microwave radiation, antenna
temperature, blackbody spectra, Galactic emission, the hot Big Bang, or any
particular instrument.

## Original-Source Physical Controls

Separate source-valued readouts retain the physical numbers and epistemic
boundaries that the paper-independent detection contract deliberately omits.
Penzias and Wilson use a cold-reference-calibrated `4080 MHz` horn, a total
antenna temperature of `6.7 K`, atmospheric contribution `2.3 +/- 0.3 K`,
ohmic loss `0.8 +/- 0.4 K`, ground backlobe below `0.1 K`, and combined
antenna loss `0.9 K`. Subtracting the atmospheric and antenna contributions
gives the reported `3.5 +/- 1.0 K` residual. The actual back-lobe value is
nonnegative and strictly below `0.1 K`, so `0.8 K + actual_backlobe < 0.9 K`:
the quoted `0.9 K` exceeds the central-ohmic-plus-backlobe sum, not necessarily
the physical sum. Central-component subtraction lies in `(3.5, 3.6] K`.
The distinct calibration, atmospheric, and ohmic uncertainties satisfy
`0.3 + 0.3 + 0.4 = 1.0 K` arithmetically without implying a confidence
level, independence assumption, or statistical propagation rule. A `0.05 K`
actual back-lobe is a logical countermodel witness, not a reported
measurement. Actual offsets and simultaneous error bounds are separate
paper-local data and hypotheses: they control deviation from central
subtraction but do not identify exact physical components. These propositions remain in
the Penzias-Wilson paper, outside the generic calibrated-background contract.
Directional, polarization, and
seasonal statements are actual bounded comparisons across distinct sampled
directions and polarization orientations, with separate positive Kelvin
tolerances and a ten-month July-1964-to-April-1965 interval. Concrete unseen
directions and later months can violate those tolerances without contradicting
the original observed claims. The added-in-proof comparison separately uses
`404 MHz`, `16 K`,
and the `lambda^0.7` bound. The companion cosmological explanation remains
possible, not a conclusion derived from one radio frequency.

Fixsen et al. instead use `6068` sky pixels, four spatial components, two
Galactic templates, and the selected `2-21 cm^-1` frequency interval. The
`2.27 cm^-1` Table 4 witness has residual `5`, uncertainty `14`, and nonzero
Galactic contribution `4` in the paper's table units. Its residual is below
the `50 ppm` peak-relative bound but not zero. The selected temperature is
`2.728 +/- 0.004 K` at `95%` confidence; the `10 microK` detector noise does
not replace systematic uncertainty. The dipole is `3.372 +/- 0.007 mK`, and
the finite-confidence distortion bounds are `|mu| < 9e-5` and
`|y| < 15e-6`. Neither an exact blackbody, exactly zero distortions, nor
exhaustive exclusion of every foreground is established.

Nineteen inhabited countermodels independently alter the horn frequency,
cold calibration, atmospheric subtraction, ohmic uncertainty, residual
budget, seasonal check, proof-note comparison, cosmology scope, FIRAS pixel
and template counts, nonzero residual and foreground, temperature and dipole,
distortion bounds, and exactness claims.

## Countermodels And Audits

Checked finite countermodels show that:

- calibration does not supply component separation;
- a separated background does not supply its uncertainty assignment;
- separation and uncertainty do not supply robustness;
- robust residual evidence does not supply an admissible detection
  interpretation;
- robust residual evidence does not supply the final detection bridge;
- every declared detection output, including the final detection proposition,
  does not reconstruct an absent selected observational setup;
- all implication-valued calculations can hold while setup is false, but the
  direct nonvacuous detection proposition still fails;
- exact selection and declared detection outputs without setup cannot ground;
- selected setup can ground while every detection output is false;
- theory/model/world grounding does not supply the technical route;
- declaring every theory and world claim true does not reconstruct an omitted
  route; and
- completed detection does not manufacture grounding;
- completed detection supplies no represented mathematical value assignment,
  recorded assignment, or operational value by itself; and
- a completed detection with a recorded represented assignment can still
  fail to establish an operational value when physical-value faithfulness is
  false; and
- a complete route, established detection, and ordinary structural
  explanation can all hold while the selected source-derivation relation is
  false.

The last countermodel proves that an observational endpoint does not identify
the instrument-specific evidence procedure that produced it.

A separate finite adapter countermodel makes the selected
instrument-observation run admissible and then changes each coordinate in
turn. Both changed runs are rejected, demonstrating that neither experimental
index is hidden inside an otherwise indistinguishable relation closure.

The exact-model sensitivity audit independently changes every selected index
and all fourteen retained relation families. Every changed index now fails
`SelectedCalibratedResidualBackgroundSemanticsAt` directly.

A separate route-shaped finite model witnesses the direct nonvacuous
detection proposition. Changing any of its ten selected data or fourteen
relation families destroys that proposition, so the route activity audit is
independent of exact-model equality.
