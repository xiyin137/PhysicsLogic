# Calibrated and Controlled Experimental Inference

This note records the cross-domain pressure behind
`Paradigm/ExperimentalInference.lean`. The Lean module, not this note, is the
formalization.

## Repeated logical contract

The neutral context keeps ten relation families separate:

- admissibility of the selected experiment;
- performance of a calibration;
- applicability of that calibration to the target record;
- production of the target record;
- indication of a selected readout;
- observation of a paper-local control result;
- consideration of a named alternative;
- exclusion of that alternative by a particular control result;
- admissibility of a physical interpretation;
- detection of the interpreted phenomenon.

`CalibratedReadoutAt` requires the first five relations.
`SelectedAlternativesExcludedAt` requires a nonempty selected family and an
explicit control witness for every member. `ControlledCalibratedReadoutAt`
combines those two results. A paper-local interpretation calculation and a
separate detection bridge then yield `EstablishedControlledDetectionAt`.

Model discrimination is not built into detection. It follows only when
explicit bridges transfer the established controlled detection to support
for one model and failure of support for a rival in
`Philosophy/Evidence.lean`.

## Non-implications

Finite countermodels establish that:

- calibration and indication do not establish an arbitrary accuracy
  standard;
- observing a control result does not itself exclude an alternative;
- excluding every selected alternative does not exclude every considered
  alternative without a coverage premise;
- controlled detection does not uniquely identify the phenomenon.

The positive coverage theorem is correspondingly explicit: selected
exclusions become exhaustive only when the selected family covers every
considered alternative.

## Independent realizations

### Wu et al. 1957

The paper-local adapter uses the gamma-anisotropy calibration, beta-asymmetry
record, field reversal, two unpolarized specimens, and the three exact
artifact exclusions. The physical interpretation remains the separate
reflection-symmetry argument, and the final phenomenon is parity violation in
the selected cobalt-60 beta decay. The adapter does not turn those three
artifact classes into every conceivable experimental error.

### Garwin, Lederman, and Weinrich 1957

The paper-local adapter uses the delayed positron record as both calibration
and target record for the precession scan, together with the stopped-pion
isotropic control and its selected field-induced counting alternative. The
physical interpretation remains the separate parity argument for the
pion-muon decay chain. Its numerical control ratio, fit, magnetic moment,
rotation, model comparison, and material extensions remain outside the
neutral experimental context.

Together with Wu, this paper also realizes the narrower
`Paradigm/ExperimentalSymmetryInference.lean` contract. That theorem requires
the physical reflection, admissible related angular configurations, the
equality predicted by law invariance, and the controlled measured distinction
before deriving explicit symmetry breaking.

### Rabi et al. 1939

The adapter retains frequency and homogeneous-field calibration as a pair,
the lithium-7 resonance-minimum record, and strong-path-field suppression of
uncontrolled weak-field transitions. Detector-minimum interpretation and the
physical magnetic-projection transition remain separate relations. The
paper's later isotope assignment, moment extraction, line-shape assumptions,
and unresolved physical-effect/error alternatives remain paper-local.

### Penzias-Wilson 1965 and Fixsen et al. 1996

`Framework/CalibratedResidualBackgroundDetection.lean` realizes the neutral
paradigm once for its independently reused technical route. Calibration,
component separation, selected checks, residual stability, and insufficiency
of selected contaminants produce a controlled readout only after all route
calculations hold. Admissible background interpretation and physical
detection remain separate. Both papers expose the resulting neutral detection
through their exact context-owned residual-background models.

## Archived primary sources

- `references/paradigm/nuclear-particle-physics/wu-et-al-1957/wu-et-al-1957-original.pdf`
- `references/paradigm/nuclear-particle-physics/garwin-lederman-weinrich-1957/garwin-lederman-weinrich-1957-original.pdf`
- `references/paradigm/atomic-molecular-optical/rabi-1939/rabi-1939-original.pdf`
- `references/paradigm/cosmology/penzias-wilson-1965/penzias-wilson-1965-original.pdf`
- `references/paradigm/cosmology/fixsen-et-al-1996/astro-ph_9605054v1.pdf`
- `references/paradigm/cosmology/fixsen-et-al-1996/source-v1/fir96.tex`

## Boundary

The shared paradigm does not define detector response, uncertainty models,
statistical significance, nuclear polarization, magnetic resonance,
foreground subtraction, blackbody spectra, or the truth of a physical
theory. Those remain paper-local or in independently justified technical
frameworks. The shared content is only the logical composition of calibrated
readout, witnessed scoped exclusions, interpretation, detection, and
conditional evidence transfer.
