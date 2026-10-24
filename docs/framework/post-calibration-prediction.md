# Post-Calibration Prediction

`PhysicsLogic/Framework/PostCalibrationPrediction.lean` captures a narrow
inference independently realized by Kaplan-Savage-Wise 1998,
Bedaque-Hammer-van Kolck 1998, and Epelbaum-Gloeckle-Meissner 1999.

The shared route requires:

- a paper-local description valid in a declared regime;
- a calibration that fixes the selected input;
- a target distinct from the designated calibration target;
- an explicit statement that the target requires no additional calibration;
- a separate paper-local calculation of that target.

The established proposition is output-led: exact selected semantics are
conjoined with `NonvacuousPostCalibrationPredictionAt`. It requires the valid
description, completed calibration, excluded target, no-additional-calibration
claim, and target prediction to hold together at one selected model rather
than remaining inside an implication-valued calculation. The setup,
target-calculation contract, and complete route are reconstructed from this
endpoint. A finite Boolean model realizes it. A separate countermodel keeps
the target calculation implication true while the setup is false, and direct
mutation theorems show that all four selected indices and all five relation
families affect the completed prediction itself.

The context owns the selected description, calibration, target, and regime
and derives one exact `selectedModel`; candidates cannot certify themselves
by supplying their own four indices. KSW binds the chosen coupled channel,
S-wave fit, mixing-angle target, and leading order. Bedaque-Hammer-van Kolck
bind the running three-body force, one datum, energy-dependence observable,
and low-energy regime. Epelbaum-Gloeckle-Meissner bind the NNLO potential,
low-partial-wave fit, excluded target, and elastic regime. Direct mutation
theorems reject every changed index and every changed relation family.

The model also projects to the mature neutral prediction semantics in
`Philosophy/Representation`. A `CalibratedPredictionDescription` retains the
description together with the calibration that fixed its selected input, and
the selected target defines a singleton observable sector. The resulting
`PredictionContext` makes that target observable in the selected regime only
when the description is valid, the calibration is complete, the target was
excluded from it, and no additional calibration is required. Its prediction
relation separately requires the actual target calculation. Consequently,
`DirectActivePostCalibrationPredictionAt` is an inhabited active prediction
sector, not merely a universal or implication-valued law.

All three paper adapters realize this active sector through their established
post-calibration routes. Two finite countermodels enforce the boundary: a
calculated target reused in the calibration is not an active post-calibration
prediction, while a parameter-free but uncalculated target can be observable
in the selected sector without being predicted. This projection does not
assert empirical adequacy, agreement with data, novelty, truth, observed
frequency, or objective chance.

KSW maps the calibration to the fitted coupled-channel S-wave phase and the
target to the leading-order mixing angle. The adapter separately uses the
paper's claims that the mixing angle is distinct from the fitted S-wave
observable, requires no additional fit parameter, and is actually calculated
through the declared order. The D-wave result and the deferred subleading
coupled-channel formulas remain paper-local.

Bedaque-Hammer-van Kolck map the calibration to the one three-body datum that
fixes the running parameter and the target to the low-energy energy
dependence. Their paper-local calculation explicitly states that this target
lies outside the calibration, requires no second three-body datum, and is
calculated with cutoff-insensitive phase shifts. The effective-range output,
numerical running check, and running-force construction remain paper-local.

Epelbaum-Gloeckle-Meissner map the calibration to their selected low-partial-
wave contact fit and the target to the excluded three-D-one phase shift. The
finite-order potential, regulator choices, Lippmann-Schwinger iteration,
deuteron observables, and Delta extension remain paper-local.

The direct-source anchors are KSW v2 pp. 8-9, where the fitted coupled
S-wave phase is separated from parameter-free epsilon-one and delta-two;
Bedaque-Hammer-van Kolck v2 pp. 3-4, where one fitted Lambda-star datum leaves
energy dependence and effective range predicted; and Epelbaum-Gloeckle-
Meissner v1 pp. 14-19, where fitted low waves are separated from the
parameter-free three-D-one calculation. The shared projection does not replace
any of those paper-local calculations.

The framework does not define a fit, datum, likelihood, amplitude, phase
shift, effective range, counterterm, or empirical agreement. Its
theory/model/world layer requires the exact context-selected model, validity
of its paper-local description in the selected regime, and separate
proposition-valued interpretation bridges. It assumes no completed
calibration, target exclusion, no-additional-input claim, target calculation,
route, or prediction output.

All three adapters now expose named exhaustive certificates transferring every
retained setup, exclusion, no-additional-calibration, target-calculation, and
established-result claim through those explicit bridges.

Countermodels show that:

- completing a calibration does not show that a selected target was excluded;
- requiring no additional parameter does not perform the target calculation;
- an implication-valued calculation without its setup is not an applicable
  route;
- an established model prediction does not imply empirical agreement;
- a complete technical route does not supply theory/model/world grounding;
- an invalid selected description cannot be grounded even when every
  interpretation predicate is permissive;
- an exact valid description can be grounded while the target calculation
  and route remain false.

The paper-local qualifications remain outside the shared inference: KSW's
coupled observables are not uniformly calculated to the same order, while
Epelbaum-Gloeckle-Meissner's unfitted higher-partial-wave predictions retain
their finite-order and cutoff sensitivity qualifications.

KSW's paper-local countermodel now represents that qualification with
observable-indexed selected multiplicities, additional-fit counts, and
calculated orders. The selected mixing and D-wave observables require no new
fit parameter but remain below the declared subleading order. The result is
therefore a genuine parameter-free prediction without uniform subleading
completion, not a proposition-valued truth table.
