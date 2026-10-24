# Wu et al. 1957 Formalization Target

## Primary Source

C. S. Wu, E. Ambler, R. W. Hayward, D. D. Hoppes, and R. P. Hudson,
*Experimental Test of Parity Conservation in Beta Decay*, *Physical Review*
**105** (1957), 1413-1415. DOI: 10.1103/PhysRev.105.1413.

The original American Physical Society journal PDF is archived as:

`references/paradigm/nuclear-particle-physics/wu-et-al-1957/wu-et-al-1957-original.pdf`.

No author TeX exists. `SOURCE.md` records the APS archival endpoint and
checksums. The adjacent extracted text is search-only; the PDF is
authoritative for the equations, figure, symbols, and pagination. Wu et al.'s
letter occupies pp. 1413-1414, with footnote 4 continuing at the top of
p. 1415 before the next letter begins.

## Required Formal Content

`PhysicsLogic/Papers/WuEtAl1957.lean` must distinguish and connect:

1. Lee and Yang's reported assessment that the existing evidence neither
   supported nor refuted parity conservation in weak interactions;
2. the proposed directional test using the angular distribution of electrons
   from beta decay of polarized nuclei;
3. the criterion that an asymmetry between angles `theta` and
   `180 degrees - theta` supplies evidence against parity conservation in
   beta decay;
4. the selected allowed cobalt-60 beta decay, whose nuclear transition
   changes spin by one unit without changing the nuclear-state parity, and
   its Gamow-Teller classification;
5. the Rose-Gorter polarization preparation, thin radioactive surface layer,
   cryogenic placement, and beta and gamma detector arrangement;
6. gamma-ray anisotropy as the reliable operational measure of nuclear
   polarization, while bulk susceptibility is secondary because of surface
   heating, with Fig. 2's printed real-valued quotient
   `[W(pi/2) - W(0)] / W(pi/2)` retained at selected cold and warm points,
   positive cold anisotropy, and zero warm anisotropy;
7. the checks that the beta counter has no detected magnetic- or
   temperature-dependent instability and that gamma photopeak selection
   rejects Compton-scattered pulses;
8. the recorded large beta asymmetry, its disappearance together with the
   gamma anisotropy during warm-up, the upward-field cold beta rate below and
   downward-field cold beta rate above the common warm-normalized baseline,
   and equality of the two warm field-direction counting rates;
9. the actual real inequality `alpha < 0`, not an opaque sign label, and the
   resulting preference for beta emission opposite to the nuclear-spin
   direction;
10. the unchanged asymmetry sign under reversal of the demagnetization field
    and the resulting exclusion of remanent sample magnetization as the
    selected explanation;
11. the two deliberately unpolarized control specimens, their absent large
    beta asymmetry represented by separate zero-valued plastic-disk and
    rubbed-salt readouts, and the separate checks against transverse field
    distortion and internal magnetic deflection of escaping electrons;
12. the physical parity transformation: nuclear spin is axial while electron
    momentum is polar, so the selected parallel and antiparallel angular
    configurations are exchanged;
13. the conditional parity-conserving prediction of angular-distribution
    symmetry and its contradiction by the controlled observed asymmetry;
14. the conclusion that parity is violated in the selected cobalt-60 beta
    decay, represented both paper-locally and through the neutral physical
    symmetry semantics;
15. the positive rough magnitude estimate `|alpha| approximately 0.4` at
    `v/c approximately 0.6`, the polarization ratio
    `<I_z>/I approximately 0.6`, the relation
    `alpha = beta <I_z>/I`, the derived signed inequality `beta < 0`, and the
    positive rough magnitude estimate `|beta| approximately 0.7`; explicit
    positive nonzero tolerances preserve roughness, the printed relation is
    real-valued, and neither positive magnitude is identified with its signed
    negative coefficient;
16. the explicit statement that an accurate value of `alpha` requires
    supplementary correction experiments and is not established by this
    letter;
17. the paper's separate inference that the actual parity-conserving and
    parity-violating tensor-coupling values have a negative product and
    therefore opposite real signs;
18. the separate, imported Lee-Oehme-Yang/helium-6 comparison used to infer
    charge-conjugation violation, rather than deriving that result from the
    beta asymmetry alone;
19. the proposal that momentum dependence of `beta` could decide
    time-reversal invariance, together with the explicit deferral of that
    study; and
20. the authors' statement that more rigorous experimental checks were being
    initiated and that the present observations were reported before those
    checks were complete.

## Logical Routes

The source map and coverage module must realize eight routes:

1. selection of the cobalt-60 decay and the polarized-nucleus parity test;
2. preparation and gamma-anisotropy calibration of nuclear polarization;
3. beta counting, the time-correlated large asymmetry, and its directional
   sign;
4. field reversal and unpolarized-specimen controls excluding the selected
   magnetic-artifact explanations;
5. the parity-conserving angular-symmetry prediction, its contradiction, and
   the parity-violation conclusion;
6. the explicitly rough `alpha`, polarization, and `beta` estimates while
   retaining the missing exact correction analysis;
7. the coupling-sign inference, conditional charge-conjugation conclusion,
   deferred time-reversal test, and incomplete follow-up checks; and
8. a complete assessment retaining every preceding route and its epistemic
   status.

Every dependent result step must recover predecessor semantics from its exact
checked `ClaimsHold` premise map. Route certificates establish that those
claims are available; they are not replayed as hidden output witnesses, and a
route may not accept a predecessor conclusion again as an independent theorem
parameter.
Function-shaped decay-classification, calibration, beta-observation, control,
artifact-exclusion, parity-prediction, parity-interpretation, parameter,
precision, coupling, charge, and open-scope propositions remain independent
source-map hypotheses. The corresponding established-result steps apply them
to the selected setup and certified predecessor outputs; those outputs do not
manufacture the contracts themselves.
The parity result consumes the established artifact controls plus the
parity-conserving prediction and interpretation bridge. It does not redundantly
restate the selected test or beta asymmetry, because the control result already
retains the asymmetry and the asymmetry already retains the calibrated selected
test. The checked `all_routes_are_semantically_realizable` theorem constructs
the route list from raw experimental inputs before the route-id exhaustive
corollary is used.

The calibrated gamma quotient, field-resolved beta readout, and two null
controls are independently extracted source-map claims. The beta result
depends explicitly on the gamma formula, the artifact-control result depends
explicitly on both the beta formula and null-control readout, and the parity
claim transitively depends on all three. Their distinct route stages prevent
gamma calibration, beta observation, or an unpolarized control from
silently manufacturing another measurement.

## Shared-Layer Decision

The complete selected parity route now accepts
`BoundedBetaObservationCalculation`. Its producer
`bounded_observation_reconstructs_the_beta_calculation` derives the physical
rate inequality from compatible Figure 2 records and calibrated mean bindings.
`bounded_records_and_selected_controls_establish_beta_decay_parity_violation`
then uses the existing beta, artifact-exclusion and parity routes in sequence.
Gamma polarization calibration, temporal/directional reports, all three
selected artifact controls, the symmetry prediction, and the decay
interpretation remain prerequisites. It does not assume established beta
asymmetry or established artifact controls. The extra fidelity boundary keeps
a separated count record together with a symmetric angular law whose rates
are not calibrated to that record: separation alone is not the missing
physical identification. This refines a sufficient inference contract, not
the original experiment's statistical analysis.


The finite-record refinement rereads the original p. 1414, including Fig. 2
and the separate control observations. The shared `RateRecordInference`
API represents each calibrated branch as a physical mean plus an actual
error. Bounds on both errors constrain the mean contrast; the record must
have a compatible physical realization. A strict gap larger than the sum
of budgets excludes equal means. `bounded_figure_two_records_refute_angular_invariance`
ties these means to numerical encodings of the actual selected angular
observable, then uses the physical reflection from the experiment setup.
It does not assume `SelectedAngularAsymmetry` or an unequal-mean conclusion.

This is an explicit sufficient condition, not a reconstruction of the
historical counting statistics, corrections or confidence level. The error
bounds must cover the actual errors, including any unremoved detector effect.
A normalized reflection-symmetric two-event law has zero expected contrast
but gives a nonzero empirical contrast positive probability. A separately
realized count record is unequal although its physical mean rates are equal;
another separated record excludes zero contrast without determining its
exact value. The existing graph's observational summary readouts are not
promoted to probability-one statements about the underlying mean rates.

Wu et al. 1957 is the first active experimental weak-interaction
symmetry-violation benchmark. By itself it did not earn a generic technical
framework. Garwin-Lederman-Weinrich 1957 later supplied the independent use
needed to extract
`Framework/ControlledSymmetryFalsification.lean`. The shared component owns
only the exact selected experiment, controlled detection, physical
transformation pair, invariant-law equality prediction, measured distinction,
and explicit-breaking conclusion. Its cobalt isotope, low-temperature
preparation, detectors, decay classification, artifact-control mechanisms,
coupling coefficients, and later discrete-symmetry conclusions remain
paper-local.

The paper must exercise, without broadening, the existing neutral layers for:

- preparation, calibration, performed measurement, and records;
- physical rather than merely descriptive symmetry;
- evidence discriminating two model claims;
- establishment versus an explicitly open quantitative or experimental
  obligation; and
- model conclusions transferred to theory and world only through explicit
  grounding bridges.

The paper adapter also constructs the framework's context-owned model,
establishes its inhabited physical test before using the asymmetry output,
and transfers every shared claim through an explicit cobalt-beta-decay theory
and represented-world interpretation.

The raw setup, classification, gamma calibration, beta observation, controls,
parity prediction, and interpretation now first yield the ordinary
`wu_source_inputs_realize_structural_controlled_symmetry_falsification`
without provenance. The separate
`wu_source_inputs_realize_source_structural_controlled_symmetry_falsification`
retains the typed oriented-cobalt derivation and yields
`DirectSourceStructuralControlledSymmetryFalsificationExplanationAt`. Neither
theorem consumes the paper-level parity conclusion or a shared established
endpoint.

The reduced countermodels retain the physical data needed for their
non-implications. One keeps spin change one, equal intrinsic nuclear parity,
allowedness, and unequal reflected beta rates; a second keeps the spin and
parity data while assigning nonzero lepton orbital momentum. Gamma
calibration has positive unequal counter values and positive inferred
polarization but zero beta exposure. Field reversal has a consistent,
nonzero asymmetry and zero remanence while transverse-field and internal-path
contributions remain nonzero. Corrected positive inputs can fail the printed
`alpha = beta <I_z>/I` equality. Positive rough magnitudes together with the
correct printed equality still permit incorrectly positive signed
coefficients, so the observed directional sign is indispensable; genuinely
negative alpha and beta still do not imply opposite tensor-coupling signs
without the separate physical inference. An open interval around the
positive magnitude `2/5` does not determine alpha exactly. Separate P/C/T
rate pairs, a nonzero but incomplete
follow-up count, and a nonzero representation residual retain the final scope
distinctions. No enum or `Unit` truth table replaces these value-level
non-implications.

Three Fig. 2 countermodels retain their actual real-valued physical inputs.
A positive cold gamma signal with the wrong count quotient does not supply the
printed anisotropy equation; opposed cold beta branches with unequal warm
rates do not supply field-independent convergence; and complete polarized
gamma/beta figures with nonzero plastic-disk and rubbed-salt asymmetries do
not supply the independently observed null specimens. The witness numbers
are logical counterexamples, not historical fitted readings from the graph.

## Acceptance Criteria

- The original APS primary paper is archived and checksum-audited.
- Every substantive claim and inference step has a primary-source anchor.
- Experimental calculation, observation, interpretation, imported-comparison,
  precision, and open-scope contracts remain independent source-map
  hypotheses; established results consume the exact selected inputs and
  contracts only at their result steps.
- Every nonempty result step reconstructs its conclusion from the exact
  `ClaimsHold` map, and raw paper-local inputs construct every declared route
  before route-id exhaustiveness is invoked.
- The unchanged parity of the initial and final nuclear states is not
  identified with parity conservation of the weak interaction.
- Gamma anisotropy becomes a polarization measurement only through the
  stated calibration relation, which contains a prepared performed run
  indicating the reference value as well as the exact reference-response law;
  an empty run cannot satisfy calibration. The `ReferenceCalibrationContext`
  adapter contains only the preparation, performance, and indication
  relations used by this route.
- A beta-counter stability check is not treated as an observed beta
  asymmetry.
- The warm baseline, field reversal, and two unpolarized specimens remain
  distinct controls.
- The original Fig. 2 gamma quotient, positive cold anisotropy, and zero warm
  anisotropy are explicit real-valued propositions, not named signals.
- Opposed cold beta-count branches and their common warm-rate convergence are
  explicit inequalities and equalities, without invented exact graph values.
- Plastic-disk and rubbed-salt controls have independent zero-valued readouts,
  and the parity route transitively requires both together with the two
  figure formulas.
- Field reversal alone does not exclude all magnetic-artifact explanations.
- The observed asymmetry cannot yield parity violation without the physical
  parity classification and the parity-conserving angular-symmetry
  prediction.
- The parity route consumes the established artifact-control result without
  duplicating the selected-test and beta-asymmetry witnesses already nested in
  that result.
- Spin change and unchanged nuclear-state parity do not silently supply the
  allowed-beta premise needed for the Gamow-Teller classification.
- The paper-local parity conclusion realizes the neutral explicit-breaking
  proposition for the selected weak-decay law; it is not modeled as
  spontaneous breaking.
- Evidence support and exclusion are separate from theory/world grounding.
- `alpha < 0` and `beta < 0` are actual signed real inequalities; the
  positive `0.4` and `0.7` are rough absolute-magnitude estimates with
  positive nonzero tolerances, while `<I_z>/I approximately 0.6` remains a
  separately bounded positive physical ratio. No rough number is an exact
  coefficient measurement.
- The p. 1414 relation `alpha = beta <I_z>/I` is represented by an
  explicit paper-local real-valued formula and extracted through its own
  source-map step; a separate derived source step proves the negative beta
  sign and positive absolute-magnitude relation from the observed negative
  alpha and positive polarization. A relation-shaped name alone cannot
  supply the printed equation, and magnitudes alone cannot select a sign.
- Opposite tensor-coupling signs mean an actual negative product of two
  real coupling values and still require the paper's separately supplied
  coupling calculation.
- The charge-conjugation conclusion requires the separately named imported
  recoil-and-coupling comparison.
- Parity violation alone does not decide charge conjugation or time reversal.
- Open precision and follow-up-control obligations coexist with, rather than
  erase, the paper's reported parity conclusion.
- Countermodels enforce each of the preceding separations.
- Every route has a substantive semantic realization theorem and exhaustive
  route coverage.
- Source, policy, build, formal-logic, and axiom audits pass.
