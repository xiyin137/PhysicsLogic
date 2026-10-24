# Garwin-Lederman-Weinrich 1957 Formalization Target

## Primary Source

R. L. Garwin, L. M. Lederman, and M. Weinrich, *Observations of the Failure
of Conservation of Parity and Charge Conjugation in Meson Decays: the
Magnetic Moment of the Free Muon*, *Physical Review* **105** (1957),
1415-1417. DOI: 10.1103/PhysRev.105.1415.

The original American Physical Society journal PDF is archived as:

`references/paradigm/nuclear-particle-physics/garwin-lederman-weinrich-1957/garwin-lederman-weinrich-1957-original.pdf`.

No author TeX exists. `SOURCE.md` records the APS archival endpoint and
checksums. The adjacent extracted text is search-only; the PDF is
authoritative for equations, signs, figures, and pagination. The letter starts
below the preceding paper's continued footnote on p. 1415 and ends before the
next letter on p. 1417.

## Required Formal Content

`PhysicsLogic/Papers/GarwinLedermanWeinrich1957.lean` must distinguish and
connect:

1. the Lee-Yang proposal that weak interactions may violate charge
   conjugation, time reversal, and parity, without treating the proposal as
   an experimental result;
2. the successive positive-pion and positive-muon decays selected as the
   test, together with the conditional predictions of longitudinal muon
   polarization and an analyzing positron angular distribution;
3. production of the positive-muon beam by forward pion decay in flight,
   stopping in carbon, stop-coincidence tagging, a delayed gate from 0.75 to
   2.0 microseconds, and the selected electron-energy threshold;
4. the assumptions that a `g` value near two preserves longitudinal
   polarization through beam transport and that slowing, stopping, and
   waiting in carbon do not erase it;
5. the `1 + a cos(theta)` angular form, the zero-field viewing angle, vertical
   precession field, and current scan that carries the angular distribution
   past a fixed detector;
6. the observed current-dependent count asymmetry and its interpretation as
   strong positive-muon polarization only through the preparation,
   preservation, precession, and detector-response calculations;
7. the stopped-pion control obtained by reducing the telescope absorber, its
   tenfold rate increase, its isotropic-muon interpretation, and its null
   current dependence `0.989 +/- 0.028`;
8. the explicit bridge that the magnetizing current's only relevant selected
   effect is spin precession, so the control excludes the selected
   field-induced rate alternative rather than every conceivable artifact;
9. the physical parity comparison for the successive decays, the
   parity-conserving angular prediction, and the controlled asymmetry used to
   conclude parity failure in reactions (1) and (2);
10. charge-conjugation violation as a separate conclusion requiring the
    imported Lee-Oehme-Yang theorem; parity failure alone must not supply it;
11. the theoretical curve using `1 - (1/3) cos(theta)`, `g = +2`, detector
    breadth, gate-width smearing, first-order decay during the gate, and the
    residual cyclotron field;
12. the distinction between the fitted asymmetry, the lower bound on
    `|a|` caused by unknown decay-time polarization, and the conditional
    estimate `a = -0.33 +/- 0.03` under complete polarization;
13. extraction of `g = +2.00 +/- 0.10` from the peak-to-valley field interval,
    including the finite-gate correction and the approximately five-percent
    uncertainty dominated by the magnetic field in carbon;
14. the independent roughly ten-percent `g = 2` evidence from equality of
    spin-precession and cyclotron frequencies during the beam's net magnetic
    deflection, without promoting either estimate to exact equality;
15. the shifted-counter run, its `37` degree precession shift matching the
    spatial detector rotation, and its use to establish the distribution's
    `2 pi` symmetry and the sign of the moment;
16. spin one-half as a very strong probability based on the measured moment
    and angular distribution, not as a deductively established particle-spin
    theorem;
17. the two-component-neutrino model's approximate high-energy ratio near
    `2.5`, the observed `1.92 +/- 0.19`, and the proof-note's rough qualitative
    energy-dependence agreement;
18. negative-muon asymmetry, its much smaller size, backward peak, and the
    negative bound-muon moment agreeing only within limited accuracy with the
    positive-muon magnitude;
19. the target-material comparison: large asymmetries in polyethylene and
    calcium and a roughly half-sized asymmetry in nuclear emulsion, without
    inferring target independence; and
20. the proposed higher-precision magnetic-resonance experiment and possible
    use of polarized muons as future probes, retained as prospective rather
    than completed results.

## Logical Routes

The source map and coverage module must realize thirteen routes:

1. Lee-Yang proposal, selected decay chain, and conditional polarization and
   analyzer predictions;
2. stopped-muon beam, coincidence, delayed-gate, and detector setup;
3. polarization-preservation assumptions, precession scan, and observed
   directional asymmetry;
4. stopped-pion isotropic control and exclusion of the selected
   field-induced counting alternative;
5. performed magnetizing-current intervention, observed counting-pattern
   change, and scoped controlled causal influence;
6. physical parity prediction, controlled contradiction, and parity-failure
   conclusion;
7. imported Lee-Oehme-Yang theorem and conditional charge-conjugation
   conclusion;
8. angular-distribution fit, smearing corrections, lower-bound scope, and
   complete-polarization estimate;
9. two independent finite-accuracy magnetic-moment determinations and the
   retained field uncertainty;
10. rotated-counter `2 pi` and moment-sign check plus qualified spin
   assessment;
11. high-energy two-component-neutrino comparison and proof-note update;
12. negative-muon and target-material extension results; and
13. a complete assessment retaining established, approximate, conditional,
    prospective, and unresolved claims.

Every dependent route must reconstruct predecessor results from the exact
checked `ClaimsHold` map named by its source-map step. Route certificates
certify dependency closure; they may not be mined for output propositions,
and a predecessor conclusion may not be accepted again as an unrelated
theorem parameter.

The precession, stopped-pion control, parity, angular-fit, magnetic-moment,
rotation, model-comparison, and extension setup propositions are local to
their own stages. Their implication-valued calculations, interpretations, and
scope assessments are premise-free source contracts; only result steps apply
them to checked apparatus, precession, control, fit, or moment outputs.

The stopped-muon apparatus route is independent of the Lee-Yang proposal
route. The proposal motivates the experiment and supplies conditional physics
predictions, but it is not a prerequisite for the beam, carbon target,
coincidence tag, delayed gate, or electron record. The two lanes rejoin only
in the complete paper assessment.

## Epistemic Boundaries

- A proposed weak-symmetry failure is not an observed violation.
- The Lee-Yang proposal does not become a hidden premise of the apparatus or
  measured asymmetry routes.
- A current-dependent count rate is not yet muon polarization without the
  precession and detector interpretation.
- A physically available field scan is not a performed scan, and a performed
  scan without a changed counting pattern does not establish causal influence.
- The stopped-pion control excludes one selected alternative; it is not an
  exhaustive artifact theorem.
- Parity failure and charge-conjugation failure have different dependency
  routes. Neither decides time reversal in this paper.
- The fitted angular form does not determine the intrinsic coefficient when
  the decay-time polarization fraction is unknown.
- A finite-accuracy `g` estimate is not exact `g = 2`.
- Detector rotation checks periodicity and sign; it does not by itself prove
  the spin assignment.
- Strong probability for spin one-half is weaker than establishment.
- Rough agreement with the two-component-neutrino model is neither exact
  agreement nor unique model confirmation.
- The negative-muon and material comparisons do not establish universal
  target-independent polarization preservation.
- A proposed precision experiment or future probe is not a performed
  experiment.

## Shared-Layer Decision

The complete selected parity route now starts from
`BoundedPrecessionScanCalculation`.
`bounded_scan_reconstructs_the_precession_calculation` derives both the
physical count-rate inequality and the corresponding angular inequality.
`countRatesDistinctAt` is now defined as actual inequality, not an arbitrary
predicate supplied by the framework.
`bounded_scan_and_stopped_pion_control_establish_decay_parity_violation`
passes that reconstructed calculation through the existing polarization,
stopped-pion-control and parity routes. Apparatus and scan setup, polarization
interpretation, control calculation/interpretation/scope, physical parity
prediction and decay-specific interpretation all remain required. No
pre-established scan or control result is supplied to the new endpoint.
These bounded-record conditions are an explicit sufficient refinement, not
a historical reconstruction of the reported error bars.


The finite-record refinement rereads the original p. 1416, Fig. 2 and
stopped-pion control. `bounded_precession_records_refute_angular_invariance`
connects calibrated recorded rates to numerical encodings of the selected
physical angular means. The shared measurement API requires a compatible
configuration and actual error bounds; a gap exceeding the two budgets
then rejects equality under the selected reflection. No pre-established
angular-rate inequality or `PrecessionScanResult` is assumed by this bridge.
The precession interpretation, angular acceptance and gate corrections, and
the law-to-distribution symmetry prediction remain separate physical inputs.

The reported control ratio 0.989 with error 0.028 admits normalized mean
pairs (1, 1) and (1, 1.01), with different nonzero errors, within the stated
band. The measurement record therefore does not determine an exact mean
contrast or prove exact symmetry. This compatibility statement does not
assign probability coverage to the band or contradict the source's qualified
null-control interpretation. The new deductions do not reconstruct raw
Poisson counts, a historical significance test, or every detector correction.

This paper is the independent experimental weak-symmetry benchmark required
by the Wu et al. 1957 audit. The comparison first earned the neutral
controlled-symmetry-falsification inference in
`Paradigm/ExperimentalSymmetryInference.lean` and now earns the technical
owner `Framework/ControlledSymmetryFalsification.lean`. The framework imports
that mature paradigm and adds exact selected-model semantics,
setup-bounded theory/model/world grounding, an output-led established result,
and checked countermodels. Both paper-local adapters retain their exact
preparation, calibration, controls, physical transformation, conditional
invariant prediction, observed distinction, interpretation, and scope.

It must not create a generic beta-decay, pion-decay, muon-polarization,
neutrino, magnetic-moment, or discrete-symmetry framework. Wu's cobalt-60
orientation and gamma calibration and Garwin-Lederman-Weinrich's pion-muon
chain and precession scan remain distinct.

The raw apparatus, delayed detection, precession, stopped-pion control, and
parity-inference inputs now first yield the ordinary
`glw_source_inputs_realize_structural_controlled_symmetry_falsification`
without provenance. The separate
`glw_source_inputs_realize_source_structural_controlled_symmetry_falsification`
retains the typed stopped-muon-precession derivation and yields
`DirectSourceStructuralControlledSymmetryFalsificationExplanationAt`. Neither
theorem consumes the paper-level parity result or a shared established
endpoint.

The angular routes now own
`AngularDistributionFormulaReadout.SourceFormulaAt`. The observed readout
uses `coefficientValueAt selectedCoefficient` in the literal
`1 + a cos(theta)` equation, and
`SelectedObservedAngularFormulaAt` binds that coefficient and distribution
to the precession route before the current scan is interpreted. Separately,
`OneMinusThirdCosThetaAt` retains the raw
`1 - (1/3) cos(theta)` curve before detector breadth, gate smearing, decay,
and residual field are folded into the fit;
`SelectedTheoreticalFitFormulaAt` binds it to the fitted distribution and
complete-polarization coefficient.
The checked zero-angle theorem reduces the raw curve to `2/3`, while a
countermodel rejects a merely named angular distribution with no printed
cosine formula.

The reduced countermodels retain the paper's experimental quantities. A
proposal has no performed exposure or events; a current-dependent witness
keeps two magnetizing currents, positive unequal gated rates, the `79`
gauss/ampere field scale, and positive gate times while the
precession/polarization bridge fails. The stopped-pion witness keeps the
printed `0.989 +/- 0.028` null ratio but leaves detector drift. Two intrinsic
coefficients reproduce one observed magnitude through different polarization
fractions, a positive angular measurement fails `1 + a cos(theta)`, and a
finite `g` interval does not imply equality. Rotation agreement and moment
sign do not fix spin; two predictions can fit a rough peak-to-valley ratio;
selected material agreement coexists with weaker emulsion response; a
precision plan has no performed run; and model asymmetry does not transfer
with a nonzero representation residual. No enum or `Unit` truth table
replaces these value-level non-implications.

## Acceptance Criteria

- The original APS primary paper is archived, visually inspected page by
  page, and checksum-audited.
- Every substantive claim and inference step has a primary-source anchor.
- Every route terminates in a checked substantive Lean theorem.
- The thirteen-route source map fixes its direct predecessor graph,
  transitive dependency closure, and terminal exported conclusions.
- Source-local setups and implication-valued calculation, interpretation, and
  scope contracts remain premise-free hypotheses; result steps alone consume
  selected predecessor results.
- Every premise-aware coverage step reconstructs its conclusion from its exact
  checked `ClaimsHold` map, with no route-output certificate mining.
- `all_routes_are_semantically_realizable` constructs the complete route
  family from raw experimental inputs, while
  `route_semantic_realization_is_exhaustive` remains its compatibility alias.
- Calculations, preservation assumptions, physical interpretations, and the
  imported charge-conjugation theorem remain explicit theorem parameters.
- The parity and charge-conjugation conclusions retain different dependency
  sets.
- The apparatus route carries its own experimental-regime validity premise
  rather than inheriting validity through the proposal result.
- The precession and fit routes retain the two printed angular formulas as
  proposition-valued Lean equations, bind them to the selected distributions
  and coefficient, and reject a name-only angular-distribution substitute.
- No dependent local setup hides a predecessor result inside a conjunction;
  predecessor physics is explicit in calculation and interpretation
  hypotheses and consumed through checked premise maps.
- `g`, `a`, model-ratio, negative-muon, and material results retain their
  stated accuracy and scope.
- The proof-note update does not overwrite the main-text assessment.
- Countermodels enforce every epistemic boundary above.
- Any shared inference is exact, context-owned, used by both independent
  papers, and protected by mutation tests.
- Every source-map atom has semantics and every route has a semantic
  realization theorem.
- Source, policy, build, formal-logic, and axiom audits pass.
