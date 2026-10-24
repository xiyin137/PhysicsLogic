# Bedaque-Hammer-van Kolck 1998 Formalization Target

## Conditional two-body accuracy

Recovered leading scattering plus a separately supplied phase remainder
gives a conditioned amplitude-error bound on a positive-momentum band.
The new theorem uses the externally attached physical amplitude, not the
dibaryon propagator alone. It does not estimate three-body errors or infer
cutoff independence from a two-body accuracy estimate.

## Primary Source

P. F. Bedaque, H.-W. Hammer, and U. van Kolck, *Renormalization of the
Three-Body System with Short-Range Interactions*,
arXiv:nucl-th/9809025v2, December 12, 1998.

Archived originals:

- `references/paradigm/nuclear/bedaque-hammer-van-kolck-1998/bedaque-hammer-van-kolck-1998-v2.pdf`
- `references/paradigm/nuclear/bedaque-hammer-van-kolck-1998/bedaque-hammer-van-kolck-1998-v2-source.tar.gz`
- `nd0pub.tex` inside the archived original author-source tarball

Version 2 identifies its TeX as the version published in *Physical Review
Letters*. Source anchors use the original five-page arXiv pagination.

## Required Formal Content

`PhysicsLogic/Papers/BedaqueHammerVanKolck1998.lean` must distinguish:

1. the short-range and low-momentum EFT regime;
2. an anomalously large two-body scattering length;
3. failure of a finite graph expansion at inverse-scattering-length momentum;
4. all-order two-body resummation and the dressed propagator;
5. recovery of the leading effective-range amplitude;
6. the summed three-body integral equation;
7. UV finiteness of each diagram from cutoff sensitivity of their sum;
8. the intermediate asymptotic momentum window
   1 / a_2 << p << Lambda, kept distinct from the on-shell momentum
   k ~ 1 / a_2, together with the imaginary asymptotic scaling pair and
   underdetermined phase; the exact threshold
   lambda_c = 3 sqrt(3)/(4 pi), its reported approximation 0.4135, the
   lambda = 1 bosonic channel, and the protected lambda = -1/2 quartet;
   the exact hyperbolic characteristic root remains distinct from the
   independently reported s_0 ~= 1.0064;
9. nonuniqueness of the infinite-cutoff solution;
10. failure of finite-loop perturbation theory to expose the obstruction;
11. promotion of one three-body force to leading order;
12. the Lambda-star phase-locking condition and two-cutoff low-momentum
    solution comparison that precede the cutoff-running formula, followed by
    the formula as an equality of parameter values at each cutoff and
    nontrivial parameter flow; equation (12) implies discrete repetition
    under Lambda -> Lambda exp(pi/s_0), but the force varies between
    repetitions and its sine-denominator poles remain excluded;
13. restoration of low-momentum prediction invariance, including the
    designated on-shell amplitude, only after the phase-locked two-cutoff
    agreement and up to suppressed cutoff corrections;
14. fitting one three-body datum to both the running parameter and the
    selected Lambda-star scale before predicting energy dependence; the
    displayed fit a_3 = 1.56 a_2 is independent of the predicted
    effective range r_3 = 0.57 a_2;
15. the analytic and numerical running checks;
16. use of the same running interaction in the bound-state equation;
17. the statement that only the shallow state is unequivocally inside EFT
    scope, with its separately predicted B_3 = 1.5/(M a_2^2);
18. the helium application and the separately qualified triton extension from
    the shallow bound-state result plus an explicit analogous
    three-fermion-integral-equation premise; the helium data retain
    a_2 = 124.7 A, a_3 = 195 A, r_3 = 71 A, B_3 = 1.2 mK, and the
    nonzero 0.468 A and 0.079 A residuals created by independent rounding.

## Shared Framework Extraction

The opening two-body result now retains actual complex data. The
`DressedTwoBodyFormulaReadout` records the source's regulated denominator
`-Delta + (M g^2/(4 pi)) sqrt(-M E + P^2/4 - i epsilon) + i epsilon`,
with `P^2` computed from three real spatial-momentum components, its nonpole
domain, and the actual positive-regulator on-shell limit. Lean
proves that the square root approaches `-i k` for `k > 0`; substituting the
principal square root directly on the cut would give the opposite sign.
The source calibration `g^2/Delta = 4 pi a_2/M` and the separately supplied
external-line normalization then give the reduced amplitude
`1/(-1/a_2 - i k)` and actual elastic unitarity.

The selected mass, scattering length, momentum family, dressed description,
and physical-amplitude family are explicitly tied to the main three-body
framework. Its two formerly assignable propagator/recovery predicates now
mean these actual formulas. The external-line calculation supplies only the
attachment equation; Lean derives the effective-range endpoint. Concrete
controls retain the full regulated limit, distinguish two auxiliary-field
normalizations with equal physical amplitudes, and reject use of an
unnormalized propagator. These are leading-order two-body results, not a
proof of the later three-body equation or its counterterm.

KSW 1998 and Bedaque-Hammer-van Kolck 1998 independently realize
`Framework/RenormalizedPrediction.lean`.

The theory/model/world grounding adapter uses only the exact selected
system/target/regime/sector setup and the paper's explicit scale-by-scale
`p / Lambda` representation predicate. It does not assume the running
counterterm, cutoff cancellation, all-scale target matching, or either
established shared route. Those inputs enter only when the independently
grounded model is combined with the technical and empirical results.

They also independently realize
`Framework/PostCalibrationPrediction.lean`. In this paper the calibration is
the one three-body datum that fixes the running parameter, and the target is
the low-energy energy dependence. The paper-local
`OneDatumPredictionCalculation` must explicitly return that the target lies
outside the calibration, requires no second three-body datum, and is actually
calculated with a cutoff-insensitive phase shift. The shared theorem may not
infer these facts from one another. The adapter constructs an exact model
by binding the running force, one datum, energy-dependence target, and
low-energy regime in the context. Its unique `selectedModel` carries all five
paper-local relation families; the adapter proves its selected-semantics
certificate and uses it in applicability. Grounding requires
only the exact selected model and the short-range, leading-order,
one-counterterm validity facts; it does not assume the fitted datum or target
prediction. The established result is definitionally exact selected semantics
plus the direct `NonvacuousPostCalibrationPredictionAt` proposition and
reconstructs its calculation contract and route, anchored at v2 pp. 3-4.
The effective-range output and numerical running check remain stronger
paper-local conclusions.

The raw one-datum route also realizes
`DirectStructuralPostCalibrationPredictionExplanationAt` for the exact
running-force/datum/energy-dependence/regime phenomenon.
`BHvKPostCalibrationPredictionDerivation.oneDatumLimitCycleScaleAndCutoffInsensitiveEnergyDependence`
retains the cutoff-independent running-counterterm result, the datum fixing
the running parameter and limit-cycle scale, and the later energy-dependence
calculation. Its source theorem reconstructs the raw shared route before
producing `DirectSourceStructuralPostCalibrationPredictionExplanationAt`;
it consumes neither the established shared endpoint nor the ordinary
explanation.

They also independently realize the earlier and logically distinct
`Framework/LargeScatteringLengthResummation.lean`. The shared route contains
the controlled low-energy large-length setup, an explicit all-orders
two-body-resummation requirement, a separate resummation calculation, and a
separate low-energy-amplitude recovery calculation. In this paper the
resummed description is the dressed dibaryon propagator and the recovered
target is the scattering-length term of effective-range theory. The shared
directional countermodels now retain `Q R < 1`,
`Q |a2| = 1`, the finite graph order and unsuppressed first omitted graph,
complex bare/loop/resummed inverse values, and the two leading
scattering-length-amplitude equations. This mirrors the v2 pp. 1-2 argument:
the loop correction is of order `Q a2`, the dressed dibaryon must be resummed
when that quantity is order one, and attaching the external boson lines
recovers the leading effective-range amplitude. The reduced readout is a
checked shared countermodel, not a replacement for the paper-local dressed-
dibaryon calculation. The stronger finite-graph conclusion remains
outside the shared abstraction. Its selected `ShortRangeTwoBodySystem`
retains two bosonic constituents, and every route-used relation checks
equality to that system.

The named
`large_length_two_body_sector_exhibits_nonvacuous_shared_resummation`
theorem projects the v2 pp. 1-2 route to the shared model-native result:
the selected short-range two-boson system is actually in the large-length
setup, the selected dressed dibaryon is actually required and obtained by
all-order resummation, and it actually recovers the leading effective-range
target. The construction retains the exact selected-model certificate.

The shared established result now retains that certificate and the direct
setup, requirement, dressed-propagator, and effective-range outputs. It does
not store the implication-valued paper calculations. Generic grounding
requires the actual selected short-range large-length setup, while remaining
independent of the all-order requirement, dressed propagator, recovered
amplitude, and complete route.

The opening calculation also realizes
`LargeLengthResummationDerivationalReductionAt`. The source description is the
selected two-boson large-length sector together with the dressed-dibaryon
description; source support is its actual all-orders construction; the
reduced side exhibits the leading effective-range amplitude only after the
paper-local recovery calculation. The adapter uses the applicable route and
does not consume the established shared resummation, its direct terminal
endpoint, or the later three-body counterterm argument.

The same raw two-body route separately realizes
`DirectStructuralLargeLengthResummationExplanationAt` through
`dressed_dibaryon_inputs_realize_structural_large_length_resummation_explanation`.
Its constraint is the proof-free short-range large-length source description
and its phenomenon is the recovered resummed low-energy behavior; the theorem
executes the model-native setup, requirement, dressed-propagator, and
effective-range-recovery route rather than consuming an established endpoint
or derivational reduction.
`dressed_dibaryon_source_derivation_makes_shared_large_length_route_applicable`
reconstructs that route from the typed self-energy/dressed-dibaryon source,
and
`dressed_dibaryon_source_inputs_realize_source_structural_large_length_resummation_explanation`
retains the source-sensitive explanation. Forgetting provenance yields the
ordinary explanation, while completion of the shared behavior does not turn
it into KSW's PDS bubble-chain derivation or the later three-body argument.

The framework's separate finite audit model now establishes a nonvacuous
complete resummation route and proves direct semantic activity for all five
selected objects and all five relation families by falsifying the complete
direct proposition under each mutation. This guards the shared
interface without replacing the paper-local dressed-propagator and
effective-range calculations with Boolean data.

Together with Thomas 1935, the cutoff-obstruction route independently
realizes `Framework/ThreeBodyPairwiseInputInsufficiency.lean`. The initial
three-body integral equation now explicitly records that it uses only the
resummed two-body input. Its nonunique infinite-cutoff solution and
cutoff-sensitive amplitude establish that this calibrated pairwise input is
insufficient for a stable selected three-body prediction. Thomas reaches the
same narrow conclusion through absence of an algebraically least energy in a
singular pairwise model. The running leading three-body force is
Bedaque-Hammer-van Kolck's paper-local remedy and is not part of the shared
conclusion.

The checked shared remedy-boundary witness retains zero two-body-calibration
residual, positive short-distance scale and instability magnitude, nonzero
pairwise-prediction residual, one selected running counterterm, and ordered
cutoffs ten and twenty. The running formula matches at both cutoffs while the
low-momentum amplitudes remain zero and one and the repair residual is
nonzero. This is the source-v2 equations-(10)-(12) distinction: selecting a
running force does not restore cutoff independence without the separate
Lambda-star phase-locking and two-cutoff agreement calculation.

`pairwise_resummed_source_inputs_realize_structural_pairwise_input_insufficiency`
begins from the large-length two-body resummation, the paper's pairwise-only
three-body equation calculation, and the asymptotic cutoff calculation. It
uses those inputs to execute the ordinary shared reductio, structurally
explaining the nonunique cutoff-sensitive amplitude and the failure of stable
pairwise sufficiency without encoding provenance in the ordinary constraint.
The stronger
`pairwise_resummed_source_inputs_realize_source_structural_pairwise_input_insufficiency`
also retains the typed BHvK derivation. Neither theorem consumes the
established shared insufficiency endpoint nor the subsequent running-force
remedy.

The established shared endpoint is exact selected semantics together with a
direct nonvacuous proposition in which validity, pairwise calibration,
pairwise-only construction, cutoff instability, excluded stability, and
excluded pairwise sufficiency all hold at the selected calculation model.
The cutoff-obstruction route constructs that endpoint explicitly.
Implication-valued bridges without the direct setup and outputs are not
counted as an inhabited obstruction.

The adapter constructs a proof-free calculation model that retains the four
selected indices and all six route-used predicates. Its context owns a
`ThreeBodyPredictionSystem` identifying three bosonic constituents,
particle-bound-state scattering, and the selected on-shell momentum, together
with `dressedDibaryonDescription`, `onShellAmplitudeObservable`, and
`lowEnergyRegime`, then exposes its unique `selectedModel`. Every route-used
relation checks equality to that selected system. The adapter proves
exact equality with that context-owned model and uses the certificate as an
explicit premise of route applicability, model use, representation,
entailment, and grounding.
The paper interpretation separately retains the dressed two-body input,
on-shell amplitude, low-energy regime, and pre-calculation scale hierarchy;
it does not duplicate the six shared relation families.

Its theory/model/world interpretation is fixed at the source-native input
boundary named `SelectedPairwiseInputSetup`: the all-order two-body
resummation is established, the selected three-body integral equation is
obtained, and that equation uses pairwise input only. Grounding requires this
calibrated pairwise construction, but assumes neither nonuniqueness nor cutoff
sensitivity and therefore no obstruction, exclusion, or insufficiency
output. `shared_pairwise_setup_replays_selected_pairwise_input_setup` recovers
the same source boundary from the shared setup, and the reverse established-
endpoint adapter exposes it from any completed shared result.

The named two-body resummation model retains the selected system, momentum,
regime, dressed dibaryon description, leading effective-range target, and all
five shared relation families exactly. The all-orders requirement is indexed
by that dressed description. Those values are owned by the paper adapter's
context and determine its unique `selectedModel`, rather than being supplied
by a candidate model. A named theorem exposes the particle count, bosonic
statistics, momentum, and regime. Its grounding constructor consumes only the four
pre-calculation scale-hierarchy and large-length facts in `LargeLengthSetup`;
the dressed-propagator and effective-range recovery outputs are not grounding
premises.

The shared component contains only:

- a selected physical system, target, regime, and observable sector;
- a paper-local parameter-flow calculation;
- an explicit bridge identifying genuine parameter running;
- a separate all-scale matching calculation;
- an explicit bridge identifying matching to one target prediction;
- the checked inference first to universal cross-cutoff agreement and then,
  using nontrivial force running and the on-shell amplitude witness, to a
  nonvacuous prediction at two distinct cutoffs;
- a separate empirical interpretation of target predictions, effective
  predictions, and physical outcomes;
- target empirical adequacy and scale-by-scale representation before the
  effective predictions are called empirically adequate;
- the selected on-shell amplitude and its target value as the concrete
  prediction witness transported to every cutoff description;
- a proof-free theory/model/world interpretation separating the selected
  leading-order short-range three-body EFT from the selected low-energy
  three-body system;
- theory-use and world-representation bridges that retain the paper's
  scale-by-scale suppressed cutoff-correction predicate.

KSW realizes the route with PDS subtraction-scale running of pion-inclusive
couplings and exact full-amplitude matching. Bedaque-Hammer-van Kolck realize
it with cutoff running of a leading three-body force and low-momentum
prediction matching at the paper's declared cutoff accuracy.

For this route the selected system is the same `ThreeBodyPredictionSystem`
carrying particle count three, bosonic statistics, the
particle-bound-state process, and the paper's on-shell momentum, not `Unit`;
the shared regime type is the paper's `T.Regime` with `lowEnergyRegime`
selected explicitly. A named retention theorem exposes all five values. The
target-description, effective-description, and physical-outcome relations
inspect the stored system and selected regime before applying the
suppressed-cutoff-correction predicate. The all-scale premise continues to
range over every selected cutoff; no single-cutoff witness replaces it.

The paper adapter must separately prove the complete
`RenormalizationRouteApplicableAt` proposition before deriving the
established shared result. That output-led result directly retains exact
semantic selection, the nonvacuous running-counterterm prediction, and
cross-scale agreement. The exact running-counterterm and low-momentum
matching bridges remain derivable from those direct outputs. The stronger grounded result also
retains the paper's explicit statement that each selected cutoff prediction
represents the amplitude only up to suppressed cutoff corrections. The
theory/model-grounded result must additionally retain the distinct theory-use
and world-representation bridges. The source-route coverage now uses this
grounded result.

The raw running-counterterm route also realizes
`DirectStructuralRenormalizedPredictionExplanationAt` before the output-led
shared endpoint is used. A typed
`BHvKRenormalizedPredictionDerivation.runningCountertermOnShellSelectionAndAllScaleMatching`
token retains the paper-local running counterterm, selected on-shell target,
and all-cutoff matching relation.
`running_counterterm_source_derivation_makes_shared_renormalization_route_applicable`
reconstructs the raw route, and
`running_counterterm_on_shell_selection_and_all_scale_matching_realize_source_structural_renormalized_prediction_explanation`
adds BHvK provenance without consuming the established shared prediction or
ordinary explanation.

`dressed_two_body_cutoff_obstruction_realizes_source_sensitive_renormalized_prediction`
additionally composes the independently sourced dressed-two-body and
renormalized-three-body calculations. A third typed joining derivation
retains the large-length setup, self-energy resummation, dressed propagator,
effective-range recovery, three-body integral equation, UV-finite individual
diagrams, cutoff-sensitive resummed sum, one independent running
counterterm, matching to its running formula at every cutoff, and the
original equation-(12) limit-cycle sine ratio. The two-boson input and its
leading effective-range amplitude remain distinct from the three-boson
prediction system and target.

The asymptotic route now owns a selected intermediate momentum separately
from the selected on-shell momentum. The imaginary roots and undetermined
phase are attached to the intermediate window, while nonuniqueness and
cutoff sensitivity remain attached to the physical on-shell amplitude. The
running route separately retains a selected Lambda-star scale, phase locking
to that scale at every cutoff, and agreement of the low-momentum solutions
from two cutoff equations before the all-cutoff target-matching conclusion is
used. The fitted-datum bundle separately retains that the same datum fixes
both the running parameter and the selected Lambda-star scale. Matching the
supplied running formula alone is not allowed to stand in for any of those
logical steps.

Beta functions, integral equations, counterterm formulas, scattering
channels, amplitudes, truncation orders, and error estimates remain
paper-local.

`Coverage.lean` now uses route certificates only to witness predecessor
availability. Every nontrivial result step reopens its exact `ClaimsHold`
premise map, recovers the selected inherited and local atoms, and applies the
matching paper-local theorem. The shared-renormalization step uses the
complete cutoff-independent result directly: that proposition already retains
the running counterterm, so the source map does not add a redundant separate
running-counterterm premise.

## Logical Cautions

- UV finiteness of each diagram does not imply cutoff independence of their
  nonperturbative sum.
- Finite-order perturbation theory does not detect the asymptotic phase
  ambiguity.
- An on-shell momentum of inverse-scattering-length order is not the
  intermediate asymptotic momentum window.
- A cutoff-sensitive amplitude does not itself identify the counterterm.
- The reported approximate critical weight and imaginary scaling exponent
  do not replace their exact defining formulas.
- The protected spin-3/2 quartet does not acquire the bosonic leading
  three-body force merely because the bosonic channel requires one.
- The nuclear spin-1/2 doublet's two coupled fermionic equations are not the
  single bosonic equation actually solved in the paper.
- Equality to a running formula does not itself supply Lambda-star phase
  locking or two-cutoff solution agreement.
- Discrete periodicity does not imply that a running force is constant.
- Lean's totalized division at a sine-ratio pole is not a physically
  admissible value of the running counterterm.
- A running parameter does not imply invariant predictions.
- Invariant predictions do not imply that parameters run.
- Matching at one cutoff is not matching at every selected cutoff.
- Matching at every cutoff is still not empirical adequacy unless the target
  is physically adequate and each cutoff description represents the same
  system.
- A universally quantified matching statement over an empty selected sector
  or a singleton cutoff type is not nonvacuous scale independence; the
  on-shell amplitude and nontrivial force running supply the two witnesses.
- Cutoff independence is restricted to momenta well below the cutoff and
  retains suppressed corrections.
- One fitted three-body datum is an input, not a prediction.
- The fitted atom-dimer scattering length and predicted effective range are
  different observables with different numerical coefficients.
- Independently rounded helium scattering lengths and effective ranges must
  not be asserted to satisfy the fitted and predicted ratios exactly.
- Saying that no second datum is required does not itself calculate the
  energy dependence; both propositions must be explicit and used.
- Numerical agreement supports the running calculation but does not replace
  it.
- Implication-valued running and matching bridges without their setup and
  calculations are vacuous and do not establish the shared route.
- Deep bound states are not promoted into the controlled EFT regime.
- Helium phenomenology does not by itself justify the triton estimate; that
  author interpretation consumes the qualified shallow bound-state result and
  the explicit analogous-three-fermion-equation scope claim.

## Acceptance Criteria

- All five routes terminate in substantive checked Lean theorems.
- Every source-map atom and route has exhaustive semantic coverage.
- Coverage treats certificates as dependency-availability witnesses only;
  each substantive result reconstructs its exact selected premises from
  `ClaimsHold` before applying a named paper-local bridge.
- Implication-shaped resummation, three-body-equation, asymptotic, running,
  cancellation, prediction, numerical-check, bound-state, and scope-
  interpretation contracts are independent hypotheses. The result steps apply
  those contracts to their exact selected inputs instead of treating the
  contract declarations as conclusions of their own antecedents.
- The shared-renormalization step consumes the complete cutoff-independent
  result without redundantly naming the running counterterm already carried by
  that result.
- The fitted three-body datum and imported helium evidence remain local
  hypotheses. The qualified triton estimate consumes the checked shallow
  bound-state result and the analogous-equation interpretation contract, while
  helium evidence remains a separate atom-dimer application input.
- Twenty inhabited fidelity countermodels independently reject false
  approximations-as-equalities, channel identifications, missing three-body
  input, fitted-versus-predicted confusion, uncontrolled deep bound states,
  erased helium rounding, constant limit cycles, admissible poles, and a
  directly derived triton claim.
- The raw all-routes theorem constructs every route from paper inputs rather
  than accepting completed route certificates, and source-map audits pin the
  exact predecessor graph, transitive closure, terminal outputs, and semantic
  premise lists.
- The running-force route realizes the shared renormalized-prediction
  component and its empirically grounded strengthening, exhaustively realizes
  all eighteen shared claims, including exact semantic selection, and transfers
  them through the selected theory/model/world interpretation. Its named model
  retains every selected index, scale map, prediction relation, setup relation,
  and calculation predicate used by the shared route.
- The running-force route realizes ordinary and source-sensitive structural
  renormalized-prediction explanations; its typed running/on-shell/matching
  source reconstructs raw applicability rather than being recovered from the
  completed shared endpoint.
- The opening two-body route realizes the shared
  large-scattering-length-resummation component and its theory/model/world
  grounding before the three-body cutoff obstruction is analyzed.
- Its named system-retention theorem exposes two bosonic constituents,
  on-shell momentum, and low-energy regime.
- Its named two-body adapter exhibits the direct nonvacuous shared
  resummation result at the exact retained model; implication-valued
  calculations without the large-length setup do not count as that result.
- The dressed-dibaryon requirement, all-orders construction, and
  effective-range recovery also realize the shared derivational reduction
  before the established resummation result. This does not identify the
  dibaryon with KSW's PDS bubble-chain description.
- The same raw dressed-dibaryon route realizes ordinary structural explanation
  of the recovered resummed behavior, while the typed
  self-energy/dressed-propagator/effective-range source realizes the
  source-sensitive explanation without consuming established resummation or
  derivational reduction.
- The source-sensitive explanation exposes BHvK provenance and forgets to the
  ordinary explanation; completed recovered behavior cannot manufacture that
  provenance, identify it with KSW's PDS route, or import the later
  three-body cutoff argument.
- Its grounded resummation certificate transfers every retained shared setup,
  all-orders requirement, calculation, recovered-amplitude, and established
  result claim to the leading short-range EFT and represented two-body
  scattering sector.
- The cutoff-obstruction route realizes shared three-body pairwise-input
  insufficiency, with the pairwise-only equation premise explicit.
- Its ordinary structural explanation is separate from the source-sensitive
  refinement that retains the typed resummation/equation/asymptotic-cutoff
  derivation.
- The cutoff-obstruction route keeps the intermediate asymptotic momentum
  distinct from the on-shell momentum and exposes their different logical
  roles in a checked retention theorem.
- The running-counterterm route retains Lambda-star phase locking and
  two-cutoff low-momentum solution agreement before the final all-cutoff
  prediction matching.
- The fitted-datum route retains the selected Lambda-star scale as well as
  the running-force parameter; the shared post-calibration interface receives
  only its narrower coupling-calibration projection.
- Named retention theorems expose the particle count, statistics, scattering
  process, and momentum in both the renormalization and pairwise-input models.
- The shared finite audit model realizes a calibrated pairwise-only setup and
  instability, retains a nonempty off-route sufficiency/stability case, and
  proves direct nonvacuous-proposition activity for all four selected indices
  and all six relation families.
- The cutoff-obstruction adapter exhibits the direct nonvacuous shared
  obstruction, while a false-setup framework countermodel blocks vacuous
  implication bridges.
- The shared mutation audit proves that changing any selected index or
  relation family fails the original pairwise-input context's exact semantics.
- `pairwise_model_inputs_establish_theory_model_grounding` uses the exact
  model-retention certificate and `SelectedPairwiseInputSetup`: completed
  two-body resummation plus the pairwise-only three-body equation. It does not
  consume nonuniqueness, cutoff sensitivity, the completed cutoff obstruction,
  or the established insufficiency endpoint.
- A named grounded certificate transfers every retained pairwise-input
  insufficiency claim to the leading short-range three-body EFT and
  represented low-energy system.
- A named post-calibration certificate transfers every retained one-datum
  energy-dependence prediction claim.
- The one-datum route projects to a direct nonvacuous post-calibration
  proposition; the shared finite witness and vacuity countermodel block a
  prediction implication with no fitted setup.
- The checked shared empirical-boundary witness retains zero calibration and
  target-calculation residuals, the quoted effective-range prediction
  `57/100` in units of the two-body scattering length, a hypothetical target
  value one, and observation/truncation allowances `1/10`. Bedaque-Hammer-van
  Kolck v2 pp. 3-4 therefore establishes an energy-dependence prediction
  after one datum without implying agreement; the discrepant target value is
  a countermodel, not a reported measurement.
- KSW independently realizes the same component without identifying its
  subtraction scheme with a cutoff three-body force.
- Controlled cutoff corrections and interpretations retain source-map status.
- Countermodels reject both promotion of the on-shell momentum to the
  asymptotic window and promotion of running-formula matching to phase-locked
  two-cutoff agreement.
- The momentum witness has positive inverse-scattering-length scale and
  cutoff, with `k = 1/a_2 < Lambda`; it therefore fails the strict
  intermediate-window inequality `1/a_2 < k` rather than relying on a
  momentum-role truth table. The two-cutoff witness has a positive low
  momentum below two ordered cutoffs and matches the counterterm to the
  supplied running value at both cutoffs, while its two low-momentum
  amplitudes disagree.
- The equation-(12) witness retains positive `s_0`, `Lambda`, and
  `Lambda_star`, the real logarithmic phase, arctangent shift, and a nonzero
  sine denominator, but assigns the wrong running value. No constant
  proposition, truth table, or assumed countermodel conclusion replaces the
  momentum-window, two-cutoff, or limit-cycle distinctions.
- Source, policy, build, formal-logic, and axiom audits pass.
