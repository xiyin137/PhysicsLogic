# Blatt-Jackson Effective-Range Analysis Target

## Literal Interpolation Semantics

Table V now has twelve explicit rational/polynomial approximations and three
strict input intervals. The selected application uses the same physical
inverse scattering length, effective range, intrinsic range, binding momentum,
and positive well depth in all three coordinate systems. The supplied
0.02-percent relative-error claim yields a checked depth interval, not exact
equality. Formula names and abstract accuracy predicates no longer suffice.

The universal positive-depth reading of the printed Yukawa part-I interval
is separately refuted at x=9/25 by the literal coefficients. This does not
silently repair a coefficient or assert a physical realization at that input.
Selected accuracy, potential reconstruction, and the author's global numeric
report remain distinct. Independent tests include another interior discrepancy,
nonexact controlled evaluations, and the unresolved dimensional length scale.

## Threshold Data And The Central Estimate

The paper-local `ThresholdExtraction` helper now encodes the actual p. 28
equations (6.5)-(6.6): `sigma0=pi*(3*a_t^2+a_s^2)` and
`f=(3*a_t+a_s)/2`. The positive-triplet, negative-singlet branch gives the
decoder `a_t=f/2+sqrt((sigma0/pi-f^2)/12)`. Its correctness is derived from
the two source moments, and the shared measurement API establishes a
nonempty exact-record fiber and unique central triplet value. The same
records identify both lengths on that branch.

The main route no longer accepts an opaque extracted-range predicate.
Its numerical input is a candidate pair satisfying the scalar source
equations, the sign branch, positive binding momentum, and a nonnegative
rounding budget for the range formula. The checked deduction gives a unique
central-value reduction and the reported range's distance from that central
value. Explicit calibration ties its reciprocal length and binding momentum
to the same quantities in the paper's controlled bound-state relation. The
existing shared extraction route now consumes this strengthened result.

This does not identify measured central values with exact values in nature.
The shape-independent central formula still comes from the controlled
approximation (5.3); the earlier bound-state route retains its separate
shape-remainder error. Rounding tolerance is not that model error and is
not the paper's experimental uncertainty. The quoted `1.56 +/- 0.13` in
units of `10^-13 cm`, the broader outer limits, and the discussion of
systematics remain experimentally qualified, not rederived numerical fits.

Three fidelity boundaries retain actual threshold formulas while rejecting
unrestricted root selection, determination from rates alone, and arbitrary
reported ranges. A separate paper-API client uses different central inputs
and nonzero rounding error without importing these diagnostic witnesses.

## Comparison, Calibration, and Error Composition

The discussion following (6.8), journal p. 28, identifies orthohydrogen
contamination as specific to the parahydrogen method. Agreement with the
crystal result motivates a reasonable assumption, not an unconditional
deductive assurance about every systematic error. The additive comparison
in `ThresholdExtraction.CoherentComparison` separates the common offset,
the parahydrogen-only offset, and two measurement errors. If method
disagreement and both measurement errors are bounded, the method-specific
offset is bounded by their sum. Absolute accuracy additionally needs control
of the common offset and the crystal error.

The diagnostic configurations use lengths `(2,-10)` and
`(466/217,-2150/217)`, common offsets `0` and `-58/217`, and the same
binding momentum `8/15`. They have the same threshold rate and both reported
coherent amplitudes, yet distinct positive ranges `15/64` and
`7095/14912`. Both retain zero bound-state residual and the selected
small-range branch inequalities. Their real quadratic phase functions
produce actual elastic S-wave amplitudes, but differ away from threshold.
They are dimensionless diagnostic models, not a claim of historical common
bias, identical full scattering curves, or a realized microscopic potential.

The measurement API proves nonidentification from these coarse records.
Adding an exact offset reference calibrates the decoder and determines the
range in the declared noiseless comparison class. Correct arithmetic on the
reported centers alone does not establish the main route's independent
`TripletCentralCalibrationAt` input.

The main extraction route now derives
`|reportedRange-effectiveRange| <= roundingBudget + modelErrorBound`.
The helper retains the explicit inverse-bound-state factor
`modelErrorBound=2*residualBound/gamma^2`. A concrete example rejects
replacing this sum by the maximum of the component bounds. Four new
fidelity boundaries and independently constructed consumer examples test
these calibration and error distinctions; the consumer also exercises
nonzero errors in both coherent methods.

Journal p. 29 separately stresses precautions against systematic errors.
The central-calibration results above do not by themselves propagate finite
experimental intervals. The following route makes the additional bounded-error
assumptions explicit, without reproducing the historical uncertainty limits.

## Finite Input Accuracy

`ThresholdExtraction.FiniteAccuracy` represents measured records as the
actual spin-weighted rate, coherent amplitude and binding momentum plus
three separate error variables. Only their absolute bounds are imposed;
there is no probabilistic independence assumption. An inhabited compatible
record supplies the actual-input box, rather than treating reported centers
as exact physical quantities.

On the negative coherent-amplitude branch, the source decoder is monotone
in both input arguments. If its lower endpoint is positive, the binding
momentum has a positive lower endpoint, and
`1/aLower <= gammaLower`, the enclosure is

```text
rangeLower = 2*(gammaLower - 1/aLower)/gammaUpper^2
rangeUpper = 2*(gammaUpper - 1/aUpper)/gammaLower^2.
```

These bounds deliberately retain both occurrences of uncertain binding
momentum, with conservative opposite denominator endpoints. They are not
claimed optimal: additional joint constraints could narrow the interval.
The main finite-accuracy theorem identifies the candidate's physical
parameters with the selected scattering and binding quantities, then
enlarges this input interval by the controlled bound-state model error.
It does not assume `TripletCentralCalibrationAt` or
`TripletExtractionCalculation`.

Two candidates with nonzero errors in all three inputs realize the same
reported record and obey a nonzero-width range interval, but have distinct
ranges. Another candidate gives the same reported record while violating
the binding-momentum error budget and lying outside the interval. Thus
recording uncertainty bounds does not prove that the physical errors satisfy
them. These are dimensionless diagnostics, not a historical refit or a
construction of microscopic potentials.

An independent numerical client reconstructs different input intervals and
both compatible candidates, checks its exact closed input and output types,
and uses the shared measurement and paper APIs. The historical preferred
`1.56 +/- 0.13` estimate, threefold-error outer limits, and statistical
coverage remain separately qualified; no confidence level is inferred.

## Primary Source

John M. Blatt and J. David Jackson, *On the Interpretation of
Neutron-Proton Scattering Data by the Schwinger Variational Method*,
*Physical Review* **76** (1949), 18-37.

The original APS version-of-record PDF is archived locally as:

- `references/paradigm/nuclear/blatt-jackson-1949/blatt-jackson-1949-original.pdf`
- `references/paradigm/nuclear/blatt-jackson-1949/SOURCE.md` records the DOI,
  publisher URL, retrieval date, and SHA-256 checksum.

No author TeX source is available.

## Formal Scope

`PhysicsLogic/Papers/BlattJackson1949.lean` must capture:

1. the neutral S-wave radial and integral-equation setup;
2. Schwinger's stationary scattering functional, its quadratic trial-wave
   error, and the absence of a general upper- or lower-bound guarantee;
3. selection of the zero-energy trial wave, control of its interior error,
   and exact determination of the first two phase-function coefficients;
4. the two-parameter shape-independent effective-range law and its
   order-`k^4` remainder;
5. the resonance-wave definition of intrinsic range and the inability of
   low-energy scattering length and effective range to determine well shape;
6. analytic continuation to the deuteron pole, the controlled bound-state
   relation, and derivation of its two iterative corrections from the
   continued shape remainder and selected perturbative branch;
7. extraction of the triplet effective range from epithermal scattering,
   coherent scattering, and deuteron binding data;
8. the weaker singlet assessment, including possible systematic error and
   the prospect of improved measurements;
9. calculation of the first shape-sensitive coefficient for square,
   Gaussian, exponential, and Yukawa wells;
10. the conclusion that the shape term is too small for the available data,
    together with the long-tail sensitivity and unresolved tensor-force
    qualification;
11. the Section VIII higher-order deuteron relation, shape-conditioned
    extraction of intrinsic range and well depth for all four conventional
    well shapes, and the three well-depth interpolation relations tabulated
    for each shape with their declared validity ranges and accuracy;
12. the conclusion that those conditional extractions do not select a unique
    potential shape from the triplet data;
13. the exact solvability qualification for the square and exponential
    well-depth relations despite retaining uniform interpolation formulas;
14. the deferred proton-proton companion analysis and tensor-force extension.
15. a selected universality explanation witnessed by the distinct square and
    Yukawa wells: their common scattering-length/effective-range data control
    the same selected low-energy phase behavior, while potential shape and
    higher-order information remain distinct and unresolved.
16. the resulting compatibility of derivational reduction with autonomous
    multiple realization: every realizer in the selected two-well context
    supports the retained low-energy behavior, while the macrodescription
    does not uniquely recover a well shape.

## Shared Framework Boundary

### Actual Stationary Functional

The paper-local `SchwingerFunctional` namespace constructs the quotient
`F_k[u] = Q_k(u,u) / L_k(u)^2`. Its linear overlap and symmetric bilinear
numerator are explicitly identified with the half-line integrals of (2.11),
using `W = -2 mu V / hbar^2` and the standing Green kernel
`sin(k min(r,r')) cos(k max(r,r')) / k`. The potential is an operator on the
radial trial space; local multiplication and nonlocal integral-kernel
representations remain distinct, following the generalization on p. 23.

The supplied calculation contains integral realizations, integrability,
symmetry/interchange, the actual standing-wave integral equation, and its
radial/cotangent/phase readouts. It does not contain stationarity or the
quadratic phase-error conclusion. Lean derives the Euler pairing, actual
directional derivative, and exact error identity. Potential-null variations
leave the functional unchanged. Nonzero rescaling leaves the quotient
unchanged; zero overlap is excluded, not hidden by totalized division.

The zero-energy wave has the regular origin, integral realization of the
differential equation, and exterior normalization `u_0(r) + alpha r -> 1`
of (3.1)-(3.2). The finite-energy
reference is divided by its overlap to match that cosine normalization before
comparing interaction-region errors. A positive overlap lower bound and
uniform quadratic-form/interior-error estimates on a nonempty positive
momentum interval are explicit sufficient analytic obligations. They are a
precise reconstruction of the paper's order estimates, not a claim that the
original proves these norm bounds for every short-range operator.

Regularity is expressed by one origin slope and the Volterra equation
`u_0(r) = slope*r - integral_0^r (r-s)*(W u_0)(s) ds`, with locally integrable
force. This does not require a second derivative at every potential step.
It also excludes a jump at the origin that pointwise equations for `r>0`
and an independently assigned value `u_0(0)=0` could miss. An actual candidate
equal to one at every positive radius and zero at the origin satisfies the
free differential equation away from zero and the far-field normalization,
but cannot satisfy the regular integral equation. It is an unphysical
candidate, not an admissible scattering solution.

`EffectiveRangeReductionCalculation` supplies the fixed trial functional's
quartic expansion and the actual integral
`r_0 = 2 integral [(1-alpha r)^2-u_0(r)^2] dr`, not the exact physical phase's
coefficients. The checked route transfers that expansion to the physical
phase through the shared `ScaleAndRegime` approximation-composition theorem.
The constant and quadratic coefficients are actual limits as `k -> 0+`.
The resulting theorem now explicitly returns the shared
`EffectiveRangeExpansion.NonvacuousEffectiveRangeExpansionAt`; the old
`SchwingerFunctional.LowEnergy` definitions and theorem names remain
compatible delegates to that common error/limit API. Bethe independently
establishes the same result from a fixed-potential radial family. This
reuse does not identify the stationary-functional and radial-comparison
derivations, infer the uniform rate from the first two limits alone, or
turn coefficient uniqueness into potential or full-amplitude recovery.
Literal evaluation of (2.11) at `k=0` is totalized to zero in Lean and is not
the scattering-length limit. The selected energy, wave label, complex radial
profile, and continued cotangent belong to the same paper-local data.

The controls use computed homogeneous quadratic functionals. An indefinite
form gives both error signs; positive and negative forms show that extra
operator information can still give a bound. Simultaneously shrinking an
exact wave and an inaccurate trial makes absolute wave error tend to zero
while leaving their phase error nonzero. A fixed-trial momentum family has
the exact first two limiting coefficients but a nonzero quartic term. These
are method-level operator controls, not microscopic nuclear potential fits.
The earlier assigned scalar readouts are archived under
`deprecated/paper-controls/BlattJackson1949AssignedVariationalReadouts.lean`.

### Repeated Effective-Range Inference

Bethe 1949 and Blatt-Jackson 1949 independently earn
`Framework/LowEnergyEffectiveRangeReduction.lean` and
`Framework/EffectiveRangeBoundStateExtraction.lean`.

The shared component retains only the repeated physical inference:

- a short-range neutral S-wave channel is selected in a low-energy regime;
- a zero-energy reference is controlled and the scattering length is defined;
- the controlled reduction consumes both and returns effective range and the
  two-parameter phase law as sibling outputs;
- a separate higher-order calculation supports small corrections in the
  selected regime while detailed interaction shape remains unresolved.

The derivation mechanisms remain paper-local. Bethe uses an exact
finite-range comparison identity and a controlled interior-wave replacement.
Blatt and Jackson use Schwinger's stationary variational functional and the
quadratic effect of trial-wave error.

The established shape-independent law must retain the
`ZeroEnergyTrialControlCalculation`, stationary reduction calculation, and
identification bridge. The shared adapter reconstructs only the neutral
S-wave, analyzed-energy, short-range, and low-energy premises from the shared
setup; the Schwinger functional, exact wave, trial wave, and asymptotics stay
paper-local. It then replays the retained control and reduction contracts.
The established higher-order scope likewise retains its calculation and
interpretation contracts so the shared higher-order route is rebuilt from
the shared phase law rather than copied from cached conclusions.

At the paper-local source-map level,
`ZeroEnergyTrialPhysicalSetup` is its own semantic atom and independent source
step. The composite `ZeroEnergyTrialSetup` must be built from that local
physical premise together with the certified variational foundation, rather
than accepted wholesale while merely listing the variational route as a
dependency.
`EffectiveRangeIdentificationBridge` is its own semantic atom and independent
source step; it is not hidden inside the completed effective-range result.
Function-shaped calculation and interpretation contracts are supplied
independently, while result steps apply them to local setups and certified
predecessor outputs. The higher-order deuteron result explicitly consumes the
triplet, higher-shape, and intrinsic-range outputs that its calculation uses.
Coverage reconstructs each inherited atom from the exact `ClaimsHold` premise
map of the step being certified; route certificates establish availability but
are never mined for cached outputs. The reduction/emergence conclusion is a
substantive scoped route result with interpretive provenance, and the complete
result names it as an explicit premise. Raw paper-local inputs construct the
entire declared route list through `all_routes_are_semantically_realizable`.

The same source-ordered route must directly realize
`DirectEffectiveRangeDerivationalReductionAt`. The stationary functional and
controlled zero-energy trial calculation supply the source support, while the
two-parameter and shape-term calculations establish controlled reduced phase
behavior with unresolved detailed shape. The adapter does not consume the
established or nonvacuous shared endpoint. This shared one-route reduction is
distinct from the paper-local square/Yukawa multiple-realizer result below;
it asserts neither universality nor autonomous emergence.

The same raw stationary-functional route must also realize an ordinary
structural explanation of the selected controlled phase behavior. Its
constraint is only the proof-free short-range scattering description, not a
completed law or derivational wrapper. The typed
`stationaryFunctionalAndZeroEnergyTrial` source relation must reconstruct the
shared route before realizing the stricter source-sensitive explanation.
This preserves Blatt-Jackson's variational history without identifying it
with Bethe's comparison-and-replacement derivation or the later two-well
universality result.

Blatt and Jackson must assign the five selected indices in the shared context,
use its unique `selectedModel` retaining those indices and all eleven
route-used relation families, prove exact selected semantics, and use that
same model for the route and theory/world grounding. Exact selected semantics
must be required by model membership,
representation, and entailment rather than inferred from route completion.

The second component begins with the established order-`k^2` law, before
Section VII's higher-order work, and retains the repeated route from a selected
deuteron bound state and deferred tensor-force scope through a
controlled bound-state relation and measured epithermal, coherent-scattering,
and binding inputs to the extracted, qualified triplet effective-range
estimate. The analytic
continuation to the deuteron pole and equations (5.1)-(5.5) remain
paper-local.

### Controlled Binding Iteration

Original pp. 26-27 distinguish the approximate quadratic equation (5.3),
its controlled iteration (5.5), and the inverse use of measured binding
momentum to extract the effective range. Bethe's original pp. 39-40 use an
exact energy-dependent comparison range before replacing it by `r0`.
The new forward iteration is therefore paper-local, not another shared
framework extracted from only one primary derivation.

The raw Blatt-Jackson continuation supplies the actual phase remainder
`R53`, `|R53| <= C*r0^3*gamma^4`, and sufficient branch conditions
`alpha > 0`, `r0 >= 0`, `0 < gamma <= 2*alpha`, `r0*alpha <= 1/2`.
A requested relative tolerance obeys `0 <= theta < 1` and
`C*(r0*gamma)^3 <= theta`. These imply `|R53| <= theta*gamma`.
The continued phase and radial decay derive (5.3); neither that binding
formula nor (5.5) is a raw readout field.

`BindingIteration` then derives
`gamma = alpha + r0*alpha^2/2 + r0^2*alpha^3/2 + R55`, where `R55` is
computed from the actual momentum and
`|R55| <= (5+48*C)*r0^3*alpha^4`. The constants are sufficient bounds
chosen for this reconstruction, not numerical estimates printed by the
authors. A separate quantified family theorem keeps one common `C` over
a positive parameter interval; a pointwise bound is not silently promoted
to a uniform asymptotic statement. The inverse range error is separately
bounded by `2*C*r0^3*gamma^2`. At zero range the shape bound itself forces
`R53 = 0`.

Two constructed even, entire phase functions have the same first two
effective-range coefficients, unitary S matrices at every positive real
momentum, and genuine zeros at their lower-half-plane binding momenta.
They satisfy common uniform remainder and relative-precision bounds but
have distinct third binding coefficients. Another boundary retains all
this control without satisfying the truncated quadratic exactly. These
are analytic scattering-function diagnostics, not finite-range nuclear
Hamiltonians, regular interior-wave constructions, or historical data fits.

### Source-Specific Extraction

The established bound-state relation must retain the analytic-continuation
calculation, and the established triplet result must retain the empirical
extraction calculation and terminal qualification. The child adapter must
recover the local shape-independent law from the embedded shared
two-parameter endpoint, replay the
continuation to obtain the shared relation and control, then rebuild the
local extraction setup and relation from the shared bound state, measured
data, relation, and control before invoking the extraction calculation.

The same raw route must realize a typed source-sensitive structural
explanation of the qualified triplet-range estimate. Its source relation must
retain the stationary variational setup/calculation, zero-energy-trial
reduction contracts, deuteron/data setup, scattering-matrix continuation and
pole calculation, and empirical extraction contract. It must not contain an
established shared extraction, nonvacuous endpoint, ordinary explanation, or
evidence support. This distinguishes equations (5.1)-(5.5) from Bethe's
comparison-wave ground-state specialization despite their common output.

The paper also exercises the paradigm-level predictive-truncation interface.
The exact phase function and the shape-independent order-`k^2` expression are
distinct descriptions of one selected triplet-channel, low-energy observable.
The order-`k^4` remainder and controlled phase-function relation establish
only `TruncationAccuracyBridgeAt` for that sector and declared accuracy. They
do not establish the uniform `TruncationAccuracyBridge` over other channels,
energies, regimes, observables, or accuracy notions. The selected pair and
its exact phase-function value explicitly witness an inhabited target sector,
so the controlled prediction is not an empty-sector universal statement.

The paper also realizes the paradigm-level universality interface, but only
for a selected two-well comparison. The square and Yukawa potentials are
explicitly distinct realizers with the same retained low-energy parameters.
Those shared parameters control the selected triplet-channel phase behavior,
so the checked theorem yields `UniversalityExplains`. The theorem is conjoined
with the intrinsic-range scope: it does not identify the potentials, resolve
their detailed shapes, remove the order-`k^4` remainder, or quantify over all
short-range interactions.

That same restricted context realizes the reduction/emergence distinction.
Its explicit derivation bridge carries the selected phase behavior from each
realizing well to the shape-independent parameterization, while the square
and Yukawa wells remain distinct realizers and the macro behavior is robust
across the declared realization class. The result is therefore both
derivationally reduced and autonomously emergent in the neutral formal sense.
It is not an ontological claim about nuclear forces, a universal statement
about arbitrary potentials, or a denial that higher-order scattering can
recover additional shape information.

The Blatt-Jackson adapters must expose both complete shared routes and
establish explicit theory/model/world grounding. Low-energy grounding must
delegate to the generic selected-setup constructor from a paper-local neutral
S-wave, short-range, analyzed-energy, low-energy proposition without consuming
the stationary variational calculation, controlled reference, two-parameter
outputs, higher-order assessment, or established reduction. Bound-state
grounding must likewise delegate to the generic selected-child-setup
  constructor from the established shared two-parameter law and
  Blatt-Jackson's selected deuteron, deferred tensor-force scope, plus
  epithermal, coherent-amplitude, and binding data,
without consuming the pole-relation calculation, approximation control,
  parameter extraction, estimate qualification, or established child result.
  The shared frameworks also
record the converse independence: declaring every theory and world claim true
does not reconstruct either technical route.

The stronger parent-child composition separately requires Blatt and Jackson's
stationary-functional/zero-energy reduction source, including the higher-order
shape-control hypotheses absent from the empirical extraction source, and
their independent scattering-matrix/measurement extraction source. Its third
paper-local handoff retains the derived stationary law, analytically
continued bound-state relation, literal `S(-i gamma) = 0` pole and printed
equations (5.2)-(5.5), binding/epithermal/coherent evidence, controlled
approximation, and qualified triplet effective range. This does not solve
the approximate equation as an exact relation, identify Bethe's distinct
comparison-ground-state history, recover a singlet range, determine a unique
well shape, or complete the expressly deferred tensor-force extension.

## Logical Cautions

- Stationarity with the explicit symmetry and admissibility conditions gives
  an exact quadratic error identity, not a general one-sided bound. Additional
  positivity may give a bound in a particular model.
- A small unnormalized absolute wave error is insufficient. The normalized
  comparison and uniform denominator control must remain in the low-energy
  route.
- Exact first and second expansion coefficients do not make the truncated
  two-parameter law exact at all energies.
- A controlled low-energy phase relation does not establish a uniform
  predictive bridge for every observable sector or accuracy.
- Equal scattering length and effective range do not identify intrinsic
  range or potential shape.
- Selected low-energy universality does not erase higher-order shape
  dependence or establish universality for arbitrary potentials and energies.
- Derivational reduction of the selected low-energy behavior does not imply
  unique recovery of a microscopic potential; conversely, the two-well
  comparison is not a class-wide claim about every nuclear interaction.
- The deuteron relation inherits the effective-range truncation.
- A measured triplet range does not determine the singlet range.
- Small shape coefficients for four central wells do not prove smallness for
  arbitrary interactions.
- Extracting an intrinsic range and well depth after assuming a square,
  Gaussian, exponential, or Yukawa shape does not show that the data select
  that shape.
- The three interpolation relations are calculated paper outputs, not
  mathematical identities proved in this repository.
- Their quoted accuracy is retained only on the paper's declared parameter
  ranges; it is not generalized beyond those domains.
- The paper explicitly leaves the tensor-force effect unresolved.

## Acceptance Criteria

- Every main route terminates in a substantive Lean theorem.
- The actual integral equation must derive stationarity and the error identity;
  the fixed-trial expansion must be transferred to actual positive-momentum
  phase limits. Those outputs cannot be restored as structure fields.
- Exact stationarity, controlled approximation, empirical input,
  interpretation, and open scope are represented separately.
- The exact first two coefficients, explicit order-`k^4` remainder, and
  controlled phase relation realize the shared
  `TruncationAssessmentContext.ControlledAt` proposition.
- The same route realizes a pointwise `TruncationAccuracyBridgeAt` and derives
  controlled prediction only for the selected triplet channel, energy,
  regime, and accuracy relation, with the exact phase value retained as a
  target-prediction witness.
- The intrinsic-range route realizes `UniversalityExplains` for two explicitly
  unequal square and Yukawa potentials while retaining physical distinction
  and unresolved detailed shape in the same semantic conclusion.
- The same route exposes `DerivationalReductionAt` and
  `AutonomousEmergenceAt` together through a named paper-local theorem, and
  the complete result consumes that checked conclusion.
- Every source-map atom has a paper-local semantic interpretation.
- Every named route has a checked semantic realization theorem.
- The shared effective-range route is realized by both Bethe and
  Blatt-Jackson without identifying their derivation mechanisms, and every
  shared claim transfers through the Blatt-Jackson interpretation.
- The raw stationary/continuation/data route realizes the typed
  source-sensitive shared extraction explanation without consuming a terminal
  shared extraction or evidence endpoint.
- `EstablishedShapeIndependentLaw` retains the zero-energy control,
  reduction, and identification contracts, and
  `EstablishedHigherOrderShapeScope` retains its higher-order calculation and
  interpretation; the shared adapter replays these contracts from the shared
  setup, controlled reference, and phase law.
- The source map exposes `EffectiveRangeIdentificationBridge` as a separate
  atom and independent step, then applies it with the law and remainder in
  the effective-range result step.
- The source map exposes `ZeroEnergyTrialPhysicalSetup` separately, and the
  effective-range coverage theorem extracts the certified variational result
  to construct `ZeroEnergyTrialSetup` before applying the independent control,
  reduction, and identification contracts.
- Function-shaped calculation and interpretation contracts remain independent
  hypotheses rather than fake derived nodes in the source graph.
- Every premise-aware route step recovers its exact declared atoms from the
  checked `ClaimsHold` map; no route certificate is used as an output oracle.
- Raw paper-local inputs certify the complete source-ordered route list before
  per-route exhaustiveness is projected from that certification.
- The selected reduction/emergence proposition is classified as a substantive
  scoped conclusion, retains interpretive provenance, and is consumed by the
  complete result rather than extracted implicitly from a route certificate.
- The higher-order deuteron result consumes the certified triplet,
  higher-shape, and intrinsic-range outputs together with its independent
  calculation and interpretation contracts.
- The named Blatt-Jackson reduction model has an exact semantic-retention
  certificate, and all thirteen shared claims, including the partial
  two-parameter endpoint, are realized for that same model.
- Blatt-Jackson's established low-energy route projects to the direct
  nonvacuous reduction proposition; all five selected indices and eleven
  relation families are independently route-active in the finite audit.
- The shared established reduction is definitionally exact selected semantics
  together with the direct nonvacuous reduction proposition.
- Reduction-model grounding is independently constructible from the
  paper-local neutral S-wave, short-range, analyzed-energy, low-energy setup
  and physical representation inputs. A false setup cannot ground an exactly
  selected model, while a separate checked model has complete setup and
  grounding with the controlled-reference output and reduction route false.
- The grounded bound-state extraction exposes a named theory/world transfer
  certificate for all twelve retained extraction claims.
- The established bound-state extraction is definitionally exact child
  selection together with the direct nonvacuous composed result.
- Bound-state-model grounding is independently constructible from the
  established parent two-parameter law and Blatt-Jackson's selected deuteron,
  deferred-tensor-force, and aggregate data setup. A false parent setup cannot
  ground the child, while a checked converse
  model has the complete parent/bound-state/data setup and grounding with the
  relation calculation and extraction route false.
- Blatt-Jackson's extraction context owns the bound-state energy, experiment,
  and extracted parameter; its unique named model retains those selections,
  the exact parent reduction, and all eight extraction-specific relation
  families before the child route applies.
- The Section V-VI inputs project to the direct nonvacuous extraction
  proposition; all thirteen order-`k^2` parent components and all eleven child
  additions are directly active, without treating equation (5.3) as exact.
- The bound-state and triplet established results retain their terminal
  continuation, control, extraction, and qualified-estimate outputs. Checked
  reconstruction theorems recover the calculation contracts, and the shared
  child adapter replays them from the embedded parent two-parameter law,
  shared bound-state and uncoupled S-wave setup, relation control, and measured
  inputs.
- Countermodels separate stationarity from a bound, low-order control from
  all-order exactness, low-energy parameters from well shape, triplet from
  singlet extraction, central-well evidence from tensor-force closure, and
  shape-conditioned parameter extraction from unique shape selection.
- The paper-local countermodels retain source-shaped numerical
  distinctions: positive binding momentum and continued momentum `-i gamma`
  versus the printed pole package; computed stationary functionals with both
  error signs or with a bound supplied by additional positivity; shrinking
  unnormalized wave error with unchanged phase error; a fixed-trial family
  with actual limiting coefficients and a nonzero `k^4` term; equal low-energy parameters for
  distinct wells; the triplet equation-(5.3) relation versus unresolved
  singlet uncertainty; small negative/positive central shape coefficients
  versus an uncontrolled tensor correction; and two successful
  shape-conditioned fits without a discriminating signal. No constant
  proposition, enum truth table, or assumed countermodel conclusion is used.
- The exact radial step now requires an actual nonzero regular decaying
  wave and matching of its growing coefficient. It derives the source's
  S(-i*gamma)=0 before using the separately guarded cotangent representation,
  continued effective-range expansion, and derived controlled iteration.
  The inferred range error retains 2*delta/gamma^2 and its quantitative bound.
  Physical controls exclude a growing
  mode despite negative energy, a totalized cotangent-pole quotient despite
  its value zero, an out-of-branch positive quadratic root, an exact-quadratic
  interpretation of controlled iteration, and a unique next coefficient
  inferred from analytic unitary phase data of only the retained order.
- Source, policy, build, formal-logic, and axiom audits pass.

## Non-Goals

- constructing full radial or integral-equation solutions for general nuclear
  potentials, beyond the explicitly supplied source realizations;
- evaluating the effective-range or shape-coefficient integrals in Lean;
- proving or reevaluating the numerical well-shape tables, plots, and
  interpolation coefficients;
- reanalyzing the 1949 experimental data;
- importing later effective-field-theory power counting;
- completing the proton-proton or tensor-force papers deferred by the
  authors.
