# Bethe Effective-Range Theory Target

## Primary Source

H. A. Bethe, *Theory of the Effective Range in Nuclear Scattering*,
*Physical Review* **76** (1949), 38-50.

The original APS version-of-record PDF is archived in:

- `references/paradigm/nuclear/bethe-effective-range-1949/`

No author TeX source is available.

## Formal Scope

`PhysicsLogic/Papers/Bethe1949.lean` must capture:

1. the finite-range neutral S-wave setup, exact comparison identity, and
   zero-energy specialization;
2. the controlled replacement of finite-energy interior wavefunctions by
   zero-energy wavefunctions and the resulting two-parameter effective-range
   law;
3. the separate insertion of that phase law into the observable S-wave cross
   section, including both of equation (17)'s literal
   `4 pi sin(delta)^2 / k^2` and
   `4 pi / (k^2 + (k cot delta)^2)` value formulas; an explicitly positive
   selected `k^2` identified with the same physical wave number squared; the
   same-energy nonzero-sine phase-shift readout; the derived positive cross
   section and numerical `4 pi / k^2` unitarity bound; saturation precisely
   when `cos(delta) = 0`; and the warning that the next cross-section term is
   required near the maximum;
4. the higher-order shape coefficient, its smallness at the stated energies,
   the sign-sensitive diagnostic that upward curvature would favor a
   concentrated potential while downward curvature would favor a long-tailed
   potential, the triplet/singlet intrinsic-range contrast between square and
   long-tailed wells, the fact that present deviations are not significant,
   and the distinction between accurate interpolation and determination of
   the potential shape from one channel;
5. extraction of the neutron-proton triplet effective range from deuteron
   binding and low-energy scattering data, retaining equation (19)'s exact
   `alpha = gamma - (1/2) gamma^2 rho(0,-epsilon)` relation separately from
   the controlled replacement of the energy-dependent range by `r0`;
6. the separate singlet-range qualification: neutron-proton singlet data do
   not determine the range accurately, so approximate proton-proton/
   neutron-proton singlet-force equality and the separate borrowing of the
   proton-proton effective range are both retained as assumptions;
7. the Coulomb comparison construction and Coulomb-modified effective-range
   law for proton-proton scattering: actual regular/irregular waves, the
   two-proton Bohr radius, origin logarithm cancellation, dimensionless
   source function, separate charged energy and neutralization errors, and
   an independently qualified zero-momentum nuclear threshold;
8. the finite proton-proton calibration and validation samples, laboratory-
   energy slope conversion, qualified range estimate, and separate Wilson
   error-compatible and Dearnley discrepant higher-energy comparisons;
   the latter retains the concentrated-potential direction, excess over the
   square-well expectation, excluded P-wave tensor explanation, and open status;
9. the comparison of proton-proton and neutron-proton singlet interactions
   without explicitly reconstructing a nuclear potential;
10. the conclusion that the interactions differ slightly beyond the stated
    uncertainty and robustly across the considered potential shapes while
    charge independence remains a good approximation conditional on common
    range and shape, whose equality is left unproved;
11. the paper's deferred tensor-force and deuteron photoeffect extensions.

## Shared Framework Boundary

The neutral radial route uses actual one-sided derivatives and an integral
radial equation, permitting finite potential steps. The physical reduced
waves vanish at the origin; comparison waves have value one there. The exact
finite-radius Wronskian identities (6) and (8) are analytic inputs. Lean
subtracts them, retains the actual boundary remainder, and derives (10) only
with an integrable overlap and a boundary limit of zero. Exact exterior
matching is sufficient in its proper domain, but the formalization must not
impose compact support on every short-range potential discussed by Bethe.

Equations (13) and the exact definition inside (14) use actual Lebesgue
integrals. The approximate replacement in (14) is separate: an integrable
wave-replacement integrand J with integral |J| <= epsilon gives
|rho/2-r0/2| <= epsilon and hence |k cot(delta)-(-alpha+k^2*r0/2)| <= k^2*epsilon.
This sufficient quantitative control is an explicit reconstruction, not a
numerical bound supplied by the paper. At nonzero energy, exact phase
agreement requires rho=r0. A uniform O(k^2) range-replacement estimate gives
O(k^4) phase error; bare continuity does not. Finite radial equations without
boundary matching, nonzero controlled remainders, and a continuous but
slower range approach have checked counterexamples. An independent elastic
unitary phase-family client tests error composition without claiming a
fixed-potential inverse-scattering construction.

The uniform extension `RadialComparison.Family` must fix one potential and
the same zero-energy actual/comparison waves across momenta. Its shared
expansion theorem takes the radial and finite-Wronskian inputs, boundary
limit, actual zero-energy derivative and overlap integral, and one uniform
interior L1 bound. It must derive, rather than assume, the fourth-order
phase bound and the actual two coefficient limits. This is a sufficient
analytic reconstruction of the paper's order claim, not a bound computed
for a particular nuclear potential. The shared positive-momentum result
does not supply the later bound-state continuation or range replacement.

Bethe 1949 and Blatt-Jackson 1949 independently realize
`Framework/LowEnergyEffectiveRangeReduction.lean` and
`Framework/EffectiveRangeBoundStateExtraction.lean`.

The shared component retains the common controlled inference from a selected
short-range neutral S-wave regime through a zero-energy reference,
scattering-length and effective-range identification, a two-parameter phase
law, and a separate higher-order accuracy assessment that leaves interaction
shape unresolved. Bethe's exact finite-range comparison identity and
controlled interior-wave replacement remain paper-local.

The shared zero-energy stage returns the controlled reference together with
the scattering-length definition; the subsequent reduction consumes both and
returns the effective-range definition and phase law together. Bethe's
established law is output-led: it retains the paper-local neutral comparison,
low-energy setup, controlled replacement, phase law, and identification
output, but not the implication-valued
`EffectiveRangeRouteCalculation` or identification bridge that produced
them. The output-led adapter reconstructs the shared neutral S-wave,
finite-range, and low-energy propositions from those terminal facts, while
the source-sensitive adapters receive the raw comparison, replacement,
identification, higher-order, and shape-interpretation contracts explicitly.

That output-led route must also realize the shared
`DirectEffectiveRangeDerivationalReductionAt` endpoint directly. Bethe's
selected short-range scattering description realizes the selected
two-parameter description only with the inhabited low-energy setup; its exact
comparison and zero-energy replacement supply source support; the phase-law
and small-correction calculations supply controlled reduced behavior. The
adapter may not consume the established or nonvacuous shared reduction and
does not infer detailed interaction shape, empirical adequacy, or unique
potential recovery.

The same raw comparison route must also realize an ordinary structural
explanation of the selected controlled phase behavior. Its constraint is only
the proof-free short-range scattering description, not a completed law or
derivational wrapper. The typed
`comparisonIdentityAndInteriorReplacement` source relation must reconstruct
the shared route before realizing the stricter source-sensitive explanation.
Thus Bethe's source remains visible even though the ordinary phenomenon agrees
with Blatt-Jackson's controlled low-energy behavior.

Bethe must assign the five selected indices in the shared context, use its
unique `selectedModel` retaining those indices and all eleven route-used
relation families, prove exact selected semantics, and use that same model for
the route and theory/world grounding. Exact
selected semantics must be required by model membership, representation, and
entailment rather than inferred from route completion.

The second component begins after the order-`k^2` law is established and
before the later shape analysis. It retains the common route from a selected
deuteron bound state and deferred tensor-force scope through a
controlled bound-state relation and measured binding and scattering data to
the extracted, qualified triplet effective-range estimate. Bethe's
comparison-wave derivation of the controlled
bound-state relation in equation (19) remains paper-local; equation (27) is
the resulting empirical extraction. Control of equation (19) at the deuteron
energy is a separate paper-local proposition from accuracy of the
positive-energy scattering law; the shared adapter must consume the former.

Bethe's source-local triplet calculation must retain two replayable contracts:
one taking the recovered effective-range law and selected deuteron bound state
to equation (19)'s calculated and controlled relation, and one taking that
relation, its control, and the measured binding/scattering inputs to equation
(27)'s extracted and qualified range. The child adapter must recover the local
parent law from the embedded shared two-parameter endpoint and use the shared
bound-state, uncoupled-channel, relation, control, and data inputs rather than
returning a cached triplet result.

The same raw route must realize a typed source-sensitive structural
explanation of the qualified triplet-range estimate. The source relation must
contain the comparison setup/calculation, low-energy approximation and
reduction contracts, deuteron/data setup, bound-state-relation calculation,
and parameter-extraction calculation. It must not contain an established
shared extraction, nonvacuous endpoint, ordinary explanation, or evidence
support. This keeps Bethe's ground-state specialization distinct from
Blatt-Jackson's scattering-matrix continuation even at their common endpoint.

The Bethe adapters must expose both complete shared routes and establish
explicit theory/model/world grounding. Low-energy grounding must delegate to
the generic selected-setup constructor from a paper-local neutral S-wave,
finite-range, selected-low-energy proposition without consuming the comparison
identity, controlled zero-energy reference, two-parameter outputs, higher-order
assessment, or established reduction.
Bound-state grounding must likewise delegate to
the generic selected-child-setup constructor from the established shared
two-parameter law and Bethe's selected deuteron, deferred tensor-force scope,
and binding/scattering data,
without consuming the equation-(19) relation calculation, its control output,
  the parameter extraction, estimate qualification, or established child
  result.
Effective-range data used as later EFT
inputs or recovery targets do not by themselves count as independent
realizations of either route.

Bethe's Coulomb construction, proton-proton analysis, and charge comparison
remain paper-local. Blatt and Jackson's Schwinger functional, intrinsic-range
analysis, Section VIII shape-conditioned well parameters and interpolation
formulas, and tensor-force qualification likewise remain paper-local.

The charged construction uses D=2*hbar^2/(M*e^2), eta=1/(k*D), and the actual
C0^2=2*pi*eta/(exp(2*pi*eta)-1). The source g is the convergent series in
(47a), not an unconstrained readout or a differently normalized modern h.
Equation (42)'s normalized regular/irregular Coulomb basis and exterior
matching derive the actual relative nuclear phase. Its common asymptotic
phase offset remains an explicit basis input; the Gamma convention in
(40) is not claimed as a separate derived formula. Radial dynamics on
strictly positive intervals permit nuclear-potential steps.

The comparison derivatives share the actual divergent logarithm. The proof
must subtract at the same radius before the origin limit, and must derive
f=D*(-alpha'+k^2*rho/2) from the derivative comparison. Finite-radius
integration and special-function boundary expansions are explicit analytical
inputs. Replacing rho by the charged zero-energy range requires its own L1
control; its reduced phase error is bounded by k^2*epsilon and its
dimensionless plot error by D*k^2*epsilon. Removing Coulomb distortion from
the same-potential zero-energy waves needs a different L1 control. The two
errors add, and neither unweighted bound supplies section VII's weighted
charge-comparison integrals.

Section VII now has its own exact weighted route. Actual same-potential
neutral/charged equations, the two finite Wronskian identities, a positive
cutoff, integrable weighted balance, and the asymptotic boundary difference
derive a zero comparison Wronskian. Nonzero comparison values give the
logarithmic-slope equality and `alpha_P=-phi'/(phi-r*phi')`; the readout
denominator is derived to be nonzero.

The cutoff reference uses the actual infinite-length square-well sine
profile or the supplied exponential trial wave, with finite-length series
remainders retained. The square-well reference range is tied to the actual
potential range. A common positive-radius band and logarithmic Lipschitz
control convert the cutoff error into its own readout error. Wave value,
wave slope, fitted source intercept, denominator margin, and the rational
remainder in the printed first-order formula remain separate quantitative
inputs. Their sufficient numerical budgets are not certified by the
original paper. The tail-decay and finite-correction calibration remains
a model calculation, not a proved exact Yukawa solution.

Equation (72) literally uses a plus-sign linear tail parameter, whereas (60)
uses the minus-sign neutral reciprocal length. The formalization retains
both and proves that global matching requires opposite parameter signs.
It neither declares an author-approved erratum nor silently identifies the
two nonzero parameters. A local approximation would require its own domain.

A strictly error-separated inverse-length gap, normalized actual singlet
solutions, and an explicit uniqueness input exclude identical nuclear
potentials. The response scale is tied to the reciprocal actual proton
potential range. A three-percent pointwise potential bound additionally
requires common range and shape and the independently cited depth
calculation. Unestablished common range/shape is not negated common
range/shape. The exponential/Gaussian extension is a separate author-
expectation route using the original uncorrected bracket; actual model
calibration remains conditional. Reported rounded values are not exact
physical scattering lengths.

The threshold route has no finite-energy range or empirical-fit predecessor.
It keeps actual scattering realizations for one nuclear potential and the
kinematics k=1/(D*eta). A finite source intercept, imported g-limit, and their
noncancellation are additional inputs to suppression of the nuclear
partial-wave strength. A small penetration factor alone does not imply
suppression; no conclusion about the total Coulomb-plus-nuclear cross section
is asserted. The resonant diagnostic tests this implication for on-shell
phase data, not a solved fixed-potential model. Six independent boundaries
also distinguish f from f/D, retain additive g, reject individual finite
origin derivatives, and separate both approximation errors from exactness.

### Finite Empirical Fit

`CoulombEmpiricalFit.Data` computes every plotted value from the measured
phase using the actual dimensionless function in equation (51). Its energy
and momentum functions are exactly the selected paper framework functions.
Positive-domain calibration uses equation (4),
`E_lab=2*hbar^2*k^2/M`, with nucleon mass M. It is not relative kinetic energy.

The fitted line `L(E)=A+B*E` is distinct from the measured source function.
Calibration and held-out validation are finite, disjoint point sets with
physical phase and uncertainty data. Validation is nonempty and calibration
has two distinct laboratory energies. The empirical input controls residuals
only on those selected points. It neither certifies every historical dataset
nor implies a continuum bound, statistical independence, or exact linearity
of the physical phase function.

Lean derives `alpha_hat=-A/D` and `r_hat=4*hbar^2*B/(D*M)` in the fitted
effective-range formula. The reported five-percent slope accuracy propagates
through this positive conversion. A separate rounding allowance controls
the reported value; the fit estimate is never equated to the exact
integral-defined range. No historical error bar is independently recomputed.

Wilson's selected higher-energy residual is within its error, while
Dearnley's is positive beyond its error and exceeds the positive square-well
expectation. Both selected energies lie above every low-energy sample.
The source's approximate fourfold ratio is not newly numerically certified.
Potential-direction and P-wave tensor interpretation stay separate from
residual algebra, and the discrepancy remains unexplained.

The charge readout now uses this same affine fitted intercept directly.
Its bound against the true zero-energy intercept is an independent input;
the finite fit does not establish threshold extrapolation accuracy.

Five physical fidelity cases replace the old curvature and energy-residual
flags. Actual phase/source curves with unitary relative S matrices show:
finite agreement can miss an intervening low energy; a controlled positive-
energy interval fit permits either actual curvature sign; higher-energy
agreement need not follow; and the relative-energy slope conversion differs
from the laboratory one. The continuous control window excludes zero. These
are constructed on-shell diagnostics, not fixed-potential realizations or
published experimental data.

The source graph keeps each later route's physical setup local to that route:
the low-energy approximation does not hide the exact neutral comparison, the
observable cross-section route does not hide the established phase law, the
triplet extraction does not hide the established effective-range law, the
proton fit does not hide the Coulomb law, and the charge comparison does not
hide the proton or singlet results. Those predecessor conclusions are explicit
dependencies. In semantic coverage, route certificates establish only that
those dependencies are available; each nontrivial step recovers its selected
predecessor output and local contracts from its own `ClaimsHold` premise map
before applying the paper-local theorem through one premise-aware helper. The
complete scoped result likewise recovers twelve physical outputs and the
deferred scope from the assembly step's declared premises rather than
replaying certificate outputs or accepting them again as free premises.

Checked route guards pin that graph exactly, including direct predecessors,
transitive dependency closure, and declared public outputs. They require
every local setup or evidence step to remain free of predecessor outputs,
treat every implication-valued calculation and interpretation as an
independent source contract, require each result step to apply the selected
setup, inherited predecessor output, and contracts, and require the complete
route to consume all twelve physical branches, including the weighted and
estimated readouts nested inside the charge result. Coverage policy additionally
rejects certificate-output extraction, implicit premise helpers, and
premise-ignoring step helpers. The singlet guard also
prevents the p. 41 data limitation, approximate force equality, and borrowed
effective range from collapsing into one unsupported premise.

The stronger source-sensitive bound-state composition requires two separately
realized histories: the comparison-identity/interior-replacement reduction,
including its higher-order, curvature, and shape controls, and the distinct
ground-state/empirical extraction. Neither proof is silently reconstructed
from the other. Its third joining witness retains Bethe's printed neutral
radial formulas, deuteron ground-state specialization, binding/free-proton/
parahydrogen inputs, separately controlled bound-state relation, and
qualified triplet estimate. Its shared extraction and scattering energies
remain distinct, the tensor-force extension remains deferred, and neither a
singlet range nor a unique nuclear-potential shape is inferred.

## Logical Cautions

- The comparison identity is exact; the energy-independent effective range
  is obtained through a controlled low-energy approximation.
- A straight line in the effective-range plot determines two low-energy
  parameters, not the detailed shape of the nuclear potential.
- The small shape coefficient supports the approximation in the declared
  energy regime; it does not prove convergence at arbitrary energy.
- The two-parameter phase law does not by itself supply an observable cross
  section, and the unitarity bound does not license the same low-order
  cross-section truncation at its maximum.
- `NeutralWaveNumberAndPhaseShiftReadoutAt` identifies the selected
  cross-section `k^2` with the same physical wave number squared, requires a
  nonzero phase-shift sine, and reads the phase function as that same-energy
  `k cot(delta)` without transporting facts from a distinct energy index.
- `EquationSeventeenCrossSectionFormulaAt` retains the selected observable as
  `4 pi / (k^2 + (k cot delta)^2)`; Lean derives
  `EquationSeventeenSineSquaredCrossSectionFormulaAt`, namely
  `4 pi sin(delta)^2 / k^2`, from the actual wave/phase readout and
  trigonometric identity. The established result and source atom retain both
  printed formulas together.
- `named_neutral_cross_section_does_not_supply_equation_seventeen_formula`
  keeps a named cross-section calculation from standing in for the displayed
  value relation.
- The source-selected scattering domain has strictly positive `k^2`; the
  equation then proves a positive observable below `4 pi / k^2`, and the
  separately retained zero phase proves equality at the permitted maximum.
  Saturation holds if and only if the phase function vanishes, equivalently
  `cos(delta) = 0` for the selected physical phase shift, and every nonzero
  phase strictly suppresses the cross section below that maximum.
- An exactly satisfied equation (17) at `k^2 = 0` does not define a physical
  positive cross section; a positive-domain solution with nonzero phase does
  not saturate the unitarity bound.
- Independent positive-domain denominator-formula countermodels show that
  the sine-squared form does not follow when either the purported `k^2` is
  not the physical wave-number square or the named phase function is not
  the actual same-energy `k cot(delta)`.
- The curvature diagnostic is directional but conditional: upward curvature
  would favor a concentrated potential and downward curvature a long-tailed
  potential. Bethe says the present deviations are not significant, so the
  diagnostic does not select an observed tail type.
- Accuracy of the scattering law at the selected positive energy does not by
  itself control the distinct bound-state relation at the deuteron energy.
- Equation (19)'s first equality is exact in the selected bound-state setup;
  the later `rho(0,-epsilon) approx r0` replacement is not silently promoted
  to an exact equality. A checked theorem exposes the effective-range form
  only after receiving that replacement as an explicit hypothesis.
- The singlet-range limitation is not a consequence of the triplet
  bound-state extraction. The later charge comparison consumes that separate
  qualification without importing the deuteron calculation.
- Approximate singlet-force equality does not itself supply the separate
  borrowing of the proton-proton effective range for neutron-proton singlet
  scattering.
- The low-energy proton-proton fit does not explain the reported
  higher-energy discrepancy, even after its direction, square-well excess,
  and failed tensor-force explanation are retained.
- The proton-proton versus neutron-proton comparison avoids explicit
  potential reconstruction but still uses controlled wavefunction and
  finite-range approximations.
- A small force difference is compatible with approximate charge
  independence; it is not exact charge independence.
- Equality of intrinsic range and potential shape is assumed in part of the
  comparison and is explicitly not established experimentally.

## Acceptance Criteria

- Every main route terminates in a substantive Lean theorem.
- Exact identities, approximations, empirical inputs, and interpretations
  are separate proposition-valued premises.
- Every source-map atom has a paper-local semantic interpretation.
- Every named route has a checked semantic realization theorem.
- The cross-section, higher-order accuracy, and triplet-extraction routes are
  sibling descendants of the neutral effective-range reduction.
- Downstream setup steps are route-local, while every inherited physical
  conclusion is recovered from the exact declared premise list of the step
  that consumes it.
- Semantic coverage reconstructs the neutral, effective-range, cross-section,
  accuracy, triplet, singlet, Coulomb, proton, and charge outputs from
  `ClaimsHold` premises before assembling the complete scoped result; route
  certificates are used only for dependency availability.
- Exhaustive semantic coverage starts from the twenty-five paper-local setup,
  calculation, interpretation, empirical, and deferred-scope inputs, builds
  the ten route certificates in source order, and accepts no completed route
  certificate as a hypothesis.
- The shared reduction retains its complete technical route and transfers
  every shared claim through Bethe's explicit theory/world interpretation.
- The raw comparison/ground-state/data route realizes the typed
  source-sensitive shared extraction explanation without consuming a terminal
  shared extraction or evidence endpoint.
- `EstablishedNeutralEffectiveRangeLaw` retains only the checked neutral
  comparison, low-energy setup, controlled replacement, phase law, and
  identification output. `EstablishedAccuracyAndShapeScope` retains its
  parent law and direct expansion, accuracy, curvature, and unresolved-shape
  outputs; neither terminal result stores implication-valued calculation or
  interpretation contracts.
- `accuracy_scope_retains_sign_sensitive_but_unresolved_curvature` exposes
  the upward/concentrated and downward/long-tailed diagnostics together with
  the non-significance of the observed deviation. Actual phase-curve
  countermodels separately show that a low-energy fit does not select the
  sign of its curvature; these curves do not reconstruct potential tails.
- The named Bethe reduction model has an exact semantic-retention certificate,
  and all thirteen shared claims, including the partial two-parameter endpoint,
  are realized for that same model.
- Bethe's established neutral route projects to the direct nonvacuous
  reduction proposition; the finite framework audit makes all five selected
  indices and eleven relation families route-active independently of exact
  model equality.
- The shared established reduction is definitionally exact selected semantics
  together with the direct nonvacuous reduction proposition.
- Reduction-model grounding is independently constructible from Bethe's
  paper-local S-wave, finite-range, selected-low-energy setup and physical
  representation inputs. A false setup cannot ground an exactly selected
  model, while a separate checked model has complete setup and grounding with
  the controlled-reference output and reduction route false.
- The grounded bound-state extraction exposes a named theory/world transfer
  certificate for all twelve retained extraction claims.
- The established bound-state extraction is definitionally exact child
  selection together with the direct nonvacuous composed result.
- Bound-state-model grounding is independently constructible from the
  established parent two-parameter law and Bethe's selected deuteron,
  deferred-tensor-force, and data setup. A
  false parent setup cannot ground the child, while a checked converse model
  has the complete parent/bound-state/data setup and grounding with the
  relation calculation and extraction route false.
- Bethe's extraction context owns the bound-state energy, experiment, and
  extracted parameter; its unique named model retains those selections, the
  exact parent reduction, and all eight extraction-specific relation families
  before the child route applies.
- Bethe's triplet inputs project to the direct nonvacuous extraction
  proposition, whose composed audit makes all thirteen order-`k^2` parent
  components and all eleven extraction-specific components route-active.
- `EstablishedTripletExtraction` retains a separately supplied
  `tripletBoundStateRelationControlledAt` proposition at the deuteron energy;
  its calculated companion is the explicit equation-(19) equality rather
  than an opaque relation label. Policy rejects the former substitution by
  `effectiveRangeApproximationAccurateAt` at the positive scattering energy.
- A value-level countermodel keeps positive binding momentum and negative
  bound energy while violating equation (19), so bound-state vocabulary alone
  cannot manufacture the calculated scattering-length/range relation.
- `EstablishedTripletExtraction` retains the terminal relation, control,
  extracted range, and qualified-estimate outputs. A checked reconstruction
  theorem recovers the paired calculation contracts, and the shared child
  adapter replays them from the embedded parent two-parameter law, selected
  bound state, uncoupled S-wave scope, relation control, and empirical inputs.
- The singlet-data limitation, approximate force-equality premise, and
  borrowed-range step form an independent source-mapped route. The
  charge-comparison route consumes that assessment but does not depend on the
  triplet-extraction route.
- Exact route-graph, local-setup, inherited-step, singlet-borrowing, and
  premise-consumption guards preserve both neutral and charged trunks.
- Countermodels separate exact identities from approximations, low-energy
  phase laws from observable cross sections, unitarity from truncation
  control, low-energy fits and cross-channel compatibility from shape
  determination, detailed diagnostics from explanation, and approximate from
  exact charge independence; declared theory/world claims do not reconstruct
  the calculation route.
- The paper-local fidelity countermodels retain physical domains
  and source-shaped numerical distinctions: equation (17)'s positive
  denominator, physical wave square, phase-shift sine and cosine,
  equation (19)'s bound-energy range term, comparison and replacement values,
  actual phase curves and curvature, finite measured samples, calibrated
  laboratory energies and computed low/high-energy residuals,
  proton/singlet and borrowed-range data, unitarity and truncation values,
  tensor-opposed high-energy deviation, actual square/Gaussian potential
  profiles, weighted versus unweighted integrals, inverse-readout conditioning,
  truncation residuals, strict calibration margins, and the original
  uncorrected shape bracket. No constant proposition, enum truth table, or assumed
  countermodel conclusion is used.
- The raw bound-energy comparison retains gamma>0, k^2=-gamma^2, and the
  zero-energy phase value. Differentiating the actual exp(-gamma*r)
  comparison gives its origin slope; the imported overlap identity then
  derives equation (19), instead of supplying that equality as an output.
  Its range-replacement residual is gamma^2*(rho-r0)/2. The decaying
  normalized comparison is explicitly not a regular interior wave.
- Source, policy, build, formal-logic, and axiom audits pass.

## Non-Goals

- proving the radial Schrodinger identities or evaluating their integrals;
- reconstructing the experimental phase-shift analyses;
- deriving numerical error bars inside Lean;
- proving a microscopic nuclear potential;
- importing later effective field theory power counting;
- completing the tensor-force and deuteron photoeffect work deferred by the
  paper.
