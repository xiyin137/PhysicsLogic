# Kaplan-Savage-Wise 1998

## Current Semantic Assessment

The singlet explicit-pion route now derives its with/without counterterm
verdict from the printed-equation-(15) coefficient calculation (author-TeX
label 17). It no longer imports
those two scale-invariance verdicts as separate clauses. The source-readable
`PionAmplitudeJet` specification has M, gA, f and four real functions c,s,r,d:
under common soft scaling, C0=c/Q+s, C2=r/Q^2 and D2=d/Q^2. The coefficient
of Q^0 contains the first C0 correction as well as all five displayed graphs.
The original nominal diagrams and beta definitions have moved unchanged to
`PionDiagrams.lean`; their public names and regular p=0 domain are preserved.

`retained_rg_cancellation_requires_the_mass_insertion` proves that both
retained coefficients agree across a connected open positive scale
domain, whereas dropping only the mass insertion gives different first-order
predictions near a scale with nonzero axial and leading contact coupling.
The graded equations are connected to the canonical printed beta functions
by exact soft-scaling identities. They are not imposed simultaneously as
exact equations for a nominal C0=c+s. Graphs II/III require p>0 here.

At p>0 the real coupling data already force the dressed denominator to be
nonzero. That extra premise has been removed from the retained core and its
phase result. `admissible_on_iff_regular_domain` recovers the entire former
domain contract, so this is a derived restriction, not a weakened model.
The separate IV/V domain still permits p=0 and retains its pole exclusion;
the boundary diagnostic exhibits both a regular threshold and a threshold
pole. No independent physical assumption is claimed eliminated.

The production adapter identifies coefficients 0 and 1 with that same jet,
fixes the singlet channel and physical constants, and requires its scale
samples to cover the real domain. Both the main theorem and certified source
step use the checked deduction. Loop-formula identification, the chiral
mass-operator interpretation, power-counting assignments, omitted-term
control and full-amplitude invariance remain external. This is a correction
of the prior assumption boundary, not equivalence to arbitrary old verdicts.

The scale domain is now `Set.range subtractionScaleValueAt`, with its
openness and connectedness still explicit. The separately quantified real
set, its two coverage clauses and the real witness's membership clause are
removed; the interacting witness is an actual abstract scale. The exact
`pion_coefficient_calculation_iff_explicit_scale_coverage` equivalence
recovers the complete former contract, including all four coefficient
readouts. The source deduction uses the image directly. A checked finite-image
rejection makes its continuum scope explicit: a finite sample cannot meet
this contract. This is not a proof that finitely many predictions can never
disagree, nor a new continuum assumption attributed to the paper. No scale
indexing, admissible model, or physical interpretation has been discarded.
One redundant set choice and its representation obligations disappear, not
an established number of independent physical assumptions.

The broader explicit-pion route no longer imports a separate
`not suppressedRelativeTo` verdict. Its revised same-order conclusion retains
the two assigned order labels but now requires an actual nonzero first
coefficient difference between keeping and omitting graph V at some represented
scale. `pion_coefficient_calculation_exposes_a_nonzero_mass_insertion` derives
that witness from the existing coefficient/RG calculation, and both the main
endpoint and certified source step use it. The tested Weinberg-counting claim
now means that graph V can be omitted through the first correction at every
represented scale with the other inputs fixed; the witness refutes it.
This repairs an unconstrained relation, not an equivalence with arbitrary old
suppression flags. The order-label interpretations are still imported, and
this is neither a numerical lower bound at every scale nor a statement about
every implementation of Weinberg counting. The existing interacting jet has
D2=0 and identical with/without coefficients at mu=1, while a positive scale
with different coefficients is derived. The fixed-mass absorption into s
remains a distinct, allowed reparametrization, not the omission being rejected.

The relative-order countermodel now uses this same interacting jet. Its
leading and first coefficients are scale independent with graph V and the
first coefficient is scale dependent without it. At m=p=1, mu=2 the leading
coefficient and the insertion difference are both nonzero. Nevertheless,
the norm of the insertion divided by the reconstructed leading term A_-1/Q
tends to zero as Q tends to zero from above. This compares a necessary Q^0
term with the Q^-1 leading contact amplitude, not with Q^0 pion exchange.
The exact result and fidelity-matrix fixtures retain this ratio and reject
removing its relative Q factor: the unscaled ratio is a nonzero constant.
The former five-field residual/order record, two predicates and selected-data
definition are removed, four declarations in total. No new physical record or
predicate replaces them. This repairs an insufficient scalar diagnostic; it
is not equivalence to arbitrary old assigned residuals or an independent
assumption count. The limit concerns reconstructed retained grades, not a
full-EFT chiral-limit validity theorem, empirical fit or remainder bound.

The same model derives the reality of the local first phase increment and
the exact fixed-mass reparametrization difference
`-shift*(m^2-m0^2)/D^2`. Other parameters and the finite PDS convention are
fixed; this does not make D2 scheme independent. A nonzero unitary-limit
model realizes the whole scale-cancellation/counterterm argument on every
positive scale. It is not a nuclear fit or a full nominal RG trajectory.
The dedicated `PionCounterterm.html` review exposes the compact argument and
the larger 78-field adapter separately. No human approval is recorded, and
no reduction in independent semantic choices is inferred from field counts.

The review's primary argument now includes the coefficient readout, not
only the formula calculation. `PionCoefficientData` has nine fields: four
physical constants, scale and momentum maps, the selected momentum family,
and the with/without retained coefficient pairs (A_{-1}, A_0). The paper constructs these from
existing fields. `ReadoutAt`, `CalibratedAt`, `CalculationAt` and `CalculationFamily` are
the authoritative bodies; the old paper names delegate to them while
retaining the singlet-channel equality. Both complete contracts and the
counterterm endpoint have a kernel-checked exact bridge. The existing
whole-jet and explicit-scale-coverage equivalences remain valid unchanged.

The actual production counterterm and nonzero-insertion deductions now use
this interface. Equality of its projected data preserves the full singlet
pointwise contract, common-family contract and counterterm conclusion even
when the rest of the adapter changes. This is a sufficient dependency
footprint, not a minimal independent basis. The interface no longer stores
arbitrary coefficients of higher orders. Its equality criterion thus does
not require those irrelevant tails to agree: a checked record-update test
changes every coefficient above n=1 and preserves the complete pointwise
contract, common-family contract and counterterm conclusion. The original
paper's all-order amplitude data and its literal coefficient contracts are
unchanged. This removes unused data from the review interface, not physical
assumptions or declarations from the whole paper. The nine fields are not new
independent choices; nor are the original adapter's 78 fields removed or
silently approved. An interacting reference-value model realizes the family
on positive scales with selected 0<p<=1. It permits arbitrary higher-order
extensions, including a coefficient varying with scale. These coefficients
are a logical control, not a nuclear fit.
Graph identification, the coefficient interpretation, selected-momentum
validity, and the broader route's separate physical inputs remain external.
Human manageability and semantic approval have not been established.

The same argument now has an explicit scattering interpretation. One
canonical readout sends (A_{-1}, A_0) to (S0, delta1), with
S0=1+i*M*p*A_{-1}/(2*pi) and delta1=M*p*A_0/(4*pi*S0). The existing
`firstPhaseIncrement` is derived from that readout; its former literal
formula is unchanged. A checked equivalence preserves the coefficient
counterterm requirement whenever M,p and the leading S-matrices are
nonzero. For the actual calculation, positivity and elastic unit modulus
derive these restrictions. Both local phase increments are real. With
graph V the complete readout is scale independent; without it S0 remains
constant while delta1 varies. The interacting family realizes this result.

This adds no phase data or physical assumption. It makes an existing
observable normalization explicit and connects it to the coefficient
argument, not a reduction in the number of independent assumptions.
Zero-M, zero-p and zero-S0 algebraic controls show the inverse readout's
boundaries. They are not threshold evaluations of the printed pion graphs.
No global phase branch, exact unitarity of the truncated full amplitude,
empirical fit or truncation-error estimate is claimed. The physical source
interpretation and human semantic review remain external obligations.

The primary review result now uses `CalibratedAt` and an explicit pair of
distinct physical scale values. Direct substitution of the calibrated
couplings proves retained-coefficient invariance at every positive regular
scale, without a topological assumption about the sampled image. Omitting
graph V gives the exact change
`A0_without(mu)-A0_without(reference) = pionLogPrefactor(reference)*log(mu/reference)`.
For nonzero gA and c, equality of the omitted predictions at two positive
regular scales is equivalent to equality of those scale values. Hence the
calibrated counterterm requirement is equivalent to the presence of two
distinct sampled scale values, not merely two different labels.

The complete scattering consequence uses that weaker premise. The original
`CalculationAt` is now calibration plus its original open/connected clauses;
a kernel-checked equivalence recovers its entire former existential body.
The production source deduction uses the calibrated result. An interacting
Bool-indexed model at scales 1 and 2 satisfies the new premise and conclusion
but not the old connected-domain contract. A second model maps both labels
to scale 1: calibration holds, but the sample cannot detect scale dependence.
No coupling-pole or positivity restriction has been dropped. These results
do not infer one common calibration from arbitrary differential solutions on
disconnected components; the original reconstruction equivalence still
requires its domain hypotheses. Two topology premises have been replaced in
the calibrated deduction by the necessary-and-sufficient separation test.
This is not a reduction in the independent assumptions of the entire paper,
and the rest of the adapter and its unreviewed physical inputs remain visible.

The same amplitude now explicitly distinguishes deleting graph V from
absorbing it at a fixed mass. Setting d=0 and replacing s by s+d*m0^2
preserves both retained predictions at m=m0. The resulting contact runs with
the additional m0^2*B/mu source, where B is the existing inhomogeneous D2 beta
term. Thus this does not eliminate mass-dependent running. At fixed dressing,
momentum and scale, no one mass-independent shift a+b*p^2 cancels the actual
logarithmic coefficient at two distinct positive masses when gA and c are
nonzero. The literal fixture includes a single-mass match, a zero-axial
exception, and an interacting scale-independent absorbed model. No new
physical definition or record was introduced by those three results.

The subsequent fit-route repair removes the two freely assignable
combination/non-identifiability verdict fields and uses one concrete
`singletFitJet` model instead. Its M,gA,f are constructed from the existing
framework constants; only c,s,r,d remain separately selected real-scale
functions. `SingletFitCoefficientReadbackAt` explicitly calibrates the
reported C0=c+s, C2=r, D2=d at one scale, fixes the
singlet and positive m,p,mu domain, and identifies the two retained
coefficients on every represented positive momentum. It does not identify
the nominal and graded RG trajectories or assert physical accuracy at every
momentum. The exact coefficient characterization says equality is equivalent
to equality of s+d*m^2 when c,r,M,gA,f are fixed. Lean constructs distinct
numerical C0,D2 values giving the same retained readout curve; the complete
fit theorem and its certified source route no longer accept a separate
`C0D2CombinationInterpretation` premise. The source graph keeps the authors'
interpretive step, now realized by this derived conditional theorem.

The initial verdict repair changed the raw constructor count from 73 to 72
while adding a seven-component jet datum. The subsequent constant
consolidation replaces that datum by its four contact functions, moving the
top-level count from 72 to 75 at that stage while eliminating three duplicated constants.
`singlet_fit_jet_eq_iff_calibrated_data` proves equality of the entire old
and constructed jets exactly when M,gA,f match and all four selected functions
agree. Thus every property of a calibrated old model is preserved, not just
one amplitude sample. The complete former readback is recovered; its three
constant-equality clauses are now definitional consequences. No change is
made to Fit/real-scale indexing, and nominal and graded flows are not equated.
These are storage counts, not independent semantic-choice counts; the
physical interpretation of the shared constants remains an obligation.
What has also been removed is the ability to assign the two verdicts
independently of the prediction formula. Physical readback, empirical fit
quality and omitted-term control remain obligations. A concrete interacting
readback and rejected C0-only/D2 miscalibrations are checked.

The older scalar-only countermodel has now been removed: its five-field
record, three named predicates and selected data record no longer add a
parallel specification. The existing boundary theorem and fidelity matrix
instead use the actual interacting amplitude. In chosen numerical units,
M=4*pi, gA=f=1, m=mu=1, c=-1 and r=0, the pairs (s,d)=(-1/2,1) and
(-3/2,2) give identical leading and first coefficients at every positive p,
while their reported (C0,D2) pairs are (-3/2,1) and (-5/2,2). Both models
have positive M,f and nonzero axial coupling; the first reported contacts
are nonzero. The test rejects equal predictions without the compensating s
shift or at m=2. These are local parameter comparisons, not RG trajectories
or nuclear data. This removes five meaning-bearing declarations and five
record fields, not five independent physical assumptions. The old arbitrary
scalar contexts are not claimed equivalent to the amplitude model.

Agreement through a formal amplitude index is now derived from the existing
coefficient map: every coefficient up to that index must agree. This removes
the independent `amplitudesAgreeThrough` relation (73 to 72 stored fields).
Index zero denotes p^-1 and index one p^0. Both with-counterterm and
without-counterterm families use this same comparison. The previous RG-only
interpretation premise is now a theorem and is removed from the cancellation
input; the full former contract is recovered under the generated comparison.
An arbitrary former relation is not claimed equivalent.

The counterterm condition has an explicit checked characterization: all
retained coefficients agree across all scale pairs with D2, while some pair
has a retained coefficient mismatch without D2. The diagnostic preserves
higher-order scale dependence with D2. Coefficient extraction and the diagram
calculation remain physical inputs; this is no remainder bound or semantic
approval.

The subsequent printed-equation-(15) repair replaces the arbitrary logarithmic
formula family with the printed two-loop pion expression. It adds the pion
mass and a nominal mass-insertion readout, bringing the current field count
to 73. Both graph readouts are complex values; they are not identified with
formal coefficients. Running couplings can contain higher-order effects,
so that identification would overstate the source's computed-order claim.

The common dressing, resummed leading amplitude, arctangent, logarithm,
finite PDS constant, and negative D2*m_pi^2 insertion are explicit. The
domain requires positive M, f, m_pi and mu, nonnegative p and a nonzero
dressed denominator. It admits finite threshold points and does not evaluate
the chiral or zero-scale limits. The source contract identifies both nominal
graph values on that domain and still supplies their physical interpretation.
Lean checks that the explicit log prefactor is m_pi^2/D^2 times the
inhomogeneous D2 beta term, and that the corresponding D2 shift cancels a log
shift at fixed C0 dressing. The source route connects these formulas with
the actual weighted D2 derivative. This is not a proof of the full RG
cancellation: the other graphs, running dressing, chiral identification and
formal truncation interpretation remain separate obligations.

The larger adapter now gives scale comparison the same fixed-window meaning
used in the quantitative argument. The freely assignable
`scaleComparableToMomentum` field is replaced by one real
`pionlessScaleComparisonFactor`. The derived predicate requires c>=1,
p>0 and p/c<=mu<=c*p, with that same c for every selected pair. A checked
characterization gives 1/c<=mu/p<=c. It excludes minimal subtraction and
zero momentum, but does not exclude the contact pole or supply coupling
orders, nuclear applicability, or an omitted-term bound. This is an explicit
finite-window interpretation of the source's mu~p prescription, not an
equivalence to the former arbitrary predicate or a derivation of asymptotic
power counting. The field count stays 80; the change constrains meaning,
not a claimed count of independent assumptions.

The existing effective-range fixture now checks both window boundaries,
rejects zero, negative and out-of-window selections, and proves that no fixed
finite factor can make mu=1 comparable to every p>0. A generic adapter
client uses this actual predicate in the complete controlled-window theorem
to obtain a small dressed correction and a lower bound on every finite raw
loop error. The previously required order interpretation and source graph
calculation remain separate. No human semantic approval is inferred.

The full paper adapter now removes the independently selected effective-range
remainder. It is computed as K(p)-[-1/a+(r0/2)p^2], reducing the framework from
81 to 80 stored fields. This is one removed function choice, not a claim about
the number of independent physical assumptions.

The audit also found that `effectiveRangeDataMatched` previously asserted only
an identity with that free remainder. It did not identify a or r0. It now
requires finite nonzero a, a realized positive-threshold momentum family, and a uniform local
coefficient condition: for every tolerance e>0, a radius d>0 controls
|(K(p)+1/a)/q(p)^2-r0/2|<e at every physical label p with 0<q(p)<d. The radius
is selected before p. This is a correction of the old weaker meaning, not
an equivalence to identity-only matching or one selected sampling curve.
It concerns the model's observable function, not inference of exact
coefficients from finitely many experimental records.

`effective_range_matching_iff_uniform_remainder` proves exact equivalence to
uniform smallness of any residual that reconstructs K on the physical domain.
It makes no off-domain equality assertion. The same input now derives the
coefficient limit and sampled little-o residual consumed by the existing
complete RG/amplitude routes. The contact-calibration predicate no longer
duplicates the residual limit. The earlier standalone five-field argument
is unchanged.

`CheckKSWEffectiveRangeMatching.lean` checks a nonzero quartic residual with
finite a=-1000 and r0=1 through the actual running-coupling conclusion. It
also rejects a wrong effective range and two inconsistent physical momentum
labels, even when one selected curve has the desired coefficients. An
arbitrary value at exactly zero remains allowed. Zero a is rejected rather
than conflated with the separate inverse-length model's unitary limit. No quartic bound,
analyticity, finite-prediction-momentum accuracy, full physical remainder
control, or human semantic approval follows from the new definition.

The review entry point is now
`PionlessRGFlow.observable_matching_realizes_a_controlled_resummation_window`.
It connects the complete first-order value argument to one nonempty, jointly
controlled regime, rather than leaving loop failure and correction suppression
as unrelated conditional conclusions. Fix c>=1, rho>0 and 0<epsilon<1 with
rho^2+2*c*rho<=1. If |Lambda*r0/2|<=B and
|alpha|*(B+1)<rho*epsilon*Lambda, the open interval
|alpha|/rho<p<epsilon*Lambda/(B+1) is nonempty. At every momentum in it and
every p/c<=mu<=c*p, the scale is nonpole and the local leading/one-insertion
equations have a unique numerical solution. Its correction is smaller than
epsilon times the leading term, while every finite raw leading-loop sum
has error at least the leading term's norm. Running, actual beta derivatives,
both amplitudes, leading and linearized unitarity, and the exact quadratic
optical defect remain outputs from the same calibration.

The quantitative window is a sufficient deduction here, not a source error
bar or a physical remainder bound. The eleven outer hypotheses expose the
calibration, range-size premise and chosen dimensionless regime; they are not
a declaration of eleven independent semantic choices. The statement uses
only the existing five-field running structure and explicit mathematical
expressions. No production physical definition or field was added. The
unique numerical solution does not identify a nuclear amplitude with the
imported PDS calculation. The generic treatment adapter's assigned orders and
the source's higher-contact naturalness remain separate obligations.

`tests/semantic_review/CheckKSWControlledWindow.lean` checks the full literal
contract, the exact interval-feasibility equivalence, and finite a=-1000,
r0=Lambda=1 in chosen units. With c=2, rho=1/8 and epsilon=1/10 it consumes
the complete result over 1/125<p<1/15 and every p/2<=mu<=2*p, not only one
selected point or infinite scattering length. The same sufficient interval
can be empty when the range-size bound is large. That diagnostic is not a
claim that every possible EFT treatment then fails. For fixed finite a the
enhanced window does not reach zero momentum; alpha=0 remains allowed.
Another matched negative-a diagnostic keeps the momentum window but takes
mu far above p: the leading tree's error is then smaller than the resummed
term. Thus dropping the upper comparable-scale boundary really invalidates
the stated raw-loop obstruction; it is not a decorative premise.

The earlier standalone value theorem is preserved with its exact signature:
`PionlessRGFlow.observable_matching_controls_the_complete_first_order_argument`.
It connects one scale-independent observable germ at every nonpole subtraction
scale to the actual running contacts and beta derivatives, then uses those same
contacts in the imported zero/one-insertion equations. Its conclusion retains
the two amplitudes, relative correction bound, strict smallness condition,
leading elastic unitarity, linearized optical theorem, exact quadratic optical
defect, every finite leading-loop error, and conditional two-sided contact
bounds. The statement uses only the existing five-field running structure and
explicit mathematical expressions. The normalized contact germ is now
literally `-1/(K(q)+mu)`: no independent contact function or separate
inverse-amplitude premise remains. The observable limit and nonpole scale
derive its eventual nonzero denominator. That standalone signature has six outer
hypotheses rather than seven; every conclusion is unchanged. The exact
`inverse_amplitude_contact_coefficients_iff_germ` equivalence preserves the
former coefficient/identity presentation at each scale. The literal former
complete contract still derives every output from its original inputs;
that standalone theorem deliberately changed signature at the consolidation. This removes one
redundant function choice and relation, not an independent physical calibration
or calculation obligation. No new definitions or physical premises were
introduced. The established
`observable_family_controls_running_and_resummed_terms` export is now a
consequence of this theorem with exactly its former signature and outputs.

The source/code assessment is that this captures the complete conditional
first-order value argument, not the complete paper or its higher-contact
treatment interpretation. Signs, mass normalization, the factor r0/2, the
nonpole domain and the distinction between exact leading unitarity and
first-order unitarity agree with author TeX labels 8, 9, 11 and 14. The
threshold variable is distinct from the prediction momentum. Each scale may
have its own threshold neighborhood; analyticity and a uniform neighborhood
are not assumed. A common phase family and the derived amplitude formulas
account for scale independence without importing full-amplitude invariance.
Pionless nonrelativistic singlet-channel applicability and the interaction
calculations remain interpretation/calculation obligations. Neither a small
first correction nor its optical defect controls unknown physical terms.
This connection introduces no new meaning-bearing definition; it is not a
demonstrated reduction in the number of independent physics choices. Human
approval remains absent and the complete library review burden unestablished.

### One Graded Scattering Equation, Not Two Chosen Treatment Rules

`EquationThirteenAt` now requires the grade-zero and grade-one coefficients
of `F + V*L*F + V` to vanish, with `L=mu+i*p`, `V=g0+h*X` and
`F=f0+f1*X`. Here `h=g1*p^2`, and X is formal derivative grade.
`equation_thirteen_iff_local_interaction_equations` exactly preserves the
former two-equation specification, including positive mass and zero momentum.
The existing closed-amplitude, nonpole, optical and source-route deductions
continue through that equivalence. No physical data field was added.

`graded_scattering_equation_iff_first_two_terms` derives the two equations
for arbitrary formal interaction and amplitude series. The source-specific
`equation_thirteen_iff_graded_scattering_equation` permits arbitrary
X^2 higher tails without changing any retained equation. Thus higher terms
are not silently assumed zero. This is coefficient extraction, not evaluation
of an infinite series or control of the physical remainder at X=1.

`graded_chain_is_actual_amplitude_monomial` proves that composing the actual
graded vertices and the PDS loop produces the existing numerical chain
amplitude times X^(sum of derivative indices). The literal fixture checks
that higher-derivative chains have no coefficient through grade one. Combined
with the existing exact chain-sector characterization, the retained forms
are all C0 chains and one C2 insertion with arbitrary C0 dressing. The
finite-jet matching bounds supply the conservative p/cutoff interpretation;
this algebra does not turn an upper bound into an exact nonzero order.

The larger treatment-label route's assigned-exponent interpretation is still
an explicit unresolved boundary. This change consolidates the source's
local scattering relation; it does not establish nuclear applicability,
generic higher-contact orders, numerical convergence, a physical remainder
estimate, fewer independent semantic choices, or a manageable complete
human review scope. Human semantic approval remains absent.

### Generated Treatment Context, With Numerical Suppression

`ContactChains.matching_and_local_equations_control_the_pionless_expansion`
remains the numerical proof core for the complete existing finite-jet
argument at mu=p. Its exact signature and every conclusion are preserved:
actual chain bounds, every finite-loop error, complete retained-sector
selection, both amplitudes, the relative/strict correction bounds and
quadratic residual. Its proof does not depend on the shared treatment context.
`matching_derives_first_order_treatment_and_amplitudes` is a corollary adding
that context's API conclusions, with no new premises.

The additional conclusion uses `firstOrderCountingContext`, a generated
six-field realization of the shared power-counting API, now explicitly
parameterized by the last supplied coefficient index N. It does not request
arbitrary treatment predicates, an interpretation certificate or assigned
contact/loop exponents. Required chains contain only indices n<=N. Retention
is membership in such a nonempty chain through derivative grade one.
Resummation is unbounded required insertion count; perturbativity is a uniform
finite insertion bound within this supplied jet. The checked characterization
reduces retention through order zero to n<=N and n<=1, resummation to n=0,
and perturbativity to n!=0 and n<=N. Nonvacuous numerical soundness is
equivalent to N>=1 and |f1|<|f0|. A false predicate outside the jet is not a
physical classification of an unsupplied interaction.

Suppression is explicitly the actual norm comparison of the calculated
once-inserted correction and resummed leading amplitude. Nonvacuous soundness
follows on B*p<Lambda, not from nominal grades alone. Given N>=1,
`first_order_treatment_contract_iff_numerical_suppression` reduces the complete
five-clause API output exactly to the implication
`B*p<Lambda -> |f1|<|f0|` already established by the numerical core. This
equivalence does not validate the six field meanings. The API packaging adds
no further numerical condition once this particular context is fixed.

The matched negative-scattering-length example obtains the complete numerical
and shared API results while every finite raw leading sum still has order-one
error. Its unsupplied C4 coefficient is arbitrary and its tree amplitude can
be arbitrarily large, without changing these first-order conclusions. This
rejects extrapolation beyond the supplied jet, not the source's separately
assumed higher-coefficient naturalness. Separate diagnostics allow a vanishing
C2, reject soundness for an oversized correction, and show that a jet with
only C0 cannot witness a nonvacuous C0/C2 comparison even with zero correction.

This is a scoped conservative counting realization, not a proof that the
assigned asymptotic exponents in the larger generic paper adapter follow
from upper bounds. The index denotes an allowed interaction, not a claim
that its coefficient is nonzero. Restricting the previously unscoped context
to the supplied jet is a semantic correction, not an equivalence to its old
classification of every positive index. The numerical contract is unchanged.
No unknown physical remainder is controlled. The context's six fields still
require semantic inspection; free treatment choices are removed from this
client, not from every existing adapter. The new exact API readback is an
interface consolidation, not the substantive primary physics argument.
Whole-library independence and manageable review scope remain unestablished,
and human approval remains absent.

### Canonical Coefficients and a Complete Unitary Realization

`ContactMatching.canonical_contact_coefficients_iff_values` proves that, once
the observable quadratic ERE limit is fixed and alpha-mu is nonzero, the
canonical contact coefficient limit is exactly equivalent to
`g0=1/(alpha-mu)` and `g1=k1/(alpha-mu)^2`. It adds no separate contact
regularity or analyticity requirement. The source inverse-amplitude relation
and normalization remain interpretation commitments; arbitrary unrelated
couplings are not determined without this calibration. The existing complete
first-order theorem's type and all outputs are unchanged. The literal
characterization contains only explicit limits and algebraic equalities.

`CheckKSWUnitaryFirstOrder.lean` realizes the complete contract at infinite
scattering length, with M=4*pi, r0=1, Lambda=2 and K(q)=q^2/2 in chosen units.
It derives the canonical contact limit for C0(mu)=-1/mu and
C2(mu)=1/(2*mu^2), checks the local equations at mu=p and consumes the
complete first-order result. The actual amplitudes are f0=i/p and f1=1/2.
For every 0<p<1 their magnitude ratio is p/2, while the error of the raw
leading sum through N loops is sqrt(2)^(N+1)/p and is at least |f0|.
The same application checks actual running derivatives, leading unitarity,
the linearized optical relation and the exact defect -p*t^2/4. It is an
inhabited connected physics argument, not an isolated bound or measured
nuclear fit. A separate zero-effective-range boundary shows why an upper
order does not guarantee a nonzero C2 coefficient.

These are source-formula diagnostics, not a finite-range potential
realization, a generic higher-contact scaling theorem or control of unknown
physical terms. No production physical definition or field was introduced,
and no reduction in independent semantic choices or human approval is claimed.

### Comparable Scales Need Common Bounds

The source chooses mu comparable to p, not necessarily equal to p.
`ContactChains.comparable_matching_window_controls_actual_chains` now fixes
one finite effective-range jet, cutoff, rho, naturalness bound B and
comparability constant c before both scale and momentum quantifiers.
For positive mu and p, mu<=cutoff, |alpha|<=rho*mu, rho<1 and
p<=c*mu<=c^2*p, every nonempty chain built from the matched contacts obeys

`p*norm(F) <= (c+1)^(L-1)*(c/(1-rho))^L*(c*(1+B/(1-rho))*p/cutoff)^S`,

where L is its number of contacts and S their total derivative index.
Every finite loop cutoff also misses a nonzero C0 chain with a lower bound
independent of p/cutoff on this same window. This supplies actual conservative
upper counting without a coupling- or loop-order assignment. The exact
arbitrary-scale chain rescaling retains mu/p; its former mu=p identity and
all earlier sharper equal-scale conclusions remain unchanged.

The independent literal contract realizes finite a=-100 and r0=1 with
mu=1/20, p=1/10, cutoff=1 and c=2 in chosen units. It also shows that dropping
mu<=c*p permits the leading lower bound to fail even though matching, the
large-length window and the other comparability inequality hold. These are
algebraic EFT diagnostics, not measured nuclear data or potential realizations.
The constants are our sufficient bounds, not numerical claims quoted from KSW.
They grow with chain length and do not bound an infinite sum, a resummed
remainder, or establish nonzero derivative orders. The nonempty coefficient
window alone does not establish p much smaller than the short-distance scale;
fixed finite a still forbids continuing the enhanced window to p=0.
No physical definition was added, and no reduction in independent semantic
choices or human approval is claimed. The broader source treatment route
still imports its physical order interpretation and remains unreviewed.

### Interaction Grades Are Not Graph Membership

`InterpretsContactCountingAt` now assigns the contact C_(2n) p^(2n) the
explicit grade `couplingOrder n + 2*n`. Its former contribution clause
instead assigned every grade of every chain containing that interaction.
Consequently C0 had both grade -1 and grade 0, because it dresses a C2
insertion. Applying the shared strict-order `SoundAt` law to those two
contributions forces C0 to be suppressed relative to itself. The former
adapter did not assert that law, so this is an interface-role obstruction,
not a contradiction in the existing KSW value proofs.

The correction removes the graph-membership existential from the contribution
clause. Chain-based retention and uniform insertion bounds are unchanged,
as are the imported coupling/loop exponents and the separate amplitude
calculation. Every original treatment output is derived under the corrected
interpretation. This is a semantic correction, not an equivalence to the
former predicate, despite unchanged theorem names and outer signatures.
The independent Lean contract checks the literal corrected definition,
proves the old self-suppression obstruction, and constructs an inhabited
three-label model that realizes all eight outputs, a nonvacuous strict-order
soundness law, irreflexive suppression, and absence of a spurious grade-zero
C0 contribution. Its comparison relation is a nominal-order diagnostic,
not numerical suppression or a nuclear realization. The original source's
vertex grades and chain treatment are distinct claims. Higher-contact
physical scaling and omitted-term control remain unreviewed obligations;
no human approval or independent-semantic-count reduction is claimed.

The quantitative first-order argument and the paper's mixed-expansion route
have different scopes. `ContactChains.observable_matching_separates_loop_and_derivative_expansions`
derives actual finite-loop errors and a relative first-insertion bound from
observable/contact coefficients, the inverse-amplitude relation, naturalness,
and imported zero/one-insertion equations. It uses no assigned order labels.
However, `large_scattering_length_requires_resummed_leading_contact` still
consumes the explicit selected exponent equalities `loopHasOrderMomentum`,
`couplingScalingEstablished`, and an `InterpretsContactCountingAt` supplied by
`LargeScatteringLengthPowerCountingCalculation`. Its proof uses
`diagram_interpretation_derives_mixed_treatments`, not the quantitative theorem.
The compact proof therefore does not certify the larger route's physical
scaling interpretation. Both scopes remain unreviewed.

The treatment deduction now needs only C0 order -1, C2 order -2, loop
order +1, and each higher vertex above order zero. The exact
`first_correction_sector_iff_minimal_contact_orders` characterization proves
these conditions necessary and sufficient for its complete retained chain
sector. The paper's stronger all-order assignment is preserved and supplies
these weaker inputs. Independent contracts retain all eight treatment outputs
with higher coupling orders zero, and reject an order-zero C4 or a promoted C2.
This removes unnecessary precision about excluded contacts, not an assumption
of nuclear applicability, naturalness, convergence, or remainder control.

The complete first-order theorem now requests only the two quadratic limits
(K(q)+alpha)/q^2 -> k1 and (G(q)-g0)/q^2 -> g1 along positive q -> 0.
The formerly separate K(q) -> -alpha and G(q) -> g0 conditions follow.
`ContactMatching.first_two_coefficients_iff_quadratic_limit` proves exact
equivalence with the former explicit pair of coefficient limits for every real
function and both coefficient values. Thus two redundant limit clauses are
derived, not weakened or replaced by a new physical predicate. The readable
whole-argument contract retains every conclusion. This assumes neither
continuity at q=0 nor analyticity, and supplies no quartic remainder bound.
The shared `EffectiveRangeExpansion.HasFirstTwoCoefficients` predicate now
stores only that quadratic limit, so the broader finite-jet and RG interfaces
also stop requesting the redundant constant limit. Its shared
`constant_limit` theorem derives the latter, and
`first_two_coefficients_iff_explicit_limits` proves exact equivalence to the
former pair for every real function. The paper-local characterization retains
its explicit two-limit-versus-one-limit statement and delegates to this shared
proof. The complete first-order theorem's inputs and outputs are unchanged;
this propagates an already justified reduction into the shared specification,
not a new approximation or a derivation of a physical remainder bound.

The two former scaling-predicate fields have been removed. The loop input is
now the selected scale/momentum loop exponent equaling one. The coupling input
requires every entry of one indexed contact-order family to equal `-(n+1)`;
the leading-contact exponent is its index-zero entry, not independent data.
The treatment interpretation takes this same family and loop exponent instead
of hardcoding a second assignment. The source theorem uses the actual exponent
equalities; `enhanced_scaling_selects_the_resummed_sector` derives both the
bubble requirement and exact chain selection through the first correction.
Thus enhanced mixed counting cannot coexist with a natural leading-contact
order at the same channel, scale and momentum. This corrects disconnected
specifications, not an equivalence to the formerly unrestricted predicates.
It does not derive the physical scaling assignment from large length alone.

`SemanticContext.certified_routes_control_the_same_pionless_amplitudes` now
composes the outputs of the pionless RG and mixed-interaction certificates.
It requires their channel labels to agree, but neither their selected scales
nor their selected momenta must agree: the first route's running values hold
at every nonpole real scale. At the prediction point, explicit positive
momentum/scale, a large-length scale window, and the range-size bound derive
two-sided bounds on the actual normalized leading contact, both amplitude
formulas, the relative correction bound, and the exact finite-loop error.
The subtraction scale is not specialized to the momentum. The proof consumes
the route outputs, not independently supplied amplitude values or matches.
The entire inherited certificate scope remains exposed; this composition
does not remove the original order interpretation or prove nuclear applicability.

Its entire quantitative deduction now delegates to
`PionlessRGFlow.matched_running_values_control_resummation_and_first_correction`.
This standalone statement uses the existing five-field running model, the
actual selected amplitudes and local interaction equations, and the same
numerical window/range premises. Equation (11) is an explicit input here;
the earlier observable-family argument derives it. The source certificate
extracts exactly that input and those same amplitudes, retaining its original
signature and every conclusion. No new physical predicate or model is added.
The compact theorem and the larger source-connection theorem remain separate
review scopes: extraction does not approve or exclude the latter's inherited
meaning. An inhabited unitary-limit diagnostic with nonzero effective range,
mu=2 and p=1/10 uses the new core to show a smaller first correction and large
errors for every finite leading-loop sum. It is not a nuclear realization.

The source treatment adapter previously imposed an unnecessary all-order
interpretation: every contact index had to agree with the shared contribution
and retention predicates at every integer order. With enhanced counting, even
the contribution clause alone forces the contact-label map to be injective.
Thus a result through the first correction implicitly required infinitely
many distinct library labels. The interpretation now restricts those two
clauses to `q <= 0`, the order range of the unchanged source conclusion.
All derivative indices and all nonempty chains remain in scope, including
the exclusion of every higher contact at this order. The resummation and
perturbative insertion bounds are unchanged. The independent Lean fixture
proves the former injectivity requirement, constructs an inhabited three-label
interface (leading, first correction, excluded higher contacts), derives the
original mixed-treatment result, and refutes the old unrestricted clause.
This is removal of an unnecessary higher-order interface commitment, not an
equivalence to the stronger old interpretation and not a new physical scaling
derivation. Numerical chain values and higher-order matching bounds are
unchanged; folding excluded interface labels never identifies their couplings.

Further consolidation must address the inherited order interpretation, not
mistake the new quantitative composition for its validation. A norm upper bound
must not be promoted to an exact leading
scaling order: vanishing coefficients remain allowed. Arbitrary validity or
order flags cannot discharge the nonrelativistic singlet-channel assumption,
the pionless regime, or control of omitted physical terms. Imported loop and
interaction calculations remain legitimate inputs; they need exact exposed
statements, not replacement by first-principles mathematical proofs.

## Conditional readout accuracy

The phase-to-amplitude helper consumes the actual source PDS formula, real
nonzero contact, and reduced normalization. A supplied phase error `e`
gives amplitude error at most `e/k_min^2` only on a selected
`k >= k_min > 0` band. This is an algebraic consequence with an additional
quantitative premise, not a claim that the source's power counting supplies
a rigorous numerical remainder estimate.

## Primary Source

- D. B. Kaplan, M. J. Savage, and M. B. Wise, *A New Expansion for
  Nucleon-Nucleon Interactions*, arXiv:nucl-th/9801034v2 (1998).
- `references/paradigm/nuclear/kaplan-savage-wise-1998/` contains the
  original ten-page paper, authors' TeX source, provenance, and checksum.

The formalization follows the original v2 paper, including its stated
validity warnings and deferred coupled-channel calculations.

## Target

Parse the paper's main logical structure:

1. formulate low-momentum pionless nucleon-nucleon scattering with large
   scattering length;
2. represent power-divergence subtraction of both the four- and
   three-dimensional poles;
3. retain the evaluated PDS loop and bubble-resummation formula as explicit
   imported calculations and derive their unitary S-wave consequences;
4. retain the low-momentum effective-range family
   `p cot(delta) = -1/a + (r_0/2) p^2 + ...`, then match the amplitude to
   that data and derive running `C0` and `C2` couplings from physical
   subtraction-scale independence, retaining the exact scale-weighted
   derivative equations (9)-(10) separately from the scale-indexed
   solutions (11);
5. distinguish natural-scattering-length minimal-subtraction counting from
   the restricted range obtained for an unnaturally large scattering length,
   retaining `p << 1 / |a|` as a necessary restriction, not a sufficient
   criterion for full EFT accuracy;
6. choose subtraction scale of order momentum and derive the mixed KSW
   expansion: `C0` resummed to all orders, higher contacts perturbative;
7. map that paper-local result to the neutral resummed, nonuniform
   power-counting paradigm;
8. include explicit pions at momentum of order the pion mass and retain the
   separate potential- and radiation-pion contributions;
9. derive the logarithmic scale dependence requiring the `D2 m_pi^2`
   counterterm at subleading order;
10. represent both one-pion exchange and `D2` as contributions at order
    `p^0`, and retain the paper's further statement that, with `C0` resummed,
    `D2` is not suppressed relative to one-pion exchange;
11. define the tested Weinberg ordering as suppression of `D2` relative to
    one-pion exchange in the declared resummed regime, then derive its failure
    directly from the explicit-pion calculation;
12. distinguish exact scale independence of the full amplitude from scale
    independence of the truncated amplitude only through order `p^0`;
13. formalize the singlet-channel Nijmegen fit as empirical support while
    separating its numerical outputs from the authors' interpretation that
    expected coupling sizes support the expansion, and retaining the warning
    that the large correction ratio above 100 MeV does not control neglected
    quadratic terms;
14. retain the fit's identifiability boundary: through the computed order the
    amplitude can be written using `C0 + D2 m_pi^2`, so the separately quoted
    `C0` and `D2` values are not individually meaningful;
15. formalize the coupled `3S1-3D1` channel with a subleading `S`-wave phase
    but only leading-order mixing and `D`-wave phases;
16. retain the deferred analytic coupled-channel formulas and the
    parameter-free status of the declared-order mixing predictions after the
    `S`-wave fit.

## Logical Cautions

- Pionless beta equations now mean actual `HasDerivAt` statements for real
  subtraction-scale families: `C0' = M C0^2/(4 pi)` and
  `C2' = M C0 C2/(2 pi)`. Lean derives them from the full non-pole
  equation-(11) solution derived from observable/contact coefficients, then recovers the
  printed scale-weighted equations and the zero-scale boundary values.
  It does not claim to derive the solution from scale independence alone.
  Pionless samples evaluate this real flow directly; they are not identified
  with the couplings of the separate pion-inclusive theory.
  A correct one-scale sample, a zero-scale weighted equality, and the contact
  pole are three separate fidelity boundaries. This exact pionless
  certificate does not apply to pion-inclusive running.
- The pion-inclusive route retains actual positive-scale derivatives for its
  computed-order model. Its literal beta functions include the extra
  `C0 g_A^2/f^2` contribution and the inhomogeneous
  `M^2 g_A^2 C0^2/(32 pi^2 f^2)` term in the weighted `D2` equation.
  The selected abstract coupling readouts are explicitly identified with
  that real retained flow. Beta values and weighted derivatives are computed
  from that flow, not independently stored; they are not identified with an all-orders
  physical beta function. A zero `D2` can have nonzero running, and nonzero
  axial and leading contact couplings prevent extending the weighted `D2`
  equation to a regular zero-scale endpoint.

The pion-inclusive beta interface now uses the intrinsic source-contact
index (`c0`, `c2`, `d2`). The separate beta-value type, two independently
stored beta/derivative families, and their decoding function have been
removed: four constructor fields, taking the framework from 79 to 75.
The three weighted-equation clauses are derived from the actual retained
differential equations rather than included again in RG control. Positive
mass and decay constant, actual derivatives on neighborhoods of each
represented positive scale, selected-mass agreement, and the physical coupling readout remain
requirements. The complete source and scale-cancellation routes still use
this contract, without adding a nonconstant-running premise.

The scale domain is now explicit: at least one positive scale must be
represented, and the retained equations must hold on an open neighborhood
of every represented positive scale. A derivative fitted at one point is
insufficient. The source's computed-order differential equations and choice
of boundary data at mu=m_pi do not supply global continuation through every
positive real scale. Removing that former global requirement is a scope
correction, not an unconditional equivalence. The theorem
`pion_rg_control_iff_global_on_positive_scale_coverage` recovers exactly the
old global contract if the sampler covers every positive real scale.
No connection between disjoint neighborhoods is asserted. A checked local
model with nonzero axial coupling and D2 satisfies the revised contract near
mu=1 while failing its differential equation at mu=3. This is a domain
diagnostic, not a nuclear fit. The independent literal contract rejects
both an empty positive domain and replacement of a neighborhood by one point.

The independent Lean contract recovers all three numerical weighted clauses
and proves equivalence to an old encoded equality when its readback is
injective and both sides represent the stated numerical quantities.
Arbitrary old tags are not claimed equivalent: a noninjective readback may
assign the same physical number to unequal tags. Nor does equality of two
sampled coupling numbers identify their operators or beta functions. A local
retained-system diagnostic at mu=1 has C0=C2=2 but beta0=6 and beta2=8.
Intrinsic indices avoid imposing extra equalities through an arbitrary
alias of the larger library's coupling labels. This is an API correction
as well as removal of duplicate data, not equivalence to every old abstract
representation. The diagnostic is not a global RG solution or a nuclear fit.
The beta-readout consolidation added no production physical definition. No human
approval or independent-semantic-choice count is inferred.
- Computed-order amplitude invariance now uses formal coefficients with
  power `n - 1`. The full amplitude is supplied as scale independent, its
  omitted coefficients are derived as full minus retained, and the omitted
  coefficients are required to vanish at powers `-1` and `0`. These inputs derive retained
  coefficient agreement through `p^0` and explicit higher-order residual
  compensation. They do not supply convergence, a numerical error bound, or
  all-orders invariance of the retained expression. The independent
  seven-theorem client uses an actual local derivative jet and a nonzero
  higher-order compensation; it is not a global solution of the coupled RG
  system or a nuclear fit.

The paper adapter no longer stores `omittedPionAmplitudeCoefficient`.
`pion_amplitude_scale_expansion_is_complete` derives the full-equals-retained-
plus-omitted identity for its constructed readout. The separate generic
three-family `PionAmplitudeScaleExpansion` remains available for inputs and
counterexamples. `pion_amplitude_readout_eq_generated_iff` proves equality
of an entire old readout precisely when its full and retained families
agree and its old completion identity holds. This transports every
proposition about that record, not just one selected coefficient.

The complete source cancellation contract has an independent Lean
equivalence restoring the former completion clause. It still requires full
amplitude invariance, absence of omitted coefficients through the computed
order, and the interpretation of the order-agreement readout. Both public
cancellation conclusions retain their signatures. The actual-adapter
diagnostics have nonzero low-order coefficients and a scale-dependent higher
coefficient, whose derived residual compensates it exactly; moving the
mismatch to leading order violates the retained-order condition. Exact
bookkeeping therefore does not imply a controlled truncation. One free
coefficient family and one duplicate identity premise were removed, leaving
74 stored framework fields at that stage, after the 75-field beta consolidation.
No nuclear remainder bound, convergence claim, independent-semantic-count
reduction or human approval follows.
- Large scattering length changes the power counting; it is not a small
  numerical correction to ordinary chiral perturbation theory.
- Pionless momentum alone does not make ordinary minimal subtraction broadly
  valid when `|a|` is unnaturally large. The ordinary-MS expansion parameter
  becomes `p |a|`, so its validity is restricted to `p << 1 / |a|`.
- The leading contact interaction is nonperturbative and must be resummed.
  Systematic ordering therefore does not mean uniform perturbativity.
- The subtraction scale and running couplings are scheme-dependent, while
  the full physical amplitude is scale independent.
- A finite-order amplitude can retain residual scale dependence that is
  canceled only by omitted higher orders.
- One-pion exchange does not exhaust the subleading amplitude. The `D2`
  quark-mass operator is required at the same order and is not subdominant
  when the leading contact interaction is resummed. Requiredness means that
  amplitudes including `D2` agree across subtraction points through `p^0`,
  while amplitudes omitting it do not. Requiredness alone would not establish
  a counting inconsistency; the same-order contribution and explicit failure
  of suppression relative to one-pion exchange are separate dependencies.
- Excellent phase-shift agreement is evidence, not a proof of truncation
  control. The paper explicitly questions the approximation above 100 MeV.
- Expected fitted coupling sizes are numerical evidence. Their use as support
  for channel-scoped validity is an explicit author interpretation, not an
  output of the fit calculation.
- The separately quoted `C0` and `D2` values are not independently
  interpretable at the computed order. The paper's reason is the
  combination-only amplitude dependence through `p^0`, not the mere fact
  that three numerical values were fitted.
- The coupled-channel observables are calculated at different orders.
  Parameter-free predictions at the declared order do not imply uniform
  subleading completeness.
- Several analytic coupled-channel results and broader applications are
  explicitly deferred to future work.

## Lean Semantics

`PhysicsLogic/Papers/KaplanSavageWise1998.lean` defines paper-local channels,
scales, momenta, couplings, scale-indexed coupling values, scale-indexed full
amplitudes, PDS loop and amplitude formula values, the physical amplitude,
actual coupling functions whose derivatives and beta formulas are computed,
distinct retained pion-inclusive beta formulas, equation-(11) pionless
running-solution values, interaction terms, counting orders, regimes, and
fits. “Loop obtained” is now the concrete zero-derivative equation
`I_0 = -(M/(4 pi)) (mu + i p)` for the existing complex loop family, derived
from the imported all-power formula. “Amplitude obtained” remains equality
between a calculated value and the selected paper-formula value. Running means
that a coupling takes unequal values at two subtraction scales. Exact
full-amplitude scale independence means that the amplitude at every
subtraction scale equals the same physical amplitude. Exact beta functions
are equalities between scale-weighted derivatives and the paper formulas at
every scale. Pionless RG control combines equations (9)-(10) and the selected
equation-(11) solution. Nonconstant running is separate; the real-scale
solution has varying `C0`, but `C2` is constant when the effective range is
zero. Pion-inclusive RG control instead combines the changed `C0` and `C2`
beta functions and the `D2` equation (18), with its actual real-scale
interpretation. Sampled parameter variation is separate; the pionless
equation-(11) solution is not assigned to `D2`.

The pionless observable-normalization stage now consumes the already retained
bubble formula rather than supplying it a second time. Its physical inputs
are the elastic contact domain and, away from a zero contact, the literal
source normalization `K = i p + 1/f`, where `K = p cot(delta)` and
`f = M A/(4 pi)`. Lean derives `K = -1/g - mu` for the very same
`g = M C/(4 pi)` that appears in the bubble denominator. The exact theorem
`observable_normalization_and_upstream_formula_iff_contact_readout` proves
equivalence to the former contract only together with the upstream formula
supply. The new conditional contract alone is not equivalent. This eliminates
one duplicate supplier, not an independent physical assumption or the need
to validate the observable normalization. Source-map, semantic-coverage and
independent-fidelity records retain the actual new formula dependency.

`pionless_observable_matching_constrains_the_bubble_contact` then gives
`(1/a - mu - (r0/2) p^2 - R(p)) g = 1` from the same route's result and
the exact derived residual. This pointwise rewriting does not itself need
the threshold matching premise. The complete loop/bubble/normalization
composition is exercised by an exact Lean client; no additional formula
supplier is introduced. All old route outputs and the zero-contact conditional
boundary remain unchanged. The old standalone unitarity adapter now takes
the upstream formula explicitly.

The former `effectiveRangeDataMatched` was only a pointwise identity with an
arbitrary remainder and could not identify coefficients. Its current meaning
is the nonvacuous, uniform threshold condition described above; it supplies
the actual ERE coefficient and sampled R(p)/p^2 -> 0 limits. The RG stage
additionally consumes `PionlessObservableMatchingAt`, whose content is:

- positive mass;
- a real-momentum sampling map lying in the same observable's low-energy
  domain on an actual positive neighborhood of zero;
- the canonical normalized contact `G_mu(p) = -1/(K(p)+mu)`;
- for each such scale, actual limits
  `G_mu(p) -> g0(mu)` and `(G_mu(p)-g0(mu))/p^2 -> g1(mu)` with
  `g0 = M C0/(4 pi)` and `g1 = M C2/(4 pi)`;
- contact readouts agree with this explicit function on the positive approach.
  Pionless coupling samples are evaluations of the existing real functions,
  not independently assignable data needing another equality premise.

The formerly existential two-variable contact function has been eliminated.
`pionless_observable_matching_iff_contact_family` proves exact equivalence of
the remaining contact-calibration contract under `effectiveRangeDataMatched`:
the inverse-amplitude identity forces the
contact to equal the canonical function near threshold, and that equality
transports both coefficient limits and the physical readout. The actual RG
and source-amplitude deductions use this equivalence. No new physical
definition was added. This removes a redundant function choice, not the
coefficient calibration, readout requirement or other physical assumptions.
The neighborhood may depend on the subtraction scale; neither equality at
zero nor at an arbitrary positive momentum follows. A numerical diagnostic
retains matching near threshold but changes the contact at zero and at a
distant momentum. Denominator exclusion is preserved rather than treating
Lean's total inverse at zero as a physical value.

Two duplicate clauses were subsequently removed from the contact-only
contract. Nonzero scattering length is already part of the separate observable
matching input; its constant limit, together with a fixed nonpole scale,
implies `K(p)+mu != 0` eventually. The full former canonical contract is
preserved by an independent Lean equivalence under that same input, and both
complete source deductions retain their outputs. Without observable matching
the reduced contract is strictly weaker: a checked `K=0`, declared `a=1`
diagnostic passes contact calibration using totalized division but fails the
observable match and denominator exclusion at `mu=0`. This is not an allowed
complete source model. Positive mass, the physical sampling domain, contact
coefficient calibration and the physical readout remain explicit obligations.
No new production definition or field was introduced; this eliminates
duplicate clauses, not two independent physical assumptions.

The existing shared `EffectiveRangeExpansion.HasFirstTwoCoefficients` gives
the exact limit meaning; no new framework or duplicate coefficient definition
was introduced. The limits now imply
`(1/a-mu)g0=1` and `(1/a-mu)g1=(r0/2)g0`, hence equation (11) and its actual
beta derivatives. The complete source route uses this deduction. Its former
independent supply of equation-(11) values was removed. The original RG route
now also derives both ordinary beta equations and their printed scale-weighted
forms from the same real functions. Full-amplitude scale independence remains
a separate imported output: the threshold identities do not constrain an
arbitrary prediction momentum. This is a stronger, physically informative input contract, not an
equivalence to the old unconstrained-remainder version and not a claim that
independent physical assumptions have simply disappeared.

The source-level theorem
`observable_matching_controls_the_first_two_pionless_amplitudes` now connects
those same observable families to the actual two source amplitudes. It
replaces a helper that required both scalar coefficient matches separately.
It derives them through the existing equation-(11) result, then obtains
`f0 = (-1/a - i p)^(-1)`, `f1 = -(r0/2) p^2 f0^2` and
`norm(f1) <= (B p/Lambda) norm(f0)` from the two source graph equations and
`|Lambda r0/2| <= B`. At every second nonpole scale where those graph
equations hold, both terms have the same values. Neither matching equations
nor full-amplitude invariance are independently supplied to this theorem.
The retained graph calculation, positive prediction momentum, finite nonzero
scattering length and range naturalness remain explicit inputs. Zero or
negative effective range is allowed. The exact public-type contract checks
both amplitudes, the bound and the universal second-scale conclusion.
This is a derived consequence of the original formulas, not an additional
claim that KSW proves a full physical remainder bound.

The deduction now factors through
`PionlessRGFlow.observable_family_controls_running_and_resummed_terms`.
This core uses five fields M, alpha, r0, C0(mu), C2(mu), the actual
phase/contact families, and explicit local equations for reduced amplitudes.
It derives the two running values, the two ordinary beta derivatives, and
the two amplitude values with their relative bound at every nonpole scale.
The original theorem's four outputs, including its universal comparison to
another scale, are unchanged and derived by its adapter. The existing
nonzero-effective-range diagnostic realizes the core's family premises for
every real inverse scattering length alpha, including zero.

The RG and contact-chain cores now use the same inverse-length convention.
Alpha = 0 denotes infinite scattering length, not a = 0. The contact pole is
mu = alpha, so at alpha = 0 the value and derivative at mu = 0 remain
unconstrained. The zero-scale boundary-data theorem explicitly requires
alpha != 0. The original paper adapter sets alpha = 1/a and retains its
finite-nonzero-a condition in both observable matching and equation (11).
A literal Lean equivalence checks its complete former physical domain and
running formulas; positive, negative, zero-range and arbitrary pole-value
diagnostics are retained. This unifies two existing core domains, without
claiming that KSW separately supplied a complete infinite-a construction or
that the parametrization proves nuclear applicability.

The compiled core meaning scope has 19 project declarations; the retained
large-adapter statement has a separately exposed scope. These include generated selectors,
constructors and proof terms; they are not independent-assumption counts.
Neither the core statement nor its proof depends on NuclearScatteringFramework.
The objects outside mathematical infrastructure are the five-field flow,
the positive-threshold coefficient definition, its approach filter, the
physical and nonpole domains, the two running formulas, and their derivative
equations. Normalization and both local interaction equations occur literally
in the theorem. No new data record or opaque interpretation flag was added.
This reduces the scope needed to inspect this deduction, not the physics that
must justify its premises. The whole paper record remains unreviewed.
Nuclear interpretation, the loop reduction, applicability and omitted terms
are still physical obligations; no human semantic approval is inferred.

Extraction holds mu fixed before choosing mu comparable to a prediction
momentum. It does not assert an expansion at fixed finite a inside the
large-length window all the way to p=0. The argument identifies only the first
two contact coefficients; higher finite jets, naturalness, full-amplitude
accuracy and applicability to a nuclear system remain separate obligations.
The exact pole and infinite scattering length are outside this finite-a
contract. A nonzero-range rational contact family realizes the new premises;
an unrestricted quadratic remainder can instead mask an incorrect effective
range. All new and inherited physical interpretation choices remain
unreviewed by a human.

The obsolete parallel pionless RG representation has been removed:
`scaleWeightedCouplingDerivativeValueAt`, `pdsBetaFunctionFormulaValue`, and
`pdsRunningCouplingSolutionValue` are no longer independently assignable
framework fields. Their wrappers `pionlessExactBetaFunction`,
`matchesPionlessRunningCouplingSolution`, and `pionlessRGControlledCoupling`
have also been removed. The source's beta and running-control atoms retain
the actual real derivatives and equation-(11) functions, with the same named
route outputs. This eliminates three
data families and three proposition bodies, with no replacement definitions.
It is an intentional API correction, not an equivalence to arbitrary
abstract-carrier equalities. The old all-sampled-scale labels did not encode
the contact-pole exclusion. The actual equations apply at every real nonpole
scale, including zero; zero effective range and constant C2 remain admitted.
No injectivity of an abstract value readout is assumed to recover a deleted
label. Pion-inclusive beta formulas and their separate physical interpretation
are unchanged. Tests retain the singleton-scale obstruction to nonconstant
sampled running and check all four real printed equation/solution outputs.

### Distinct EFT Couplings, Not a Shared Sample Identity

The original paper explicitly changes the C0 beta function when pions are
included. The previous adapter nevertheless read both theories' sampled
couplings from `couplingValueAt`. With Scale=Real and the identity sampler,
the two contracts implied equality of their C0 functions on positive nonpole
neighborhoods. A Lean diagnostic showed that for a=-1 and nonzero axial
coupling this is incompatible with the two derivative laws. This is an
obstruction to their simultaneous interpretation, not a claim that either
independent conditional route proves False without its premises.

The sampled field is now explicitly `pionInclusiveCouplingValueAt`. The
pionless expansion readout evaluates `pionlessCouplingValueAt` at the selected
real scale. Its observable contract no longer requires a cross-theory sample
identity. `equationElevenPionlessRunningValuesAt` is exactly the existing
real-flow `EquationElevenAt`: repeated positivity, nonzero-length and sampled
solution clauses were removed. The obsolete sample-identification theorem
was deleted, with no new production declaration. This is an intentional
semantic correction, not an equivalence to the former shared-field contract.

The regression fixture `CheckKSWPionlessRGControl.lean` checks the complete
new readout and solution meanings, invariance of the pionless contracts under
arbitrary changes to pion-inclusive samples, and the conflicting extra
identification. An explicit pair of real flows with M=4 pi has C0=-1/2 at
mu=1 in both theories, but derivatives +1/4 and -1/4 there. Both actual beta
laws hold, with nonzero pion coupling and an appropriate local D2 jet.
Thus matching at one scale remains possible; equating whole flows does not
follow. The pion-inclusive jet is local, not a global RG solution or a full
nuclear model. The all-real pionless nonpole solution domain, zero effective
range case, retained-order pion interpretation and remaining physical
applicability obligations are preserved. Human semantic review is pending.

### Channel-Dependent Pionless Couplings

The source distinguishes singlet and triplet scattering lengths and separate
channel fits (author TeX, equation (11) and Fig. 3). The adapter nevertheless
previously stored `pionlessCouplingValueAt : Coupling -> Real -> Real` and used
the same selected C0 and C2 functions for every channel. With a common mass,
equation (11) at one common nonpole scale then forces both channels' inverse
scattering lengths and effective ranges to agree. This was an extra model
restriction, even though each individual channel deduction remained valid.

The same field now takes a channel before the coupling and real scale. The
running flow, observable matching contract and first-correction readout all
select that same channel. No production field or declaration was added.
Single-channel proofs keep their premises and conclusions; the admitted data
now permits independent channel couplings. The former channel-independent
models are recovered by making the new family constant in its channel
argument, rather than requiring that restriction universally.

`CheckKSWPionlessRGControl.lean` proves the unintended parameter identification
under shared contacts and gives two explicit real flows at M=4 pi, mu=2.
Their inverse lengths are -1 and 1 and ranges are 2 and 4; both obey equation
(11), with C0=-1/3,-1 and C2=1/9,2. These are inhabited algebraic diagnostics,
not fits to nuclear data. Literal contract and mutation checks reject reading
another channel in either the real flow or the selected amplitude readout.
This corrects a physical-data indexing choice. It does not prove the coupled
matrix calculation, naturalness, higher-order accuracy, or human approval.

### One Numerical Identification Per Kinematic Quantity

`PionlessPDSFormulaReadoutRepresentsSelectedPhysicsAt` already required literal
agreement of the formula readout with the selected mass, subtraction-scale
function and momentum function. It additionally required three freely
assignable predicates about the same quantities. The fields
`formulaNucleonMassRepresentsAt`, `formulaSubtractionScaleFamilyRepresentsAt`
and `formulaMomentumFamilyRepresentsAt` have been removed. The three exact
equalities are retained, not replaced by weaker validity labels. No new
production definition or theorem was added. The successive consolidations
removed three kinematic fields, four loop fields, two amplitude fields and
the unused `derivativeContact` label. The elaborated constructor now has
78 fields and eight type parameters. The earlier, larger field totals in
this note were inaccurate. These are constructor counts, not counts of
independent physical assumptions or proof of human review.

The deleted label occurred only as a record field; no active KSW definition,
calculation contract, theorem or source route read it. The actual C2 coupling,
its numerical running family, the indexed contact-chain calculation and the
`firstCorrection` treatment label remain. This does not identify two formerly
independent term labels: it removes the unused one. The Lean diagnostic in
`CheckKSWPionlessRGControl.lean` shows that the reduced record can always be
extended by such a label (Term is already inhabited by `firstCorrection`),
and that arbitrary changes to the extra payload cannot alter any predicate
of the retained record. This checks forgetting unused data, not the physical
correctness of retained definitions or a new nuclear result.

`CheckKSWQuotedSinglet.lean` applies the compact running-contact argument to
the original paper's quoted ranges a = -23.714 +/- 0.013 fm and
r0 = 2.73 +/- 0.03 fm. With selected p = 0.15 inverse fm, mu = p/2 and
short-distance scale 0.7 inverse fm, it derives a first derivative-insertion
norm at most 3/14 of the leading norm, while every n-loop raw truncation has
error at least (5/4)^(n+1) times that norm. The parameter boxes are conditional
inputs, not certified confidence intervals; the selected scales are application
choices, not numbers attributed to the authors. This distinguishes an
algebraically dressed leading amplitude from a convergent raw loop series.
It does not bound omitted physical terms or establish a nuclear-potential
realization.

The same fixture also applies the complete first-order theorem at mu=p with
arbitrary observable/contact families, coefficients and amplitudes satisfying
its two quadratic limits, inverse-amplitude identity and local PDS equations.
It does not separately supply equation (11). The quoted ranges imply the
rho=3/10 window, and the theorem derives both amplitude formulas, the same
3/14 relative first-correction bound, and error at least the leading norm
for every finite raw loop cutoff. This tests the threshold-to-prediction
inference, not just an already selected running solution. All physical-model
and omitted-remainder qualifications still apply.

The current interpretation boundary has only the two obligations for energy
and contact interaction. The formula readout is now constructed from the
framework's existing mass, subtraction-scale values and momentum values;
these three data selections are no longer duplicated. Its energy is now the
derived total center-of-mass kinetic energy E(p)=p^2/M of the selected leading
nonrelativistic model. The contact polynomial, evaluated all-power loop and
amplitude families remain explicit inputs. Neither the loop nor the pionless
amplitude has an abstract mirror.

`CheckKSWObservableMatchingDefinitions.lean` checks all seven fields of the
generated readout and exactly recovers the former five-clause boundary,
including the three now-definitional equalities. For nonzero M and an arbitrary
old readout with the three retained data families unchanged, equality to the
generated readout is equivalent to agreement of its three kinematic selections
and its old on-shell equation M E(p)=p^2. The shell fixes the old energy function
uniquely, not just at one momentum. Record equality
then preserves every loop, bubble, normalization and matching proposition,
not just one selected output. The complete source-route fixture retains the
physical conclusions. The residual-reconstruction support now omits the
unneeded identity-only matching premise; the coefficient/RG routes retain
the substantive, corrected threshold matching condition. Positivity remains
in the imported loop formula, while M E(p)=p^2 is derived for the constructed
readout. The physical nonrelativistic energy interpretation is not removed.
The definition mutations check the derived dispersion and every retained field.
Independent controls distinguish total energy from a single nucleon's energy,
the relativistic dispersion from this leading model, and zero mass from the
nonzero-mass uniqueness scope.

The earlier kinematic consolidation changed the top-level constructor from
78 to 81 fields because one nested seven-field record was replaced by its
four nonduplicated data families. The derived-remainder revision reduced this
to 80; deriving the on-shell energy reduced it to 79. The subsequent removal
of four pion-inclusive beta representation fields left 75; deriving the
omitted coefficient family left 74, and deriving the coupled S-minus-identity
family now leaves 73. The generated readout
still has the same seven-field type, whose energy field is no longer freely
assigned by the paper adapter.
This eliminates three duplicate data choices and their equality obligations,
despite increasing the raw top-level field count. It is not a count of
independent physical assumptions, a claim about every declaration's review
burden, or equivalence for arbitrary mismatched old records or predicates.

The original author TeX's opening singlet-channel calculation uses the same
M, p and mu throughout its contact vertices, evaluated loop and bubble sum.
The on-shell relation is the retained nonrelativistic model; the paper
explicitly leaves relativistic corrections to higher-order insertions.
Physical applicability, the interpretation of the two remaining objects,
and a bound on the full nuclear remainder have not been established by
removing duplicate selections. Human semantic review remains pending.

### One Concrete PDS Loop

The former `LoopIntegralValue`, `renormalizedLoopIntegralValue`,
`pdsLoopFormulaValue` and `formulaZeroPowerPDSLoopFamilyRepresentsAt` fields
have been removed. The same complex-valued `pdsLoopValueAt` already retained
the original all-power PDS result. The existing `pdsLoopIntegralObtained`
now states its zero-power formula with the selected mass, momentum and scale.
`PDSLoopCalculation` supplies only the complete original loop formula;
`pds_subtraction_yields_loop_integral` derives that selected instance instead
of projecting a separately supplied abstract equality. No production
definition or theorem has been added.

The exact Lean contracts recover equivalence to an old abstract equality
under the sufficient assumptions of intended numerical readback of both
sides and an injective encoding.
For the consolidated loop meaning, they also prove that the former separate
zero-power output is redundant beside the all-power formula. Arbitrary old
representation predicates did not enforce this correspondence. Concrete
controls retain a nonzero correct loop even with unequal abstract labels,
and reject a wrong zero loop despite equal labels. These are representation
diagnostics, not claims that the complete old route lacked its numerical
loop requirement. The complete existing bubble/normalization/matching client
still uses this loop route. Loop integration and regularization remain
imported calculations, not proofs of EFT applicability or omitted-term control.

### One Concrete Pionless Amplitude

The former abstract `pdsAmplitudeFormulaValue` field and unrestricted
`formulaPDSAmplitudeFamilyRepresentsAt` relation have been removed. The same
name now computes the actual complex quotient `-C / (1 + M C (mu + i p)/(4 pi))`.
The existing `pdsAmplitudeObtained` records its nonzero denominator and equality
with the concrete `pdsAmplitudeValueAt`. The bubble theorem derives that
equality from the source `i A` formula, eliminating its separate supplier.
The unitarity calculation consumes that formula directly, without a redundant
obtained-amplitude guard. Exact Lean contracts check the resulting equivalence
for this concrete meaning, not for arbitrary old abstract labels.

The shared resummation context, calculation model, and recovery conclusion
select this same complex amplitude and computed target. It contains the full
pionless contact polynomial, not just C0. The later pion-inclusive amplitude
remains a distinct family. Its arbitrary values cannot change the pionless
amplitude result, as checked by a record-update regression.

`pionlessAmplitudeScaleIndependent` now compares the actual pionless amplitudes
at any two selected scales. With a reference scale it is equivalent to equality
with that reference value. The complete pionless RG route still imports this
full-amplitude invariance; two threshold coefficients alone do not imply it.
The first two terms have their own derived invariance theorem. The provenance
graph retains an already-derived amplitude predecessor for unitarity, so it
does not claim to be a minimal dependency graph. Nuclear applicability and
full omitted-term control remain open physical obligations.

The existing complete quantitative contact-chain theorem now consumes these
same observable coefficient semantics directly. Its first two matching
equations are derived, not independently supplied a second time. The
prediction momentum `p` fixes the subtraction scale; the limit variable `q`
approaches zero while that scale stays fixed. The theorem still retains all
eight outputs, including finite-chain bounds through arbitrary retained order
`N`, the exact raw-loop error, the two amplitudes and their relative bound.
Only inverse-amplitude coefficients with `2 <= n <= N` remain explicit
matching inputs. At `N=1` there is no such higher-jet obligation; for larger
`N` it cannot be inferred from two limits. Naturalness and the local
interaction equations remain separate. No production definition or theorem
was added for this connection. The two formerly imported coefficient
equalities were discharged relative to the already exposed physical-family
inputs; this is not a reduction of the underlying physics to pure logic.
Its readable specification includes the shared positive-momentum approach
and coefficient-limit definition as well as the chain amplitude. It does
not certify that this conditional model describes a particular nucleus.

### One Observable, Two Loop Organizations

The compact first-order theorem now includes the preceding MS obstruction,
without new premises or physical predicates. For every finite real normalized
MS coupling satisfying `alpha*gMS=1`, its actual leading contact-chain sum
through `n` loops has error `(p/|alpha|)^(n+1)*|f0|` relative to the same
`f0=1/(-alpha-ip)` derived from the PDS matching inputs. On the retained
`|alpha|<=rho*p`, `rho<1` window, this error is strictly larger than `|f0|`.
At `alpha=0` no finite matched MS coupling exists; no inverse-at-zero convention
is used to disguise the pole. The PDS core still admits that unitary limit.

`minimal_subtraction_matching_fixes_loop_series_radius` proves, from the same
finite-chain evaluation, that the MS error tends to zero iff `p<|alpha|`.
This is an exact leading-series radius, not a sufficient condition for full
EFT accuracy and not a sharp interpretation of the source's `p << 1/|a|`
regime qualifier. Tests cover convergence inside the radius, nonvanishing
error at its boundary, the unitary obstruction, and the same observable with
MS ratio `4/3` but PDS ratio `4*sqrt(2)/7<1` at `alpha=-3/4`, `p=1`.
The general finite geometric-error proof is shared by both calculations.
The checked diagnostic
`ms_leading_convergence_does_not_control_an_uncontrolled_shape_term` uses
`K(q)=-1+16*q^4` in fixed numerical units. Its first two threshold coefficients
are `-1` and zero, and `f(q)=1/(K(q)-i*q)` is elastic-unitary for every positive
`q`. At `p=1/2`, the leading MS series converges, but the difference between
this full diagnostic amplitude and `f0=1/(-1-i*p)` is twice `|f0|`. Thus those
retained facts do not bound an unchecked shape term. This is not a nuclear
potential, a violation of higher-coefficient naturalness bounds, or a claim
that such a term is admissible at every physical cutoff.
The existing higher-chain theorem keeps all eight original outputs; the
primary first-order theorem retains its old outputs and adds the MS contrast.

The paper adapter's freely assignable `minimalSubtractionAt` field has been
replaced by the derived statement `subtractionScaleValueAt scale=0`, as the
source identifies MS within its PDS parametrization. Exact definition and
mutation checks enforce that meaning. The broader MS-counting validity
contracts below remain imported and unreviewed; the leading-series deduction
does not discharge them. No human semantic approval is claimed.

The effective-range input is now also value-level. The selected channel owns
real-valued scattering length, effective range, momentum, `p cot(delta)`, and
an explicit higher-order remainder. `effectiveRangeDataMatched` requires the
printed equation-(8) family at every momentum where the declared
low-momentum expansion applies; it is not satisfied by agreement at one
momentum. The zero-momentum theorem retains the inverse-scattering-length
intercept when both momentum and remainder vanish, while a countermodel shows
that one-point agreement does not supply the family. This remains a KSW-local
calibration premise, not a claim that KSW performs Bethe's or Blatt-Jackson's
zero-energy effective-range reduction.
Named calculation propositions expose the exact output of the PDS loop sum,
RG matching, large-length scaling, explicit-pion calculation,
scale-cancellation analysis, empirical fit, and coupled-channel extension.
An independent minimal-subtraction scope route compares a natural channel,
where `p/Lambda` small gives ordinary perturbative counting at `mu = 0`, with
an unnaturally large-length channel. The large-length calculation now imports
only the necessary inverse-length window for validity over the selected
pionless domain, plus a witness in that domain outside the window. The route
derives an actual excluded-validity momentum by contraposition. The independent
`minimalSubtractionRangeRestricted` field is removed; its replacement is that
existential statement, without an unrelated selected-momentum argument. This
corrects an overstatement, not an equivalence to the old validity iff or an
arbitrary restricted-range flag. A logical diagnostic has inhabited valid and
excluded domains and an additional invalid momentum inside the inverse-length
window. Neither the necessary window nor the leading-loop radius establishes
sufficient conditions for full EFT accuracy. The underlying general validity,
domain and scale-separation interpretations remain unreviewed physical inputs.
The printed-equation-(15) logarithm now has the literal two-loop formula and a
scale-indexed nominal graph value identified with it on its finite domain.
The source input requires a nonzero explicit logarithmic coefficient at an
admissible represented scale. On that domain, Lean characterizes this as
nonzero axial and leading-contact couplings and derives the nonzero derivative
P/mu of P*log(mu) with P held fixed. This is not the derivative of the whole
running graph: its prefactor and nonlogarithmic terms also depend on scale.
The former two-scale graph-variation requirement is no longer imported here.
A checked equivalence recovers that complete old contract by adding its
variation witness back to the corrected contract. This is a weakening of an
overstated source requirement, not equivalence without that extra witness.
A single represented scale supports the nonzero coefficient but cannot
support two different sampled graph values. This diagnostic concerns only
the nominal-log subcontract, not the open scale image required by the full
graded counterterm route. No new physical record or predicate is introduced.

The nominal pion flow is now constructed from the framework's existing
nucleon mass and five remaining inputs: gA, f, C0, C2 and D2. The former
six-component flow field is removed. That earlier change grew the adapter
from 75 to 79 fields while one duplicated scalar disappears. Its mass
calibration follows by construction; numerical coupling readback remains an
explicit input. `pion_flow_eq_iff_calibrated_data` characterizes equality of
the whole old and reconstructed flow, including all three functions at every
real scale, rather than agreement only on represented samples.
`pion_flow_representation_iff_with_mass_calibration` recovers the complete
former representation contract. Tests reject a mismatched old mass and check
that the nominal flow, pionless formula readout and fitted jet share one M.
This removes duplicated data, not an independent physical assumption. It does
not equate nominal and graded contact functions or establish their physical
interpretation. The new constructor is one derived definition, not another
stored model or physical predicate; two preservation theorems accompany it.

The coefficient calculation now selects four real contact values at its
interacting reference scale, not four arbitrary functions plus supplied
running equations. With a=M/(4*pi), h=gA^2/f^2 and
z=1-a*cRef*(mu-reference), `PionAmplitudeJet.fromReferenceValues` constructs
c=cRef/z, s=(sRef+h/2)/z^2-h/2, r=rRef/z^2 and
d=(dRef+a^2*h*cRef^2*log(mu/reference)/2)/z^2. The scale ratio in the
logarithm is dimensionless. The nonzero-contact condition and nonpole
condition on the actual scale image are explicit.

The original RG equations imply these formulas everywhere in the open
connected physical domain; conversely the reconstruction implies all four
equations there. `pion_coefficient_calculation_iff_calibrated_jet` still
recovers the entire former pointwise existential-jet contract, including the actual
scale image, openness, connectedness, interacting witness and all four
coefficient readouts. No function equality outside that domain is asserted:
an interacting test model with different negative-scale data has exactly
the same running on every positive scale. Another control rejects positivity
alone as a guarantee against a reconstruction pole.

This applies the source's reference-scale prescription to the graded jet;
it does not turn its nominal three-coupling fit into a four-parameter fit.
The shared constants remain framework data. The general `pionCoefficientJet`
constructor still builds fitted jets and characterizes whole-jet equality
when all four functions are supplied. That earlier whole-value result is
distinct from reconstruction on a physical domain. Four constrained
function-valued inputs have been replaced by four real values and a derived
flow, not four independent physical assumptions eliminated. The adapter
still has 78 fields. Nominal and graded flows, physical graph identification,
truncation validity and human semantic approval remain separate obligations.

The source route now requires `PionSubleadingCoefficientFamily`: one choice
of the reference scale and four values for the entire declared pion-scale
momentum family. The existential choices precede the momentum quantifier.
`PionCoefficientReadoutAt` exposes the same four equations once, shared by
the pointwise and family contracts. On a nonempty family the latter is
equivalent to one common calibrated running jet. Specialization recovers
the old pointwise contract at each member, and the actual source coverage
uses that specialization to derive the counterterm conclusions.

This is an explicit semantic strengthening, not an equivalence to separately
choosing couplings at each momentum. The original printed-equation-(15) amplitude
uses scale-dependent couplings, and the following fit uses one set of
reference values across momenta. A checked counterexample has two interacting
positive-scale models with different leading contacts at the reference scale:
both run correctly, but their leading amplitudes at p=1 and p=2 cannot arise
from one shared contact. The injectivity lemma uses the actual resummed
amplitude. The momentum-family selector and physical graph identification
remain inputs; no full-EFT accuracy outside that family follows. Two
transparent predicates are added, no stored fields; the 78-field interface
and its semantic review remain outstanding.

The subsequent coefficient-condition repair removes two freely chosen
verdict fields. Radiation absence now means that the radiation coefficient
family vanishes at indices 0 and 1 at every represented subtraction scale.
Completeness means that the full and with-D2 coefficient families agree at
those indices throughout the same scale family. The retained API scale
argument is not a restriction to one point. Since the omitted family is
full minus retained, its low-order vanishing is derived from completeness,
not separately supplied by `ScaleCancellationCalculation`. The latter still
requires the imported full-amplitude invariance claim. The compatibility
theorem identifies the old completeness flag with this actual meaning;
it is not an equivalence to arbitrary former verdicts.

Two Prop-valued fields are replaced by one complex coefficient family:
79 becomes 78 stored fields, not independent physical assumptions. The
definition contracts protect both retained indices, all represented scales,
and the with-D2 readout. Coefficient diagnostics permit a nonzero higher-order
residual and radiation contribution, reject a retained-order mismatch, and
show that full/retained agreement at the named scale is insufficient.
These are formal coefficient controls, not computed radiation graphs.
Graph identification, the coefficient map, physical completeness, radiation
power counting and full-amplitude invariance remain external obligations.
No convergence, full-EFT error bound or human semantic approval is inferred.
The original-source anchor is the paragraph before author-TeX label 17
(unchanged leading graphs and no radiation pions at the first correction)
and the paragraph following the pion-inclusive beta functions (computed
order versus full-amplitude invariance).

Truncated amplitudes with and without a selected interaction are separate
scale-indexed values; agreement through an index is now derived from equality
of every coefficient up to that index.
The coupled-channel lane likewise uses explicit `S -> S`, `S -> D`,
`D -> S`, and `D -> D` amplitude components, order-indexed values for
`delta_0`, `epsilon_1`, and `delta_2`, an observable-indexed
calculated-through relation, and an explicit additional-fit-parameter
relation. A `CoupledSMatrixFormulaReadout` now retains the printed
`S - 1 = i p M A / (2 pi)` relation componentwise over the momentum family,
including the four complex entries built from `delta_0`, `epsilon_1`, and
`delta_2`. The framework constructs that readout from its one nucleon mass
and one momentum family, plus the amplitude and phase-observable families.
The S-minus-identity family is now derived from the source normalization,
not independently supplied. It no longer stores a
second mass and momentum or two unrestricted kinematic representation flags.
The duplicate abstract amplitude/observable types, their arbitrary zeros and
value families, and both unrestricted representation predicates have also
been removed, eliminating eight more stored fields. All zero statements now
refer to the actual complex amplitudes and real phase functions. This is a
repair of underspecification, not an equivalence to arbitrary old predicates.
The exact contract in `tests/semantic_review/CheckKSWCoupledKinematics.lean`
retains equivalence of numerically identical readouts and checks the literal
zero definitions and the positive-mass normalization.

`coupled_readout_eq_generated_iff_normalized` preserves the entire old
five-field readout when the four retained data selections agree and its
S-minus-identity family obeys the normalization at every index. The separate
`old_coupled_formula_iff_generated_and_normalized` preserves the selected
channel/order source contract without requiring normalization elsewhere.
`displayed_coupled_formula_iff_phase_matrix` exposes the remaining conditions:
positive mass and agreement with all four phase-matrix entries. Deriving a
normalized matrix does not establish that phase relation, exact unitarity
of a truncated amplitude, or a phase branch. A nonzero-amplitude diagnostic
has the correct normalization and fails the phase relation; the existing
phase-shift controls retain the full matrix but fail the branch restrictions.
The independent result contract checks all four coupled-route exports;
the later accuracy correction below changes their common-degree interpretation.
This removes one free data family, not the physical normalization convention
or an established count of independent semantic choices. Human review is pending.

`LeadingAmplitudeDeterminesPhaseCalculation` now supplies only the displayed
matrix equation and the explicit sufficient local intervals
`-pi/4 < epsilon_1 < pi/4`, `-pi/2 < delta_2 < pi/2` at each momentum. These
intervals are our exposed representative convention, not a quotation from the
source. It no longer assumes the implication to zero phases. The theorem
`zero_amplitudes_determine_phases_on_branch` derives that implication from
the off-diagonal sine and D-wave diagonal exponential. Both the main paper
endpoint and its independently premise-aware coverage route use this proof.
No S-wave phase bound, nonzero momentum or momentum division is needed.
The contract exhibits positive-momentum zero-amplitude matrices with either
mixing or D-wave phase shifted by pi, demonstrating the branch ambiguity.
Physical applicability and the numerical leading-amplitude calculation remain
external inputs; no semantic approval is inferred from this reduction.

The normalization countermodel has positive momentum, a complete
zero-phase matrix with symmetric off-diagonal entries, and a nonzero S-wave
amplitude whose `i p M A / (2 pi)` normalization disagrees with that matrix.
It therefore retains the phase side while falsifying the amplitude side.

The opening pionless route separates the equation-(4) PDS loop calculation,
the equation-(5) bubble-chain resummation, and the subsequent S-matrix
unitarity comparison. Lean checks that resummation consumes the loop result
and that the unitarity conclusion consumes the amplitude result. A data-level
countermodel shows that obtaining the loop formula alone does not supply the
resummed amplitude.

The unitarity conclusion is no longer an assignable predicate. It retains
the actual printed equation-(5) amplitude, a real contact in the selected elastic
channel, and unit norm of `S = 1 + i p M A/(2 pi)`. The shared
`ElasticSWave` algebra derives this from the bubble quotient, including its
nonsingular denominator. The selected mass, subtraction-scale family, and
momentum family agree with the main framework's data. The phase-readout
identification is an explicit input, and `p cot(delta)` is recovered from the
inverse amplitude only when the contact is nonzero. A positive-momentum
control realizes the source formulas; a genuinely complex contact satisfies
the same bubble formula but violates elastic unitarity. The public certified
pionless route exposes the actual unit-norm equation.

The mixed-expansion atom now also contains actual complex amplitudes:
printed equation (13) has `A_-1 = -C0/D` and `A_0 = -C2 p^2/D^2`, with
`D = 1 + M C0(mu+i p)/(4 pi)`. Its readout is selected from the same mass,
momentum, subtraction scale, and real C0/C2 values as the paper framework.
`amplitudeHasKSWExpansion` is a definition of these source formulas, not
an independently assignable predicate. The original power-counting result
still supplies the order assignments separately; neither convergence of an
infinite series nor the later pion-inclusive A0 is inferred.

The checked normalized amplitudes satisfy leading elastic unitarity and
`Im f1 = 2 p Re(conj(f0) f1)`. The truncated sum has the exact optical defect
`-p epsilon^2 |f1|^2`, so nonzero first-order insertions cannot be promoted to
exact unitarity. Three new fidelity boundaries retain a correct leading term
without its derivative insertion, and the complete two-term formula without
exact truncation unitarity, and two exactly unitary resummations with the same
retained terms but different subtraction-scale predictions. The certified
mixed route exposes the actual formulas and the linearized optical relation.

Printed source numbers are used in the provenance. For compatibility,
the older public names `EquationFivePDSLoopAt` and
`EquationSixPDSAmplitudeAt` still identify printed equations (4) and (5).
Author TeX labels need not equal printed numbers: the new two-term display
has TeX label `14` but printed number (13).

The file proves the mixed resummed/perturbative expansion, a checked
paper-local adapter to the neutral
`Paradigm.EffectiveTheory.PowerCountingContext`, and a value-level adapter to
`Paradigm.RenormalizationGroup.ScaleMatchingContext`. The latter proves that
paper-local coupling running realizes generic parameter flow while exact
matching to one physical amplitude realizes universal cross-scale agreement.
Only the conjunction of an actual amplitude prediction with nontrivial
coupling running realizes a nonvacuous prediction at two distinct subtraction
scales. The file
also realizes `Framework/RenormalizedPrediction.lean` together with
Bedaque-Hammer-van Kolck 1998. Its adapter separately proves the complete
`RenormalizationRouteApplicableAt` proposition before deriving the shared
renormalized prediction. The established proposition directly contains exact
semantic selection, a nonvacuous full-amplitude prediction at distinct scales,
and cross-scale agreement. Its exact paper-local parameter-flow and
full-amplitude-matching bridges are reconstructed from those outputs. A second
adapter treats the designated physical amplitude as the physical outcome
relation for the selected scattering problem. The paper's effective-range
data matching premise supplies the explicit target and effective-description
representation relation. Together with the exact all-scale equality, these
inputs derive the stronger shared result that every scale-indexed
full-amplitude description is empirically adequate, rather than merely
mutually matched. The designated physical amplitude is also the explicit
active-prediction witness, and unequal running-coupling values supply distinct
subtraction scales, so neither an empty prediction sector nor a singleton
scale can establish physical scale independence. The file must also provide a proof-free
theory/model/world interpretation for the
selected channel and momentum. The theory is the pion-inclusive two-nucleon
EFT and the world is the selected two-nucleon scattering problem; both
bridges require effective-range data matching. Their theory/model/world
grounding theorem must use that representation input and the selected setup
without requiring RG-controlled couplings, all-scale amplitude equality, or
either established route. The final combined theorem must retain the complete
renormalization route and empirical route rather than treating mutual scale
independence, or a truncated amplitude, as a physical-system claim. The
adapter must construct a named exact model retaining every selected index,
scale map, prediction relation, setup relation, and calculation predicate.
The empirically grounded adapter must realize all eighteen shared claims,
including exact semantic selection, and its theory/model/world result must
transfer that complete vocabulary to the selected EFT and scattering problem.
The shared model's system is an explicit
`PionInclusiveScatteringSystem` carrying that channel and momentum; they may
not be hidden in predicates over `Unit`. A named retention theorem must expose
both fields, and the target-description, effective-description, and
physical-outcome relations must inspect them. This indexing correction leaves
the paper's exact equality at every subtraction scale unchanged.

The raw pion-inclusive route also realizes
`DirectStructuralRenormalizedPredictionExplanationAt` before the output-led
shared endpoint is used. A typed
`KSWRenormalizedPredictionDerivation.pionInclusiveRunningCouplingsAndScaleIndependentFullAmplitude`
token records the RG-controlled couplings and scale-independent full
amplitude. `pion_inclusive_source_derivation_makes_shared_renormalization_route_applicable`
reconstructs raw applicability from that relation, and
`pion_inclusive_running_couplings_and_scale_independent_full_amplitude_realize_source_structural_renormalized_prediction_explanation`
adds KSW provenance without consuming the established shared prediction or
ordinary explanation.

`ksw_resummed_mixed_expansion_realizes_source_sensitive_renormalized_prediction`
also composes the exact pionless-resummation and pion-inclusive-prediction
contexts without erasing either independent source explanation. Its third
typed `pionlessPdsBubbleAmplitudeFeedsPionInclusiveMixedExpansion` joining
derivation separately retains pionless validity, large scattering length,
PDS subtraction, the required bubble chain, PDS loop, bubble summation,
unitarity recovery, the obtained leading amplitude, mixed KSW expansion,
pion-inclusive running, and full-amplitude scale cancellation. The leading
PDS target is not identified with the later physical full-amplitude target.

The graded coefficient calculation derives failure of graph-V omission with
all other data fixed. Together with the supplied same-order assignments,
it establishes the declared non-subdominance condition and refutes that
scoped Weinberg-counting claim. It does not refute a mass-dependent contact
redefinition: at one fixed mass, absorbing `D2*m_pi^2` into the subleading
`C0` contact preserves the retained prediction and changes its running.
The file also retains the distinction between full and truncated scale
independence. In particular,
the full and truncated scale-cancellation theorems require the complete
pion-inclusive RG-control bundle for `C0`, `C2`, and `D2`, rather than mere
nonconstancy of those couplings. The full-amplitude result is an explicit
source-route output. The file also proves the fit's
simultaneous support and high-momentum warning, and the mixed-order
coupled-channel predictions. Lean checks that `delta_0` is calculated through
the subleading order while the complete observable set is not uniformly
subleading. The later Ordonez-Ray-van Kolck and
Epelbaum-Gloeckle-Meissner comparison earns a narrow shared
finite-order-interaction plus iterative-dynamics component, but KSW is not a
client: its nonperturbative step is amplitude-first resummation rather than
iteration of a separately constructed finite-order potential.

The coupled accuracy interface now separates common phase degree from relative
observable accuracy. Degree n corresponds to amplitude order p^(n-1) in formal
soft-scale counting, not a threshold Taylor order at fixed pion mass. The
first allowed phase degrees are 0 for delta_0 and 1 for epsilon_1 and delta_2.
Calculation availability and additional-fit requirements use this common Nat
degree instead of reusing the amplitude-order labels. The source gives all
three phases through common degree 1. Uniform relative next-to-leading accuracy
would additionally require degree 2 for mixing and the D wave, and is rejected.

This corrects a role conflation; it is not an unconditional equivalence to the
old generic-order predicates. The exact leading-background phase matrix still
supplies the phase-zero result on its stated branch. A checked first variation
of that same nonlinear matrix gives nonzero mixing and D-wave terms at common
degree 1; an affine phase-family diagnostic realizes them with actual
derivatives. This does not claim exact unitarity of a truncated amplitude or
compute the deferred nuclear corrections. The normalization, source-regime
identification and availability of the stated calculations remain inputs.
No new framework or data field is introduced; semantic review remains pending.

The cumulative coverage contract now means availability of every coefficient
through the requested common degree, including known zeros. The former freely
assignable `coupledObservableCalculatedThrough` field is replaced by individual
`coupledPhaseCoefficientAvailable` input and the explicit bounded universal
definition. No new field is added to the constructor. Coverage is downward
closed by derivation, and coverage through n+1 is equivalent to coverage through
n plus the next coefficient. An old predicate, read as the pointwise input,
is preserved at every degree exactly when it was already downward closed.
Hole diagnostics distinguish isolated knowledge from complete coverage.
The full source route now derives that the unavailable next mixing and D-wave
calculations concern degree two; this is not a physical zero statement.
Availability itself remains an external epistemic claim, not a proof that the
coefficient values or their nuclear interpretation are correct.

The coupled-channel route and Bedaque-Hammer-van Kolck 1998 also
independently realize `Framework/PostCalibrationPrediction.lean`. KSW maps
the calibration to the fitted S-wave phase and the target to the distinct
leading-order mixing angle. The adapter separately proves that the selected
target is not the fitted S-wave observable, requires no additional fit
parameter, and is calculated through the declared order. It then constructs
the context with the selected channel, fit, mixing-angle target, and common
phase degree 1 and uses its unique exact `selectedModel` carrying those paper-local
relations. It proves the model's
`SelectedPostCalibrationPredictionSemanticsAt` certificate, and consumes
that certificate in the complete shared route. Grounding uses only the exact
selected model, the large scattering length, and analogous coupled-channel
power counting; it does not assume the S-wave fit or mixing-angle prediction.
The established result is definitionally exact selected semantics plus the
direct `NonvacuousPostCalibrationPredictionAt` proposition, and reconstructs
the setup, calculation contract, and route from that endpoint. Its source
anchors are v2 pp. 8-9. The D-wave result and deferred subleading coupled
formulas remain paper-local.

The raw coupled route also realizes
`DirectStructuralPostCalibrationPredictionExplanationAt` for the exact
selected channel/fit/mixing-target/order phenomenon.
`KSWPostCalibrationPredictionDerivation.coupledSPhaseFitAndParameterFreeMixingPrediction`
retains the large-length coupled setup, fitted S-wave phase, and declared-
order parameter-free mixing prediction. Its source theorem reconstructs the
raw shared route before producing
`DirectSourceStructuralPostCalibrationPredictionExplanationAt`; it consumes
neither the established shared endpoint nor the ordinary explanation.

The opening pionless route independently realizes
`Framework/LargeScatteringLengthResummation.lean` with
Bedaque-Hammer-van Kolck 1998. The selected
`PionlessPDSTwoNucleonSystem` retains nucleon count two, the channel, and the
PDS scale; pionless validity and PDS subtraction remain explicit.
The bubble-chain requirement is separated from the PDS loop and resummation
calculations. The scale-indexed full amplitude is the resummed description,
and recovery of the PDS formula value retains the separate unitarity
calculation. Effective-range matching enters only the theory/model/world
grounding, not the technical resummation theorem.

The named pionless resummation model retains those five selected objects and
the context's five relation families exactly. The all-orders requirement is
indexed by the selected full-amplitude value, so an unrelated resummation
claim cannot satisfy it. Every route-used relation checks equality to the
selected two-nucleon system. The adapter binds that system, momentum, regime,
full amplitude, and PDS formula value in the context before deriving that
unique model; a candidate cannot choose them for itself. A named theorem
exposes the nucleon count, channel, subtraction scale, momentum, and regime
from the model. Its grounding
theorem uses only pionless validity,
the PDS choice, the large scattering length, and effective-range calibration;
it assumes neither the bubble-chain requirement nor any loop, resummation,
unitarity, route, or established-result proposition.

The shared established result is output-led: exact selection, actual
large-length setup, actual all-orders requirement, obtained full amplitude,
and recovered PDS target. Its implication-valued calculations are rebuilt by
the framework and are not fields of the endpoint. Generic grounding now
requires the selected large-length setup, so false pionless or large-length
premises cannot be hidden behind theory/world declarations.

The shared directional countermodels now retain the physical content that
motivates this adapter. A reduced readout has `Q R < 1`, `Q |a| = 1`, an
unsuppressed first omitted graph, complex bare/loop/resummed inverse values,
and the two leading scattering-length-amplitude equations. This mirrors the
v2 pp. 3-5 logic of printed equations (4), (5), (8), and (13): the PDS loop and
bubble sum are separate from effective-range recovery, an all-orders
requirement does not itself supply the sum, and a recovered target does not
reconstruct that route. The readout is a checked shared countermodel, not a
replacement for the paper-local PDS calculation.

The named
`pionless_pds_exhibits_nonvacuous_shared_large_length_resummation` theorem
projects the established v2 pp. 2-4 route to the shared model-native result:
the selected PDS system is actually in the large-length setup, its selected
full amplitude is actually required and obtained by all-order resummation,
and that amplitude actually recovers the selected PDS target. The construction
retains the exact model certificate rather than treating matching
indices as enough.

The same source-shaped inputs now realize
`LargeLengthResummationDerivationalReductionAt` directly. The source side is
the selected pionless PDS two-nucleon description with its required full
amplitude resummation; source support is the amplitude obtained from the PDS
loop and bubble sum; the reduced side exhibits the PDS target only through the
separate unitarity recovery. The adapter delegates from the applicable route
and cannot consume the established or model-native terminal resummation
result. This does not assert reduction of the pion-inclusive theory or
equivalence to the dressed-dibaryon mechanism.

The raw route separately realizes
`DirectStructuralLargeLengthResummationExplanationAt` through
`pionless_pds_inputs_realize_structural_large_length_resummation_explanation`.
Its constraint is the proof-free pionless PDS source description and its
phenomenon is the recovered resummed low-energy behavior; the theorem executes
the model-native setup, requirement, bubble sum, and unitarity route rather
than consuming an established endpoint or derivational reduction.
`pionless_source_derivation_makes_shared_large_length_route_applicable`
reconstructs that route from the typed PDS-loop/bubble-chain/unitarity source,
and
`pionless_pds_source_inputs_realize_source_structural_large_length_resummation_explanation`
retains the source-sensitive explanation. Forgetting provenance yields the
ordinary explanation, while completion of the shared behavior does not turn
it into BHvK's dressed-dibaryon derivation.

The framework's independent finite audit model now realizes the complete
large-length route, including the required and obtained resummation and target
recovery. Direct activity theorems make each selected object and each relation
family falsify the complete direct proposition, independently of exact model
equality.
This validates the shared interface without identifying its abstract finite
objects with KSW's channel, amplitude, or PDS calculation.

The singlet fit calculation returns fitted coupling-size evidence,
the calibrated retained-model readback, phase-shift agreement, and the large
subleading-to-leading ratio. The combination-only amplitude statement and
`C0D2CombinationInterpretation` are now derived from the concrete model:
distinct numerical `C0` and `D2` values have the same retained prediction
curve. The interpretation is no longer an additional input. A separate
`FitValidityInterpretation` states the authors' qualified inference from the
expected coupling sizes to channel-scoped support for the expansion. Lean
checks both inferences explicitly.

The selected subleading amplitude also realizes the shared
`TruncationAssessmentContext`. Its complete subleading calculation and good
phase-shift agreement hold in the exact selected channel, scale, momentum,
regime, and order, while the high-momentum assessment refutes remainder
control. Lean therefore derives
`EmpiricallyAdequateButUncontrolledAt`; it does not promote fit quality to a
controlled approximation.

Countermodels retain the actual physical distinctions. A positive-scale,
on-shell PDS witness satisfies the complete equation-(4) loop family and has
a nonsingular bubble denominator, but its amplitude violates printed equation (5).
The equation-(11) witness has positive mass and subtraction scale, a
nonzero scattering length and non-pole denominator, and the correct `C0`
value, while its `C2` value is wrong. The beta witnesses use the literal
`(M / 4 pi) C0^2 mu` form on two positive non-pole scales: zero coupling
satisfies the exact zero-beta equation without running, whereas a
nonconstant coupling with zero derivative fails both that beta equation and
the selected equation-(11) solution.

The remaining witnesses use numerical fit and neglected-term bounds, the
shared scale-matching context, the actual retained counterterm/leading-amplitude ratio, and
observable-indexed fit counts and calculated orders. They separate good fits
from controlled truncations, running couplings from running observables,
required scale cancellation from relative power counting, and
parameter-free predictions from uniform subleading completeness. The fit
countermodel gives two distinct `C0,D2` assignments with the same positive
`m_pi^2` combination, directly demonstrating non-identifiability. The
minimal-subtraction countermodel retains two genuinely pionless momenta but
admits ordinary MS only below the inverse-scattering-length scale. No
constant proposition, truth table, or assumed countermodel conclusion
replaces these formula, domain, and order distinctions.

## Effective-Range Reuse Boundary

KSW uses the standard effective-range expansion in equations (8)-(11) to
define the scattering length and effective range, calibrate `C0` and `C2`, and
supply boundary conditions for the pionless RG equations. This remains
paper-local `effectiveRangeDataMatched` input.

The paper is not a client of
`Framework/LowEnergyEffectiveRangeReduction.lean`. Unlike Bethe 1949 and
Blatt-Jackson 1949, KSW does not independently control a zero-energy reference
and does not calculate a selected higher-order shape correction and establish
its smallness. Its later warning that the subleading-to-leading amplitude
ratio exceeds approximately one half above 100 MeV reinforces that the fit is
not a controlled higher-order effective-range assessment. No adapter may turn
`effectiveRangeDataMatched` alone into the shared zero-energy, higher-order,
or established-reduction propositions.

`SourceMap.lean` records seven routes with original arXiv-page anchors.
`Coverage.lean` interprets every atom and proves
`RouteSemanticallyCertified` for every route. The explicit-pion,
scale-cancellation, and singlet-fit certificates consume certified
predecessor outputs through the route dependency graph.

The semantic route boundary is now uniformly premise-aware. The pionless
loop, bubble sum, unitarity, RG matching, mixed expansion, explicit-pion
outputs, scale-cancellation outputs, fit conclusions, and coupled-channel
predictions are all rebuilt from their exact `ClaimsHold` premise lists.
The scale-cancellation calculation, fit setup, fit calculation, validity
interpretation, truncation assessment, and the parenthetical
`C0 + D2 m_pi^2` interpretation remain independent source contracts rather
than being manufactured by predecessor certificates. The whole-graph theorem
starts from raw paper-local inputs and constructs all seven routes in source
order; it accepts no finished route certificate as a physics premise.

## Non-Goals

- evaluating the loop integrals inside Lean;
- proving the effective-range expansion;
- treating use of effective-range calibration data as an independent
  derivation of the controlled Bethe/Blatt-Jackson reduction;
- reconstructing the Nijmegen partial-wave analysis;
- proving convergence of the KSW expansion;
- importing later assessments of KSW convergence into the 1998 argument;
- supplying the coupled-channel formulas explicitly deferred by the paper;
- treating deuteron properties, inelastic channels, other partial waves, or
  the `N`-body problem.

Each omitted mathematical, numerical, or physical calculation has a named
proposition and appears as an explicit theorem hypothesis where used.

## Acceptance

- The original PDF and author TeX are archived and source-audited.
- `routes_have_exact_predecessor_graph` fixes the direct KSW route graph,
  and `all_routes_are_semantically_realizable` rebuilds its transitive
  closure from raw paper-local inputs.
- Pionless PDS, mixed power counting, explicit pions, scale accounting,
  empirical fit, and coupled-channel routes terminate in checked theorems.
- PDS loop subtraction, bubble resummation, and the unitarity comparison remain
  separate calculation obligations with checked dependencies.
- Those obligations construct the complete shared
  large-scattering-length-resummation route before its established and
  grounded conclusions are invoked.
- The shared model retains a named two-nucleon PDS system, and its retention
  theorem exposes the count, channel, subtraction scale, momentum, and regime.
- The named pionless adapter exhibits the direct nonvacuous shared
  resummation result at that exact retained model; implication-valued
  calculations without the large-length setup do not count as completion.
- The PDS loop, all-orders bubble sum, and unitarity calculation also realize
  the shared nonvacuous derivational reduction before the established
  resummation endpoint is formed. A recovered target without the selected
  source setup is not a reduction.
- The same raw PDS route realizes ordinary structural explanation of the
  recovered resummed behavior, while the typed
  PDS-loop/bubble-chain/unitarity source realizes the source-sensitive
  explanation without consuming established resummation or derivational
  reduction.
- The source-sensitive explanation exposes KSW provenance and forgets to the
  ordinary explanation; completed recovered behavior cannot manufacture that
  provenance or identify it with BHvK's dressed-dibaryon route.
- The grounded resummation certificate transfers every retained shared setup,
  all-orders requirement, calculation, recovered-amplitude, and established
  result claim to the selected EFT and represented two-nucleon scattering
  problem.
- Large scattering length, subtraction regime, resummation, perturbative
  corrections, and counting orders remain explicit.
- The natural-length and large-length minimal-subtraction regimes form a
  separate checked route; the promised restricted ordinary-MS range is not
  left as an unused predicate.
- Full and finite-order scale independence remain distinct.
- Running couplings and invariant physical amplitudes have value-level,
  proposition-valued semantics and realize universal matching, witnessed
  distinct-scale prediction independence, and physically grounded scale
  independence as separate claims.
- The complete shared renormalization-route applicability proposition is
  proved separately and consumed by the final shared realization.
- The pion-inclusive route realizes ordinary and source-sensitive structural
  renormalized-prediction explanations; the typed KSW running/full-amplitude
  source reconstructs raw applicability instead of being inferred from the
  completed shared endpoint.
- A named post-calibration certificate transfers every retained coupled-mixing
  prediction claim after the selected S-wave calibration.
- The coupled-channel route exposes the printed complex S-matrix relation as
  a separate source claim; zero mixing and D-wave phase depend on that claim
  and on the leading vanishing amplitude components.
- The coupled-mixing route projects to a direct nonvacuous post-calibration
  proposition; the shared finite witness and vacuity countermodel prevent a
  parameter-free implication without setup from counting as a prediction.
- Exact beta-function equations, explicit running solutions, and nontrivial
  running are distinct propositions.
- Empirical support, approximation warning, mixed observable orders, and
  deferred calculations retain their epistemic status.
- The numerical singlet-fit calculation does not contain its own validity
  interpretation.
- The singlet-fit route retains the computed-order `C0 + D2 m_pi^2`
  amplitude scope and derives non-separate parameter meaning only through its
  explicit source-mapped interpretation bridge.
- The parameter-free coupled prediction retains the completed S-wave fit as
  part of its proposition, so “after fitting” is not merely a label.
- The checked shared empirical-boundary witness retains zero calibration and
  target-calculation residuals, predicted/observed target values one and
  zero, observation tolerance and truncation allowance `1/10`, and the
  lower-order target scope. KSW v2 pp. 8-9 therefore establishes an unfitted
  prediction without implying agreement or uniform subleading completion;
  the discrepant target value is a countermodel, not a reported data point.
- Every claim and step has a primary-source anchor and semantic realization.
- All active policy, build, formal-logic, and axiom audits pass.
