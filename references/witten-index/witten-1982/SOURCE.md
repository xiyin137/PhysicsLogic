# Witten 1982 Source

E. Witten, *Constraints on Supersymmetry Breaking*, Nuclear Physics B 202
(1982), 253-316.

- DOI: `10.1016/0550-3213(82)90071-2`
- INSPIRE record: `11722`
- Report number: `PRINT-82-0163 (PRINCETON)`
- Local PDF: `witten-1982.pdf`
- Downloaded from:
  `http://web2.ph.utexas.edu/~vadim/Classes/2025f/Witten1982.pdf`
- SHA-256:
  `033feb813cafa8150c446d2a3776826d206c19146eac739fefa96859fe3cd4a3`

The local file is a verified 64-page copy of the original article, beginning
with journal page 253 and ending with journal page 316. No TeX source is known
to be available.

## Operator and Trace Refinement Review

The 2026-08-22 refinement reread section 2 and the opening of section 3.
The normalized Hermitian charge has Q^2 = H. Positive-energy partners use
Q/sqrt(E); zero-energy states are annihilated instead. The grading is
(-1)^F, not a declaration that arbitrary particle number is conserved.
Finite spatial volume is not finite-dimensional Hilbert space. The regulated
index is the unnormalized supertrace, not its division by the partition
function. The deformation argument retains control of large-field behavior
and the exclusion of states entering from infinity.

The Lean refinement states trace summability and a complete paired Hilbert
basis as explicit representation inputs. The logarithmic spectrum and the
finite three-state example test those interfaces; neither is attributed to
the physical Yang-Mills spectrum. This review does not claim a fresh reading
of every page. The archived original PDF is unchanged.

## Momentum and Rotation Review

The 2026-08-22 follow-up reread section 2, journal pp. 255-256. The bound
E >= |P| concerns actual spectral momentum. Its zero-energy restriction is
to the joint momentum kernel, not the locus of zero expected momentum.
Only after that restriction does the paper use the normalized single
Hermitian charge with Q^2 = H. The finite-volume grading is the fourth
power of an actual ninety-degree rotation, with no assumed infinitesimal
J_z. The selected torus geometry must admit that rotation.

The Lean refinement now encodes the joint operators, common domains,
complete spectral basis, finite rotation, spin cover, spatial covariance,
and rest-domain intertwining. It derives zero-mode and parity-subspace
preservation and connects the physical full-space vacuum to the regulated
index route. Constructed finite models test the distinction between mean
and sharp momentum, grading convention and physical rotation, and preserved
zero modes and preserved thermal trace. No new primary artifact was
introduced; the original PDF and its hash remain unchanged.

## Four-Charge and Dynamical-Symmetry Review

The next 2026-08-22 reading compared Witten 1982, section 2, pp. 255-256,
with Witten 1981, section 2, pp. 515-516. The 1982 algebra is explicitly
restricted to P = 0: each properly normalized charge squares to H and
distinct charges anticommute. The author then selects any one charge for
pairing and notes that the multiplet for all charges may be larger.

The 1981 energy sum uses a different normalization. On the same rest
domain, halving the 1982 charges reproduces an unweighted sum-square H.
This comparison does not identify each global charge square away from rest
with H/4 or claim a unique charge-basis identification between the papers.

The Lean family now captures the four-charge rest algebra and its common
vacuum kernel. A seven-state constructed model contains a genuine four-state
positive-energy Clifford multiplet and a proper five-state rest sector.
A separate Hamiltonian-rotation commutation condition suffices for the
additional vacuum-orbit conclusion. It is not required for the nonzero-index
existence implication; preservation of the vacuum sector does not make
each vacuum vector invariant. These dynamical distinctions are explicit
logical audits, not additional claims that the paper proves the full
super-Poincare representation. Both archived primary PDFs are unchanged.

## Large-Field And Scalar-Kernel Review

Re-read and visually checked pp. 259-260 on 2026-08-27, including equation
(7), `V(phi)=(m*phi-g*phi^2)^2`, and the additional minimum at `phi=m/g`.
The source distinguishes changing large-field asymptotics from a gentle
perturbation of a fixed theory. The Lean diagnostic now proves failure of
a uniform bound on low-potential-energy configurations near zero coupling.

A separately specified one-dimensional differential supersymmetric model
uses this polynomial factor. It computes actual square-integrable complex
zero-mode spaces and their graded dimension difference; it does not assign
index values or an escaping-state flag. The computed one-to-zero change is
not attributed to the four-dimensional theory in the paper. Self-adjoint
closure, regulated-trace identification, and the interpretation of a
classical minimum as a localized quantum state remain separate obligations.
The archived original PDF is unchanged.

## Periodic Graded-Counting Review

The 2026-09-30 scoped audit reread pp. 255 and 293-299 and visually checked
the archived page images at journal pp. 294 and 296. Page 294 gives the
alternative SU(2) branch index -2. Page 296 prints (-1)^(r+1)(r+1) for the
V multiplet, although its stated spin is r/2; at rank one the printed
expression instead gives +2. This is visible in the original, not an OCR
substitution. The Lean literal printed formula is unchanged and is not
presented as a silently corrected expression or an author-approved erratum.

The revised route separates component/spin geometry, reported common grading,
and the physical spin-grading identification. Its imported quantization
contract supplies finite graded sums. Lean derives their values and common
magnitude N without the disputed exponent. The proper Faddeev-Popov measure
is deferred on p. 293, with index measure-independence expected; this audit
does not discharge that obligation. The finite-volume ground-energy limit
on p. 255 is not an automatic transport of a normalizable vector to infinite
volume. The chiral-vacuum discussion remains interpretive. This is not a
fresh review of all 64 pages or a human semantic approval. The PDF is unchanged.

## Joint Gauge-Constraint and Rank-One Operator Audit

The 2026-09-30 follow-up reread pp. 291-296 and visually checked journal
pp. 292 and 294. On p. 292 the independent Cartan shifts have period
2*pi/L; Gauss' law requires their invariance because these nonabelian
transformations are identity connected. Equations (67)-(68) give the
residual global gauge transformation and simultaneous reversal of all
three Cartan coordinates and both fermion modes. The constraint applies
to the total state, not just a scalar bosonic factor.

The new rank-one finite operator realization computes the two creator
matrices, their CAR, occupation operator, residual Weyl action, Hermitian
fixed-space projector, and projected grading trace. Page 294's +2/-2
alternatives are computed without using the disputed p. 296 exponent.
The empty-state character is unresolved in this approximation, not freely
selectable in the full physical gauge theory. The periodic odd-sine profile
is a constructed gauge-kinematic control, not a source claim that it has
zero energy. It demonstrates why the constant bosonic ground-state sector
must be identified separately.

The full SU(2) no-breaking route retains an explicit physical trace
identification with the finite projector. This does not prove the proper
gauge measure deferred on p. 293, construct the full SYM Hilbert space,
establish the general SU(N) quantization, or transport a normalizable
vacuum to infinite volume. The original PDF is unchanged; this automated
source audit is not a human semantic approval.

## SU(N) Rank Specification Consolidation

On 2026-09-30 reread and visually checked journal p. 295, including the
diagonal SU(N) Cartan algebra, rank N-1, permutation Weyl action, equation
(72)'s fermion modes, and equation (73)'s constant bosonic ground state.
The periodic interface no longer stores an arbitrary SU rank function.
Its derived rank is N-1; the former rank equation is exactly equivalent on
positive colors, and the complete argument retains N>=2 and every physical
zero-mode and gauge-identification input. This is a source-specific numeric
normalization, not a proof of the rank of an independently modeled Lie
algebra or equivalence to all old unrestricted readouts. The proper measure,
state completeness, and unresolved Weyl character remain separate obligations.
The archived PDF is unchanged; this audit is not human semantic approval.

## Explicit Energetic Large-Volume Audit

On 2026-09-30 reread and visually checked journal p. 255 in the original PDF.
Zero ground energy at every finite V gives zero energy in the large-volume
limit under that energetic limiting interpretation. The converse is not
valid: positive E(V) can vanish as V grows. The source separately mentions
E(V)/V as more pertinent; it does not license silently identifying density
with total energy or transporting a normalizable vacuum vector.

The complete SU(N) refinement now exposes positive cofinal physical volumes,
a proper filter, normalized real energies and actual ground-energy convergence.
Its eventual-volume and epsilon-energy characterization is checked in Lean.
The generic closure implication is derived from this stronger meaning, not
claimed equivalent to it. A reciprocal-energy diagnostic realizes the failed
converse with actual real convergence rather than assigned Boolean properties.
It is not attributed to Witten as a SYM spectrum or Appendix A theory.
The existing gauge/trace/quantization obligations remain. The source PDF is
unchanged, and this automated audit is not human semantic approval.

## General Cartan State and Weyl Interpretation Audit

On 2026-09-30 reread and visually checked original journal pp. 295-296,
including both footnotes. The diagonal Cartan is traceless, rank N-1;
the SU(N) Weyl group permutes all N diagonal entries and must act trivially
on physical states because these gauge transformations are identity-connected.
Equation (72) has two spin components per Cartan direction. The unnumbered
U/V expressions on p. 296 use the spin epsilon and Cartan epsilon contractions.
The empty-state trivial versus determinant Weyl character is left unresolved.

The exterior-algebra interpretation now represents these states and the
induced Weyl constraint. Candidate independence and complete fixed-space span
are imported mathematical classification, separately from identifying the
physical regulated SYM index with the fixed-space parity trace. Proper gauge
measure and constant-boson zero-energy reduction are not proved by this model.
Its derived V exterior parity is (-1)^r. The incompatible printed exponent
on p. 296, rank-one -2 on p. 294, and spin-r/2 interpretation remain visibly
distinct; no author-approved correction is claimed. The SU(3) frame and
single-fermion exclusion are constructed diagnostics, not new source results.
The original PDF is unchanged. This source audit is not human semantic approval.

## Canonical Integer-Index Audit

Reread original pp. 258-260, especially Eq. (4), the regularization paragraph
and the subsequent operator-index and large-field discussion. The source
calls the zero-state difference a useful definition, because the unregulated
parity sum is not absolutely convergent. This supports deriving the periodic
integer readout from the same spectral zero-state sectors, rather than
storing it independently. Under retained positive-beta convergence, its
unnormalized trace equality is proved, not imported. The exact comparison
admits a separately reported integer if and only if it matches that value.
It does not preserve inconsistent old reports or identify the model with a
physical SYM spectrum. Cartan classification, proper measure, approximation,
quantum representation, protected transport and limit assumptions remain.
No normalized thermal expectation, Fredholm realization or zero-beta
interchange is substituted. The original PDF is unchanged and no human
semantic approval is recorded.

## U-Tower Readout Consolidation Audit

Reread the creation-word, U/V and invariant-state passages on original
pp. 295-296, and the separate axial-charge discussion on p. 297. U contains
two creators and V contains rank-many; their exterior degrees are derived
from these expressions rather than stored freely. Only nonzero states have
a creation-number reading. The normalized U-tower stores length and axial
charge, with a kernel-checked comparison to old readouts on represented
levels and the top endpoint. The statement is not unrestricted equality of
legacy records. A derived successor label is not operator nilpotence.
The independent operator-support and axial-charge constraints are retained,
as are physical trace identification and the source-printed V-sign discrepancy.
The original PDF is unchanged; no human semantic approval is recorded.

## Periodic Energy-Scale Interpretation Audit

On 2026-09-30 reread and visually checked original pp. 291-295, including
the proper-measure footnote. Page 291 states the
discarded nonzero-momentum threshold `2 pi/L`, the Born-Oppenheimer analogy,
and a zero-mode characteristic scale smaller by `g^2`. Equation (70) on
p. 293 prints `g^2/V sum pi_i^2`, with `V=L^3`; the rank-one coordinate has
period `2 pi/L`. The general Cartan Hamiltonian is Eq. (73) on p. 295.
General SU(N) requires the cocharacter lattice in the selected Cartan frame:
period vectors `(2 pi/L) B` have reciprocal Fourier momenta `L B^(-T) n`,
not spatial momenta `2 pi n/L`. A rectangular orthonormal lattice is not
silently assumed. Matching the basis to all integer diagonal generators is
an explicit imported condition in physical trace identification. The
quadratic Cartan energies have characteristic scale `g^2/L`.
That statement concerns a characteristic scale, not an upper bound on every
Cartan excitation. The formal bounded-window result and high-Fourier-level
diagnostic make that distinction explicit. No new numerical tolerance or
rigorous approximation-error claim is attributed to the author. Physical
spectrum identification, completeness and proper measure remain obligations.
The PDF is unchanged; this audit is not recorded human semantic approval.

## Selected Chiral-Vacuum Review

Re-read original pp. 297-298. The chiral condensate is a QCD-motivated guess;
the identification of finite-volume zero modes with infinite-volume chiral
vacua remains qualified. The refined symmetry adapter requires the state's
color number to match the law and retains the condensate premise separately
from orbit admissibility. The actual modular phase successor is proved
functional and closed on the selected family. This does not derive the
condensate or strengthen the original vacuum interpretation. The archived
original PDF is unchanged.

## Spectral Cancellation Consolidation Review

Reread original pp. 255-259, including the zero-momentum restriction,
normalization of a positive-energy superpartner, unpaired zero states and
the p. 258 footnote. Equation (4) is explicitly a useful definition rather
than an absolutely convergent unregulated trace. The footnote uses any
positive beta, not a normalized thermal expectation.

The complete periodic core now uses its existing explicit paired spectral
sum instead of four unrestricted spectral predicates. Both reported
zero-mode counts and the reported index must identify the same spectrum
and regulated sum. Summability at all positive beta and a positive selected
regulator remain explicit requirements; finite sublevels and pairing do not
imply them. The existing logarithmic diagnostic retains that distinction.
Beta independence and the count/trace equality are derived, removing the
formerly separate cancellation premise from the complete general-N route.
This is a refinement, not equality with arbitrary old predicate assignments.
Physical identification with SYM, the complete operator basis and ultraviolet
existence are not established. The PDF is unchanged; no human approval is
recorded by this source audit.

## Large-Field Criterion Review

Reread original pp. 259-260, including the operator-index discussion,
Hilbert-space perturbation qualification, ultraviolet proviso and equation
(7). The source's no-larger-terms rule is represented as a directional
affine bound on an explicitly supplied large-field energy along one selected
parameter path. Coefficient, energy offset and field radius are existential
witnesses, not source numerical constants. Nonnegative and strictly positive
witness presentations are kernel-equivalent for the fixed readout.

The p. 259 qualification excludes eigenvalues disappearing as well as
appearing. The previously one-directional state-exclusion condition was
incomplete. It now applies both to the selected path over the closed unit
interval and to that same path with the parameter reversed. Supersymmetry
preservation also takes this actual restricted path, not merely endpoint
labels. Endpoint reversal and double reversal are checked in Lean. These
quantum predicates remain schematic obligations, not definitions of an
operator domain or a proof of continuous quantum eigenvalue motion.

The same equation-(7) energy in the existing differential model fails this
bound on the zero-to-positive-coupling path, while removing the quartic term
satisfies it. The reverse path nevertheless changes the already computed
normalizable graded kernel index. This demonstrates insufficiency of
classical directional order control and pointwise graded continuity, not a
counterexample to Witten's fully qualified quantum statement or independence
of the complete SYM assumptions. Quantum operator-domain control, state
exclusion, supersymmetric ultraviolet existence and index transport remain
separate open obligations. The original PDF is unchanged; no human semantic
approval is recorded by this source audit.

## Joint Gauge-Profile Specification Review

Reread original pp. 292-296: the periodic gauge shifts and residual Weyl
transformations constrain the total coordinate-dependent fermionic state.
The constant bosonic ground state is selected using the approximate
Hamiltonian; it is not a consequence of gauge invariance alone. General SU(N)
Weyl transformations permute N diagonal eigenvalues. The proper gauge measure
is explicitly deferred in the p. 293 footnote.

The revised trace uses joint profiles with that cocharacter periodicity and
simultaneous coordinate pullback/fermion action, restricted separately to
constant profiles. Its exact linear equivalence with the former fermionic
trace is checked, including pointwise exterior parity. This is a kinematic
specification and a preservation result, not a construction of the SYM
Hilbert space or a proof of the approximate reduction. No gauge-package field
or independent physical obligation was eliminated by that first change.

Reread pp. 292-296 for the subsequent typed gauge-action correction. Global
Gauss invariance is imposed on identity-connected gauge transformations of
the total quantum state. The source periodic shifts pull back coordinates
by the inverse shift; Weyl representatives are connected gauge
transformations, not a stipulated group-homomorphic lift of the permutation
group. The formalization now derives the two previously imported inference
arrows from this data. Its quantum-to-Cartan covariance is exposed as an
additional restriction/quantization boundary in the trace premise, not
silently derived from abstract Gauss invariance. An inhabited nonzero
SU(3) exterior-state diagnostic rejects that false inference. This is a
fidelity correction, not equivalence with arbitrary former predicate
assignments, a full SYM representation, or a demonstrated reduction in
independent semantic review burden. The new readout's data and instances
remain in review scope. The original PDF is unchanged; source audit and
compilation are not human semantic approval.

## Classical Flat-Connection Specification Review

Read and visually checked original pp. 299-300 in full, including the
faithful-representation footnote and Eqs. (75)-(77). The claimed classical
output is a periodic gauge transformation to constant Cartan fields, not
necessarily to zero. Path-independent covering-space parallel transport,
commuting holonomies and Cartan reduction are the source's construction.

The revised interface states that output for all differentiable, periodic
Hermitian traceless SU(N) matrix potentials with zero spatial curvature.
It fixes the Hermitian convention D=d-iA and its gauge action. Strictly
periodic determinant-one unitary transformations are required. The
dimensionful target potentials are not identified by definition with the
dimensionless holonomy logarithms in the printed construction. The global
classification, including its analytic and topological construction, remains
an explicit imported calculation. Classical gauge periodicity does not
settle identity-connectedness or a quantum theta sector.

Diagonal constants are checked to be flat. Constant noncommuting Pauli
potentials provide a nonempty periodic SU(2) field example with nonzero
curvature; this is our diagnostic, not a source calculation or full SYM
spectrum. The archived PDF is unchanged. This audit is not recorded human
semantic approval and does not establish a manageable complete review scope.
