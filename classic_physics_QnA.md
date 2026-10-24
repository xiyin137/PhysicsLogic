# Classic Physics Paper Q&A

These are physics questions, not paper-trivia questions. Each targets a
subtle logical move that is easy to flatten into a textbook slogan unless one
has read the primary source carefully.

## 1. Particle number in an expanding universe

**Question.** In a time-dependent expanding spacetime, why is diagonalizing
the instantaneous Hamiltonian not automatically the correct way to define
physical particles? What kind of criterion can replace it?

**Answer.** The field is interacting with an external, time-dependent
gravitational background, so the instantaneous Hamiltonian does not describe
an isolated system. Its diagonal basis can assign an infinite particle
density. A physically motivated number operator should instead have
nonnegative integer spectrum, reduce to the ordinary static number operator
when expansion is stopped slowly, and be measurable by an apparatus that is
approximately static-like. Among operators with those properties, one can
select the one whose time variation is minimized, with higher derivatives
minimized successively if ambiguity remains.

*Primary-source insight: Parker 1969.*

## 2. Squared amplitudes and collision probabilities

**Question.** Why does a squared wave amplitude not, by itself, already mean
"the probability of a scattering outcome"?

**Answer.** Several logically distinct bridges are needed. In a normalized
discrete expansion, a squared coefficient can be interpreted as an ensemble
frequency for stationary states. Passing to a continuum requires a separate
mean-normalization and momentum-cell argument. Scattering then requires
asymptotic channel or directional analysis, a calculation of the relevant
weight, and a physical interpretation connecting that weight to particle
frequency or outcome probability. The same algebraic shape, such as
|amplitude|^2, can therefore play different physical roles.

*Primary-source insight: Born 1926.*

## 3. Protection of a supersymmetric index

**Question.** Why can a supersymmetric index stay unchanged when coupling,
volume, or other continuous parameters are varied, even though the detailed
spectrum changes? When can this reasoning fail?

**Answer.** Positive-energy bosonic and fermionic states pair under
supersymmetry and cancel in the graded trace, while unpaired zero-energy
states contribute to the index. Continuous deformations can rearrange paired
states without changing the difference of unpaired states. The argument can
fail when the spectrum is not effectively discrete: flat directions or a
continuum can let states escape to infinity, producing boundary
contributions. Then one needs a regulator, a lifting deformation, or an
independent analysis of the asymptotic region before using the index.

*Primary-source insight: Witten 1982.*

## 4. Massless monopoles and dual variables

**Question.** Why does a point where a magnetic monopole becomes massless
require a change of low-energy variables rather than merely adding a light
field to the original electric description?

**Answer.** A monopole is magnetically charged relative to the original
electric photon. A local low-energy Lagrangian for that light degree of
freedom uses the dual photon, in which the monopole is electrically charged.
States with mutually nonlocal electric-magnetic charges cannot all be
represented as ordinary local fields in one duality frame. Thus a singular
point is not merely "a light particle appears"; it also selects the local
variables in which that particle can be coupled consistently.

*Primary-source insight: Seiberg and Witten 1994.*

## 5. Fractional charge from flux insertion

**Question.** How can inserting one flux quantum into a fractional quantum
Hall fluid create an excitation of charge e/m even though no fractionally
charged electron was added?

**Answer.** Flux insertion changes the many-electron wavefunction by a factor
that creates a localized defect. In the plasma analogy, that factor is a test
charge, and screening expels a fraction 1/m of an electron charge from its
neighborhood. The same charge can be recovered from the rigid shift of
occupied orbitals. The quasihole argument is controlled by screening and
counting; the analogous quasielectron construction is less controlled because
its trial wavefunction is only approximate.

*Primary-source insight: Laughlin 1983.*

## 6. Locality and predetermined responses

**Question.** Why do locality plus perfect anticorrelation push a hidden
variable model toward predetermined responses for a shared measurement
setting?

**Answer.** If the outcome on one wing cannot depend on the remote setting,
then each wing's conditional response is fixed by its local setting and the
shared hidden state. Perfect anticorrelation for equal settings leaves no room
for both wings to retain independent stochastic freedom on a set of hidden
states of nonzero weight: the conditional probabilities must collapse to
compatible zero-or-one responses almost everywhere. The later inequality is
therefore not merely about correlations; it uses the stronger local response
structure forced by the perfect-correlation premise.

*Primary-source insight: Bell 1964 and the EPR logic it sharpens.*

## 7. Global symmetry versus gauge symmetry

**Question.** Why does a local gauge symmetry not automatically give an
ordinary independent conserved charge in the same way a global symmetry does?

**Answer.** A global continuous symmetry yields an on-shell conservation law
for a current. A local symmetry with arbitrary functions instead yields
differential identities among the Euler-Lagrange equations. The associated
current can be "improper": a combination of equations of motion and a
superpotential or boundary term rather than an independent bulk conservation
law. A genuine charge may still arise after boundary conditions and a global
subgroup are specified, but it is not supplied by gauge redundancy alone.

*Primary-source insight: Noether 1918.*

## 8. Reciprocity is stronger than positive entropy production

**Question.** Why does nonnegative entropy production not by itself prove
L_ij = L_ji for linear transport coefficients? What changes when variables
are odd under time reversal or a magnetic field is present?

**Answer.** Entropy production constrains the symmetric part of the response
matrix to be positive, but it does not eliminate an antisymmetric part.
Reciprocity needs microscopic reversibility, expressed through regression of
fluctuations or detailed balance. If the paired variables have time-reversal
parities epsilon_i and epsilon_j, the relation acquires the factor
epsilon_i epsilon_j; with a magnetic field or rotation, the reversed
experiment also reverses that time-reversal-odd background.

*Primary-source insight: Onsager 1931 and the Onsager-Casimir refinement.*

## 9. Homogeneity does not imply a static cosmos

**Question.** Why do spatial homogeneity and isotropy fail to force the
universe to be static?

**Answer.** Those symmetries constrain each spatial slice to have constant
curvature, but they do not require the curvature radius of the slice to be
time-independent. Einstein's equations can therefore reduce to equations for
a time-dependent scale or curvature radius. A stationary branch is possible,
but so are nonstationary branches with expanding or contracting spatial
geometry. The logical lesson is that maximal spatial symmetry fixes the form
of space, not the absence of time evolution.

*Primary-source insight: Friedmann 1922.*

## 10. Collisionless damping without dissipation

**Question.** How can an electric field in a collisionless plasma damp even
though the microscopic Vlasov dynamics is reversible and has no collisional
entropy production?

**Answer.** Particles with different velocities fall out of phase with the
collective field. The macroscopic field decays because its coherent velocity
moments cancel, while the distribution develops increasingly fine structure in
velocity space. The damping is therefore phase mixing, not friction. The
analytic continuation used to select the damped response encodes the initial
value problem; it does not turn the underlying reversible dynamics into a
dissipative microscopic law.

*Primary-source insight: Landau 1946.*
