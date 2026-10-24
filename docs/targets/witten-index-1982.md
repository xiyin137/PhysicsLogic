# Witten Supersymmetric Index

## Primary Source

- E. Witten, *Constraints on Supersymmetry Breaking*, Nuclear Physics B 202
  (1982), 253-316.
- `references/witten-index/witten-1982/witten-1982.pdf`: verified 64-page copy
  of the original article, archived from the University of Texas at Austin.
- SHA-256:
  `033feb813cafa8150c446d2a3776826d206c19146eac739fefa96859fe3cd4a3`.
- `references/witten-index/witten-1982/inspire-metadata.json`: bibliographic
  metadata. No author TeX source is available for the 1982 paper.

Witten's 2000 TeX and PDF are retained only as later clarification. The
formalization and source map use the original 1982 paper, especially sections
2, 7, and 8.

## Target

### Current Complete Review Entry

`PeriodicIndexData.actual_cartan_states_give_normalized_periodic_vacua_and_unbroken_limit`
is the primary complete ordinary-periodic general-N review theorem. It has
thirteen physics-input positions. Its calculation input contains
`PeriodicZeroModeFermionicData`, including equations for the actual U/V operators:
the approximate bosonic mode count and
the rank relation are derived from the other inputs, not requested again.

The complete conclusion now includes the substantive p. 297 multiplicity:
at each periodic finite volume there is a family indexed by `Fin colors`
of actual domain vectors, orthonormal in the represented Hilbert space,
each a normalized charge-annihilated zero-energy ground state. This strengthens
the previous existence-of-one-vacuum conclusion without a new physics input.
Trace cancellation and protected transport identify the full integer index
with the calculated value, not merely a nonzero integer. The bound
`|b-f| <= b+f` permits selecting N distinct zero modes from that same basis.
The conclusion is at least N, not exactly N: extra cancelling bosonic and
fermionic zero modes are not excluded. No identification with infinite-volume
chiral vacua or convergence of these vector families is inferred.
It keeps the U/V calculation, physical trace
identification, protected transport and the same-box cofinal limit, while
connecting each volume's spectral labels to an actual Hilbert basis and
Hermitian charge. Its ground-energy input is an infimum over unit-norm
vectors in that charge domain; attainment is derived, not supplied. The older
twelve-input candidate-spectrum theorem remains a compatibility result.
Paragraphs below describing its twelve inputs refer to that weaker scope.
In the represented-state primary, finite-volume setup now requests only
supersymmetry-preserving boundary setup, a positive regulator and
heat-weight summability at every positive beta. The integer index is the
difference of this same spectrum's zero-state counts, not a second family;
its unnormalized trace equation is derived. The older
setup is kernel-equivalent to these inputs under the already required
operator representation: positive pair energies are its existing clause,
and one convergent positive-beta heat trace implies finite energy sublevels.
For energy below a cutoff, the heat weight is bounded below by the positive
constant `exp(-beta * cutoff)`, so infinitely many such levels cannot have a
summable heat trace. This removes two repeated conditions from the selected
input specification, not two record fields or two established independent
semantic choices. All-positive-beta convergence remains an input. The
logarithmic tower still rejects the converse from finite sublevels to trace
convergence; no finite Hilbert-space dimension or uniform volume gap is
claimed. The exact comparison is
`represented_periodic_setup_iff_boundary_and_convergent_heat_weights`.
The single-charge argument follows original pp. 255-257. A full physical SYM
construction, self-adjoint closure, four-charge/spacetime interpretation and
an infinite-volume vacuum vector are not proved. Human semantic review is
pending; the stronger signature exposes an additional obligation rather than
demonstrating a smaller independent validation burden.

### Derived U/V Independence

Original pp. 295-296 distinguish two Pauli-spin components per Cartan
direction, the U-power tower and the symmetric V spin multiplet. The complete
first used `SourceNonzeroStateClassification`: every explicitly constructed
candidate is nonzero, and their span equals the full Weyl-fixed space.
The current operator input already includes candidate nonvanishing, so the
primary's further classification input is just full-space span equality.
The old classification predicates remain for compatibility.

Scaling just the second spin component acts on candidate k by `scalar^k`
in either branch. At scalar 2 those eigenvalues are distinct, so Lean derives
linear independence from the actual pointwise nonzero vectors. The V
components all have total creation number r; that number alone does not
distinguish them. Arbitrary complex scalars are an algebraic weight test,
not a claim of physical unitarity or a new quantum spin observable.

`source_state_classification_iff_nonzero_candidates_and_complete_span`
is an exact equivalence for the existing U/V family, requiring no new validity
or classification premise. The complete theorem consumes this derivation;
its conclusion and thirteen physics-input positions are retained. No record
field was removed by the independence-only step. The full-space span equality, nonzero vectors,
physical trace identification, proper gauge measure, approximation and
transport remain external inputs. A nonzero actual gauge-singlet vacuum
given duplicate labels is not linearly independent, so the replacement is
not valid for arbitrary nonzero families. This is a Fock diagnostic, not a
Yang-Mills spectrum. Human semantic review and manageable complete scope
remain unestablished.

The representative periodic gauge readout still contains one real coordinate
and one real-valued wavefunction. Its periodicity is not a full specification
of all multi-Cartan complex physical profiles. That limitation is not used to
silently replace the full Gauss-law or Weyl interpretation obligations.

### Actual Operator Equations

The original p. 296 statements now occur in `CartanFock.SourceOperatorAlgebra`
as equations in the same complex exterior algebra used for the physical trace:
nonzero U powers and V components, `U^(r+1)=0`, both mixed products zero,
every spin-resolved product of V tensors proportional to `U^r`, and zero
cubic contractions for symmetric Cartan coefficients. Every V pair has its
own existential complex coefficient, which may be zero. A checked actual
rank-one example has nonzero V but zero self-product; a support label for
an undifferentiated `V^2` cannot capture these spin-dependent relations.

The independent `cartanZeroModeOperatorReadout` function is removed from
both `PeriodicIndexData` and its legacy extension. The old table definitions
and their label-only diagnostic tests have now moved out of the active package
to `deprecated/paper-controls/Witten1982OperatorSupport.lean`, not specifications of
actual products in the main argument. The source-map interpretation now
uses the actual algebra input. This is a stronger fidelity repair, not a
kernel equivalence with arbitrary old support tables.

Under the actual algebra input,
`source_operator_algebra_reduces_classification_to_complete_span` proves
the exact remaining classification obligation. Neither candidate
nonvanishing nor independence is separately requested by the primary.
General-rank operator identities and nonvanishing are still explicit
mathematical inputs. Completeness of all Weyl invariants does not follow
from the cubic example alone. The SU(2) spin-representation interpretation,
physical trace, approximation, proper measure and human review remain
unestablished. One stored function family is eliminated; this does not
establish the number of independent semantic choices or human manageability.

### Physical Operator Boundaries, Not Support Labels

Four fidelity rows now use the existing independent two-mode CAR matrix
representation, not variations of an assigned `Option Nat` table. The source
antisymmetric contraction is `U = a0*a1 - a1*a0`, so Lean computes:

- `U` is nonzero but `U^2=0`;
- both `a0` and `a1` are nonzero, but `U*ai=ai*U=0`;
- every three-creator word vanishes in this two-mode sector;
- `a0*a1=U/2`, `a1*a0=-U/2`, and both component self-products vanish.

The last row retains a nonzero V component and its nonzero cross-component
product, while rejecting a nonzero self-square. Thus the source's `V^2` cannot
be interpreted as a uniform nonzero square of every component. Reversing the
spin order changes the coefficient, and its normalization follows the stated
U contraction. The exact same-component zero is also checked in the general
exterior-algebra implementation at rank one.

These are physical algebraic diagnostics of pp. 295-296, not a substitute for
the general-rank Weyl-invariant classification. In particular, the two-mode
three-creator result does not prove the symmetric-Cartan cubic exclusion at
arbitrary rank or completeness of all Weyl invariants. No isomorphism between
the finite matrix and exterior implementations, physical SYM realization,
proper bosonic measure or human approval is inferred. The four rows and all
their retained/rejected propositions have independent literal Lean contracts.

The deprecated block preserves fourteen source-authored declarations,
including a five-field record and a five-alternative monomial type. Their
removal retires an unneeded specification, not fourteen established independent
physics choices. One new contraction definition uses the existing creators;
the primary complete theorem, its conclusion and its remaining assumptions
are unchanged by this diagnostic replacement.

### Canonical Zero-State Multiplicities

The bosonic and fermionic zero-energy multiplicities are now views of the
same `regulatedSpectralReadout` used by the complete argument. Original
pp. 258-259 use the dimensions of those zero-energy sectors in both the
count definition and regulated trace. The core no longer stores two
additional `Regime -> Nat` families and requests equations matching them
back to the spectrum. That consolidation reduced the core from 30 to 28
stored fields; the subsequent spatial-spin correction below adds one. The finite
bosonic and fermionic label sectors, their grading, all-positive-beta convergence
and physical operator identification remain. The integer readout was still
independent at that stage; the subsequent correction below derives it.
This does not eliminate two physical concepts or
establish a minimal independent review count.

`reported_count_trace_setup_iff_canonical_trace_and_matching_counts` compares
the previous selected-regime trace conditions for any separately reported
counts with the canonical trace setup plus their exact matching equations.
Only consistent reports are preserved. This is not an equivalence of
unrestricted records that allowed inconsistent data outside selected setup
regimes. `IndexSystem` delegates its count views to the same definition;
identification of a separately supplied spectrum in the four-charge route
still requires the explicit multiplicity equations. All thirteen primary
physics input positions and the complete conclusion are retained. Human
semantic review remains pending.

### Canonical Integer Index

Original p. 258, Eq. (4), explicitly treats the bosonic minus fermionic
zero-state count as the useful definition of the index, while warning that
the unregulated Hilbert-space sum is ill-defined. The periodic record no
longer stores a separate `Regime -> Int` family. Its `index` is a view of
the same paired spectral data and hence the same finite zero-state sectors.

For a convergent positive-beta trace, Lean proves that a reported integer
agrees with the unnormalized trace if and only if it is this canonical
index. The selected-regime contract with a separately reported integer is
exactly equivalent to the canonical setup and its matching equation.
Inconsistent reports are not preserved. The canonical trace setup is
kernel-equivalent to a positive regulator and heat-weight summability at
every positive beta; no trace-value equation is an independent input.
The complete represented-state primary now consumes these explicit conditions.
All thirteen input positions and all finite-volume and conditional
energetic-limit outputs remain.

This removes one freely assigned readout family and a repeated equation,
not a physical spectrum, normalization convention or convergence condition.
Physical SYM realization, Cartan classification, proper measure,
quantization, deformation protection and the energetic limit remain open
obligations. The unchanged three-state example has index one but normalized
thermal parity one-half at the selected beta; reporting two also fails its
unnormalized trace. The outer periodic record now has 21 fields. Its
complete dependency scope and mathematical boundaries remain in review;
no independent semantic count, manageable scope or human approval follows.

### Explicit Spatial Spin Boundary Conditions

Original p. 254 requires periodic, rather than antiperiodic, bosons and
fermions on all three spatial cycles. The complete setup now consumes a
regime-indexed `SpatialSpinBoundaryReadout` with both phases equal to +1
for every `Fin 3` axis. A literal Lean characterization exposes these equations
together with positive box length and the existing common gauge/internal
boundary and quantum supersymmetry-compatibility obligations. The latter
obligations remain external inputs, not consequences of scalar periodicity.

For ordinary untwisted components, the checked domain characterization uses
`profile (x + L e_i) = phase_i * profile x`. Its length is the same positive
L used by the complete calculation and energetic limit. This spatial shift
is not the Cartan configuration-coordinate shift `c_i -> c_i + 2*pi/L`.
Common colored gauge transitions, including magnetic twists, are separate;
unit spin factors do not force those transitions to identity. These are
three spatial cycles, not a Euclidean-time thermal boundary condition.

That correction brought the core to 29 stored fields, before the subsequent
bosonic mode consolidation below reduced it to 28. The main conclusion retains thirteen
physics-input positions. Their setup meaning is intentionally strengthened:
the previous formal setup had no explicit spatial-spin condition. No
equivalence with that unrestricted earlier setup is claimed. An inhabited
positive unit box with a constant bosonic component and the nonzero fermionic
profile `exp(i*pi*x_0)` checks the distinction: bosonic periodicity alone
allows an antiperiodic fermion. This diagnostic is not a SYM spectrum or
a proof of its quantum supersymmetry algebra. Human review remains pending.

### Derived Approximate Bosonic Mode

Original pp. 291-294 retain the classically flat Cartan degrees of freedom
and use the approximate Hamiltonian (70). The bosonic zero-mode multiplicity
is now `Nat.card {wave // cartanEnergy wave = 0}`, a view of that same
approximate energy map rather than an independently assigned `Regime -> Nat`.
For positive L and g^2 and an invertible period basis, Lean proves that the
zero-energy Fourier label is exactly zero and its profile is constant. This
counts basis modes, not every scalar multiple of a wavefunction.

`PeriodicLowEnergyQuantization` now explicitly matches the source and
effective theory's approximate Cartan-energy maps as well as their box lengths.
The nominal quantum-identification obligation remains. This repairs a previously
missing readout connection; it is not an equivalence with the old arbitrary
relation or an assertion that the full quantum spectra coincide. With this
connection the complete reduction derives the effective bosonic mode count.

The main theorem's calculation input no longer requests that count.
`periodic_zero_mode_data_iff_remaining_source_inputs` gives the exact
compatibility under the existing SU(N) scope and the corrected reduction;
all fermionic, V geometry, actual U/V operator and unresolved-character obligations remain.
The U-label count is now also derived from the canonical candidate domain,
not requested in the primary calculation input.
One assignable count family and one repeated calculation condition are
removed. Thirteen physics-input positions and the full conclusion remain,
but this does not establish a minimal independent semantic count or a
manageable complete human-review scope.

The count belongs to the printed approximate model, not the exact SYM
bosonic zero-energy multiplicity. Original pp. 257-258 allow approximate bosonic
and fermionic zero modes to lift together: their difference is protected,
not each count. Proper measure is explicitly deferred in the p. 293 footnote;
the paper expects index independence of it. Physical trace identification,
completeness and Born-Oppenheimer validity therefore remain external.

The nonempty singular-limit diagnostic retains a positive box, invertible
period basis and hard gap, but sets g^2=0. It exhibits two distinct zero-energy
Fourier profiles, taking values +1 and -1 at a selected coordinate. Positive
coupling is essential to the uniqueness result. No physical finite count is
inferred from `Nat.card`'s totalization on an infinite sector; neither this
diagnostic nor the Fourier derivation constructs the SYM Hilbert space.
Human semantic review remains pending.

Parse the complete logical structure of the index calculation for pure
four-dimensional `N = 1` `SU(N)` Yang-Mills:

1. define the finite-volume index as the integer difference between bosonic
   and fermionic zero-energy multiplicities;
2. derive beta-independent heat-kernel regularization from positive-energy
   Bose-Fermi pairing on an explicitly convergent trace domain, then make
   that regulator a consumed premise of both the periodic and twisted index
   definitions;
3. state Witten's admissibility restriction on deformations, including the
   exclusion of states entering from infinity in field space;
4. distinguish calculation in a weak-coupling finite-volume regime from
   transport of the resulting index to arbitrary finite volume;
5. reduce flat periodic configurations to commuting Cartan constants, separate
   the `g^2/L` zero-mode scale from the `1/L` nonzero-mode scale, and expose
   the Born-Oppenheimer zero-mode calculation; retain the periodic gauge
   exact shifts `c_i -> c_i + 2*pi/L`, physical-wavefunction identification
   along the translated gauge orbit, the Gauss-law requirement for
   identity-connected gauge transformations, and the resulting periodic
   Cartan variables and Weyl-invariant physical states;
6. record the exact calculation outputs: `rank(SU(N))+1=N`, one bosonic
   zero-mode ground wavefunction, the rank-many Cartan gluino pairs, the
   explicit true-branch candidate tower
   `|Omega>, U|Omega>, ..., U^r|Omega>` with `U` adding two fermions and
   terminating at level `r`, the operator relations `U^(r+1)=0`, `UV=VU=0`,
   and `V^2 ~ U^r`, the exclusion of an alternating cubic invariant because
   Pauli spinors have only two components, the separate pseudo-invariant
   `V_{alpha_1...alpha_r}|Omega>` multiplet with `r+1` components and spin
   `r/2`, and Witten's unresolved choice between the two Weyl-vacuum
   representations;
7. derive `I=N` or the reported common-grade `V` contribution, hence
   `|I|=N`, nonvanishing, at least `N` zero-energy states, zero ground-state
   energy at every finite volume, and unbroken supersymmetry in infinite
   volume under the explicit limit principle. Preserve the printed
   `I=(-1)^N N` separately: at rank one it gives `+2`, whereas p. 294
   reports `-2`. Identifying grading with spin `r/2` is a separate constraint,
   not an automatic consequence of component counting;
8. separately parse the twisted calculation: elimination of the gauge zero
   mode, pure-gauge classification, one bosonic state per sector, `N`
   fixed-theta sectors with `(T_z)^N=T` and unit winding rather than a trivial
   transformation, exact index `I=N`, nonvanishing, a zero-energy state
   at every twisted finite volume, and zero finite-volume ground energy;
9. keep Witten's boundary-condition independence expectation explicit in the
   twisted route, separate from the twisted large-volume limit;
10. separately retain Witten's finite-volume boundary-condition warning:
    a global symmetry commuting with supersymmetry can be spontaneously broken,
    a boundary condition periodic only up to that symmetry then carries
    nonzero twist energy and has zero index, while ordinary periodic boundary
    conditions can retain a nonzero index; keep this global-symmetry twist
    distinct from the magnetic-flux twist used in the SU(N) calculation;
11. refine the ordinary and magnetically twisted calculations by electric-flux
    sector: flux commutes with supersymmetry, ordinary zero-mode wavefunctions
    are Cartan-coordinate independent and therefore lie in the zero-flux
    sector, nonzero ordinary sectors have zero index, transverse twisted
    flux vectors have zero index whenever they are nonparallel, and each of
    the `N` parallel twisted sectors,
    indexed by its `T_z` eigenvalue, has index one and zero ground-state
    energy;
12. represent zero-index underdetermination as compatibility with both the
    no-zero-state and equal-nonzero-count alternatives, rather than asserting
    that either alternative occurs in the target theory;
13. formalize the conditional chiral interpretation: the anomaly leaves the
    order-`2N` subgroup, a conjectured gluino condensate leaves the order-`2`
    subgroup, the coset count gives `N` vacua, and the zero-mode charge tower
    and Fourier combinations support a possible finite-to-infinite-volume
    identification.

## Lean Semantics

### Complete Periodic Interface

`PeriodicIndexData` now owns the ordinary periodic argument's 28 data fields.
Its theorem `no_dynamical_supersymmetry_breaking_from_zero_mode_route`
retains all eleven original premises, from the pure-theory scope and the
actual finite graded-sum evaluation to deformation protection, regulated
cancellation, the zero-state/ground-energy bridge, and the energetic limit
principle. It does not receive the computed magnitude or the ground-energy
conclusion as inputs. The finite-volume ground-energy result is a separate
checked intermediate conclusion.

The source's SU(N) Cartan rank is `N-1` (p. 295). It is now derived from the
color number rather than stored as an arbitrary function. The kernel checks
`rank+1=N` iff `rank=N-1` on the positive-color domain, and pure SU(N) scope
derives the rank clause used in the complete counting deduction. A separate
equivalence exposes every remaining calculation input without that redundant
clause. Under the corrected reduction the approximate bosonic count is now
also derived; the equivalence exposes the remaining fermionic and operator
inputs without either repeated condition. The rank normalization eliminates
one stored readout family; it is not equality with
the old unrestricted record, a proof of the rank of an abstract Lie algebra,
or removal of the physical identification of the retained Cartan modes.
Natural subtraction at N=0 is totalization, not an admitted physical theory;
the actual scope still requires N>=2. Neither the U/V constructions nor the
reported pseudo-invariant grading is selected or changed by this normalization.
The review page retains this count-based SU(N) theorem as a supporting scope. The represented
spectral inference and the rank-one projector remain separate supporting
scopes, not replacements for the general calculation and transport argument.

The retained semantics include the numerical Cartan gauge translation and
wavefunction, the canonical U-tower and normalized chiral readout, the V geometry
and reported grading, and equations for the actual U/V operators. These
constraints have not been dropped just because some are not consumed by
the final integer arithmetic. The infinite-volume energy readout still has
the original boundary-condition-indexed type; only its periodic component
is used here.

`IndexSystem` inherits that one periodic record and stores its other 36 data
fields. Those fields describe twisted sectors, global-symmetry twists,
electric flux, the chiral-vacuum interpretation, and a separate physical
energy-convergence relation. Its periodic definitions and the derived
SU(N) rank delegate to the canonical definitions, and the existing complete public theorem applies
the canonical theorem with the unchanged signature. The literal readback
and compatibility fixtures check these equalities and preserve every
original premise. An arbitrary periodic record can also replace the parent
of any legacy record without a new truth-valued inherited restriction; this
is a data-extension property, not a physical model.

This removes unrelated inherited data from this complete deduction, not
36 definitions from the library or 36 independent physical assumptions.
All selected predicate interpretations, energy normalization and attainment,
gauge-measure/basis identification, physical grading, and the infinite-volume
criterion remain unreviewed. The logical quantification over `Volume` is
unchanged; it does not supply a physical cofinal regulator family. The
separate spectral/operator and thermodynamic refinements are not silently
certified by the smaller interface. No human semantic approval is inferred.

### Actual Periodic Energy Limit

The complete real-energy refinement is
`no_dynamical_supersymmetry_breaking_from_zero_modes_and_cofinal_energy_limit`.
Its eleven physical inputs retain all ten finite-volume, gauge, counting,
deformation and energy inputs, replacing the generic closure implication with
`CofinalNormalizedPeriodicGroundEnergyLimit`. Its corrected compatibility
definition exposes six clauses: the zero SUSY energy origin, a non-bottom
filter, equality with the same cubic-box volume used in the calculation, strictly positive
physical volumes, their cofinal growth, and convergence of actual finite
ground energies to the selected periodic infinite-volume readout. The exact
equivalent characterization displays the eventual lower-volume bounds and
epsilon energy bounds. Proper convergence derives the old closure principle;
the reverse implication and equivalence of unrestricted records are not claimed.

This is a refinement of the existing ordinary no-breaking conclusion and its
large-volume input, not a new independent source route. That conclusion remains
in both hand-written dependency and epistemic ledgers. The review page retains
this complete real-energy statement; the generic closure route remains
selectable. Gauge and trace identifications are not proved by the new limit.

Journal p. 255 explicitly distinguishes positive energy at every finite
volume from a positive infinite-volume energy. The diagnostic now evaluates
`V(n)=n+1`, `E(n)=1/V(n)` and `E(infinity)=0`, with actual real convergence.
Its property selector asks about positivity or zero of those energies; it no
longer assigns either answer by a Boolean flag. Pointwise positivity is not a
uniform positive lower bound. This is an energetic diagnostic, not a SYM
spectrum, a Hamiltonian realization, or the author's Appendix A construction.
The formalization neither identifies energy with energy density nor constructs
a normalizable infinite-volume vacuum. Bottom-filter and fixed-volume controls
test the physical limit domain. Literal data-only contracts and independent
full result-type contracts are checks, not human semantic approval.

The primary actual-state theorem instead uses `CofinalPeriodicBoxGroundEnergyLimit`:
there is no independently supplied `spatialVolume` argument. Journal p. 284,
equation (45), uses one length L for all three periodic spatial directions;
p. 254 selects a three-dimensional torus. `periodicSpatialVolume` is therefore
the cube of the same gauge-readout length used by the mode calculation.
`finiteSpatialVolume` is a definition of positive real L, not a stored predicate.
The existing setup proves positivity of L cubed. Under that setup, Lean proves
the exact equivalence between the corrected compatibility limit and volume
matching together with the canonical limit. This removes duplicate positivity
and an independent readout, not a physics premise. The older unmatched limit
is not claimed equivalent: adding the missing identification is a correction.
The canonical condition alone does not assert admissibility of a physical box.

An explicit positive unit box with a periodic constant wavefunction remains
noncofinal although a separate label n+1 grows cofinally. The two volume functions
are unequal. This tests the identification just corrected, not a complete SYM
spectrum. At that stage the core decreased from 31 to 30 outer fields;
the later canonical count views reduced it to 28, before the spatial-spin
fidelity correction added one field. No reduced minimal
independent semantic count or manageable full human scope follows from that count.

### Actual General-N Fermionic States

The first state-level refinement was
`no_dynamical_supersymmetry_breaking_from_actual_cartan_states`.
It refines the same ordinary source conclusion, not a new independent route.
The new paper-local `CartanFock.lean` represents the fermion space by the
complex exterior algebra on `Fin (N-1) × Fin 2`. Creation inserts a mode;
the empty state is one. U retains the literal antisymmetric spin contraction,
and V retains the Cartan epsilon contraction with all spin indices. Exterior
parity negates each one-particle mode, deriving even U parity and V parity
`(-1)^(N-1)` rather than assigning a grade from a count.

SU(N) Weyl transformations permute N diagonal entries, not N-1 coordinate
labels. A real orthonormal frame must span exactly the traceless diagonal
space. The induced action preserves the spin slot and includes the selected
empty-state Weyl character. Physical states are fixed by every such action;
their grading is the restriction of actual exterior parity, independently
of the candidate list or expected index.

The compatibility classification explicitly retains **linear independence and
exact span equality with the whole physical space**. The current represented
primary obtains nonzero U/V vectors from its actual operator input and derives
independence from their distinct spin-component weights. Exact complete-span equality remains
an input. These statements construct an identified basis; Lean derives its
physical parity trace. The separate
`PhysicalCartanZeroModeTraceAt` identifies that trace with the physical
regulated index, conditional on theory scope, reduction, gauge constraints,
calculation inputs and a valid Cartan frame. This still imports the proper
measure and identification with the constant-boson zero-energy sector. It
does not assume the computed answer N.

The trace domain now exposes the joint coordinate/fermion constraint for
general N. A profile maps `Fin 3 × Fin (N-1) → Real` to the actual exterior
space. It is periodic under every integer cocharacter shift `(2 pi/L) B m`
and fixed under simultaneous inverse coordinate pullback and fermionic Weyl
action. The lattice basis and box length are exactly those retained by the
calculation. The constant sector is the intersection with the image of the
constant-profile map, not a conclusion of Gauss' law. Evaluation and constant
embedding give a checked linear equivalence with the former fermionic fixed
space; its transported grading is pointwise exterior parity. Trace preservation
identifies these two kinematic traces exactly. The complete general-N argument
uses this equality without dropping any output.

This exposes missing physical structure, not a new index result or a reduction
in independent review burden. Full gauge identity-connectedness, proper measure,
the approximate Hamiltonian's physical zero-energy interpretation and index
identification remain explicit obligations. Arbitrary joint profiles are
not claimed to be a constructed SYM Hilbert space or an L2 domain. The rank-one
odd-coordinate/odd-fermion example remains a control against conflating the
full joint constraint with the selected constant sector. Human review is pending.

The subsequent typed gauge-action correction replaces five freely assigned
gauge proposition families by definitions on one readout. It exposes a gauge
group and topology, complex state module and linear representation, physical
subspace, linear Cartan-profile restriction, integer-winding shifts and Weyl
representatives. Representatives are a function, not an assumed homomorphic
splitting of the Weyl quotient inside SU(N). Identity-connectedness is literal
path existence in the supplied topology; the paths need not remain in a
Cartan slice. Global Gauss invariance remains an imported quantum constraint,
not a theorem from infinitesimal generators, continuity or unitarity.

The shift pullback, Gauss constraint and connected Weyl representatives now
derive profile periodicity and quantum Weyl invariance. Two formerly imported
implication clauses have been removed from the gauge-data hypothesis; their
full source contract is kernel-equivalent on the new typed data. Connecting
quantum invariance to the joint coordinate/fermion action still requires
explicit Cartan covariance. The physical trace premise now displays and uses
this condition. Its readable equivalence includes covariance on both sides;
it is not an equivalence with arbitrary old predicate assignments or the old
unrestricted trace premise. A nonzero constant one-fermion SU(3) profile with
a trivial abstract quantum action satisfies the other gauge conditions but
fails covariance. This incompatible boundary is not a SYM model.

The typed gauge correction brought the periodic record to 22 stored fields
rather than 26, before the canonical integer-index correction reduced it to 21. Its
new gauge readout has 11 data and instance fields, all in review scope.
Neither that raw count nor the two derived implications establishes fewer
independent semantic commitments or manageable complete review. Proper
measure, physical restriction, Hamiltonian reduction and full SYM trace
identification remain unproved. All thirteen primary input positions and
all finite-volume and conditional energetic-limit outputs are retained.

That first state-level theorem has twelve truth-valued inputs. They replace the old
single numerical evaluation premise with a valid frame, actual classification
and physical trace identification, and retain finite-volume
setup, admissible transport, ground-energy identification and real cofinal convergence.
Cancellation is now derived from the specified spectral readout and explicit
convergence and identification conditions, rather than requested independently.
Both Weyl-character cases imply magnitude N and the same conditional
energetic no-breaking conclusion. The old source-printed exponent remains
separate; deriving exterior grading is not an author-approved erratum or a
selection of the physical vacuum character.

The SU(3) diagnostic realizes a genuine real orthonormal traceless frame.
A Weyl transposition has Cartan matrix entry 1/2, contradicting a coordinate-
permutation interpretation. The vacuum is fixed, while a nonzero single-mode
fermion state is not. This is not general state classification or a complete
SYM Hamiltonian. Exact data-only readbacks and independently checked result
signatures test the refinement, but do not establish physical correctness.
No stored periodic field was eliminated by that first refinement; no reduction in
human review burden, complete semantic approval or library maturity is claimed.

### Derived Spectral Cancellation

Four independently assignable spectral predicates have been replaced by
definitions on one `RegulatedSpectralReadout` at each regime. It stores
only a paired-level label type, the paired spectrum's two finite zero-mode counts
and energy function, and a selected inverse-energy regulator. It stores no
convergence or physical representation proof. The complete label type and
its energies, parity and exponential heat weights are the existing explicit
`PairedSpectralData` definitions, not a fresh copy.

The finite-volume setup now requires finite energy sublevels, positive paired
energies, equality of both reported zero-mode counts with those of this
spectrum, and identification of the reported integer index with its actual
unnormalized regulated sum. The selected regulator must be positive. Every
positive regulator must have summable heat weights, as required for the
arbitrary-positive-beta reading of the p. 258 regularization footnote.
`periodic_trace_setup_iff_explicit_spectrum_and_convergent_heat_weights`
exposes all volumes, cutoffs, count equalities and regulator quantifiers.

The existing checked spectral summation derives beta independence and the
count/trace relation. Consequently
`the_regulated_spectral_readout_derives_the_cancellation_principle` proves
the formerly independent cancellation input. The complete general-N
actual-state theorem uses this proof and has twelve external inputs instead
of thirteen. The old count-only compatibility APIs retain their argument
positions, but cancellation is no longer an independent obligation there.
No physical count, gauge condition, trace identification, deformation
qualification, energy bridge or large-volume condition was dropped.

This is a refinement of the old unconstrained predicates, not an equivalence
with every arbitrary old interpretation. All-positive-beta convergence is
an explicit analytic obligation, not inferred from finite volume, finite
sublevels or pairing. The existing logarithmic spectrum is a concrete
counterexample to that inference: its trace exists only for beta greater
than one. The spectral readout must still be identified with the complete
physical SYM spectrum and its operators. No SYM Hilbert basis or self-adjoint
closure is constructed by this consolidation.

The core decreases from 34 to 31 stored fields, but the internal readout and
all its definitions remain in the full review scope. One independent
theorem input is demonstrably derived; no minimal independent semantic
count or manageable complete human inspection is thereby established.
Human semantic review remains pending.

### Derived U-Tower Readouts

The general `InvariantPairTower` record stores only a reported tower length.
`PeriodicIndexData` no longer stores a freely assigned tower family: its
`invariantPairTower` view counts `Fin (suRank colors + 1)`, the candidate domain
`p=0,...,r` in original pp. 296-297. A separate reported tower meets the source
count equation exactly when its length matches this domain at the selected
color count. This is not equality of unrestricted historical families.
The older full calculation predicate retains the count clause as a derived
compatibility view; the primary's `PeriodicZeroModeFermionicData` does not ask
for it. The exact remaining-input equivalence inserts the derived clause.

Counting labels is not a proof of independent physical states. The dimension
bridge requires complete classification of the actual exterior U/V vectors,
including independence and span equality with the whole Weyl-fixed space.
The existing duplicate nonzero gauge-singlet counterexample remains relevant:
two labels for the same physical vector do not give two states. The bridge
does not construct the SYM Hilbert space or establish its physical trace.

Successor labels and
creation number are derived, and the axial-charge readout uses the original
p. 297 normalization: each creator has chirality +1 and the true-invariant
empty state has chirality zero. Thus `chiralChargeAt p` is the derived
creation number `2p`, not an independently assignable function. This fixes
the candidate convention; it does not establish an exact quantum U(1)
symmetry or the later, explicitly suggestive infinite-volume chiral-vacuum
interpretation. The source footnote restricts that interpretation to the
true-invariant vacuum branch.

`numberPhase` is the exterior-algebra map induced by scaling
each one-particle mode. `HasCreationNumber` requires a nonzero state and its
weight under every complex scaling. Nonzero U powers have weight `2p`; V
components have weight `r`. Classification supplies their nonvanishing, and
Lean checks uniqueness of the degree and agreement with exterior parity at
scalar -1. Arbitrary complex scaling is an algebraic grading test, not a
physical unitary evolution or a constructed number-operator observable.

The normalization theorem compares freely reported old successor, number
and charge readouts only on
represented levels and the terminal endpoint. It does not assert equality
of unrestricted legacy records or a physical interpretation beyond the tower.
The successor agrees with multiplication by U below the top. Label termination
does not establish actual top-power nilpotence: the actual operator
algebra contract, mixed U/V products, cubic exclusion and V-square relation
remain in the complete calculation inputs. The canonical U grading removes
the separate even-parity hypothesis from finite supertrace evaluation.

The classified nonzero U states realize the normalized charge readout through
their actual exterior weights, not an arbitrary charge table. Matching that
algebraic convention to physical axial transformations, and interpreting
finite-volume states as chiral vacua, still requires physical scrutiny. The
disputed printed V exponent, choice of vacuum Weyl
character, complete state classification, proper gauge measure, physical trace
identification, admissible transport and cofinal total-energy limit remain
explicit. The current represented general-N primary has thirteen physics-input
positions and its periodic record has 21 outer stored fields, with the new
eleven-field gauge readout also in scope. Across the tower's
historical consolidations, three stored function families became derived
views; the periodic tower family itself is now also derived from its label
domain. These raw changes do not establish a count of independent physical commitments, a
manageable complete human-review scope, or semantic approval.

### Quantitative Periodic Mode Reduction

The three previously free weak-coupling/energy-scale predicates are now
definitions using one data-only `PeriodicModes.Spectrum` interface. It stores
the Cartan period basis, squared coupling, a chosen relative tolerance, a set of discarded
excitations with spatial integer wave labels and energies, and the Cartan
energy map. Its rank is the selected reduced theory's retained Cartan count.
The box length comes from the existing gauge readout, not another freely
stored length. The complete argument requires the calculable and reduced
theories to use the same box. This refines schematic predicates; it is not
an equivalence with their former unrestricted interpretation.

The source audit is original pp. 291-295, including Eqs. (70), (73) and the p. 293
proper-measure footnote. In natural units the spatial momenta are `2 pi n/L`,
whereas period vectors `(2 pi/L) B` in a Cartan frame give conjugate momenta
`L B^(-T) n`. General SU(N) does not silently use a rectangular orthonormal
period lattice. The period basis must have nonzero determinant. The physical
trace identification separately requires it to generate the entire lattice
of integer diagonal SU(N) generators in the selected traceless frame.
Reindexing by the already imported Cartan-rank equation chooses no new basis.
The literal printed approximate Hamiltonian is `g^2/L^3 sum pi_i^2`, hence
`g^2/L` times the reciprocal-lattice quadratic level. Its coupling and
coordinate normalization must match the physical interpretation. The
discarded set must be nonempty; every selected state
must have a nonzero spatial wave label and energy at least `2 pi/L`.
The Cartan energy map must realize the printed approximate Hamiltonian.

The quantitative deduction bounds energies for a finite Cartan Fourier
cutoff `K`; when tolerance times `K` is below `2 pi`, those energies lie
below every selected discarded energy. It does not claim that all Cartan
levels are low-energy. A nonempty constructed interface has squared coupling
`1/100`, a retained hard state of energy `2 pi`, and a Cartan level of energy
`10000`. It satisfies the same selected scale constraints and rejects that
stronger all-level claim. It is not the full Yang-Mills spectrum.

Completeness of the discarded set, physical interpretation of its energies,
validity and errors of the Born-Oppenheimer approximation, the proper measure,
and physical trace identification remain external. The tolerance is a chosen
formal interpretation budget, not a numerical constant or error theorem from
the paper. The explicit classical flat-connection statement still imports
its geometric classification; quantum supersymmetry preservation and
exclusion of arriving or disappearing states still contain schematic predicates. The
large-field energy-growth input is now an explicit selected-path bound.
The full primary argument still has
twelve external inputs. Fewer outer fields do not imply fewer independent physical
commitments, manageable human review or semantic approval.

### Explicit Classical Reduction

The free regime predicate `flatConnectionsAreCommutingCartanConstants` is
replaced by a definition on the existing Cartan count and box length.
`PeriodicConnections.lean` exposes spatial matrix potentials, derivatives,
curvature, Hermitian traceless SU(N) fields, strictly periodic determinant-one
unitary gauges, their action, and real diagonal constant representatives.
The convention is `D=d-iA`, with coupling absorbed into A. Positive box size,
all connections, flatness, strict periodicity, and a traceless target are
explicit. This is the ordinary trivial-bundle sector in the faithful
N-dimensional representation, not periodicity up to the center.

The main reduction now imports this complete geometric statement instead
of an arbitrary flag. Its matrix size is the retained fermion pair count
plus one; the existing source rank equation derives equality with N under
the full SU(N) scope. No independent classical color count or box size is
introduced. All conditions of the complete index argument remain; cancellation
is now derived separately from the explicit spectral readout.
The periodic core now has 28 stored fields after the box-volume, exact-count,
spatial-spin and approximate-bosonic-count corrections. This refines the old predicate;
it is not an equivalence with its formerly unrestricted interpretation.

The original audit covers pp. 299-300, Eqs. (75)-(77), including the faithful-
representation footnote. The Cartan constants in this interface have the
units of the potential; dimensionless logarithms of holonomies are not
identified with them by definition. The source construction, path-independent
parallel transport, simultaneous Cartan reduction, and the global geometric
classification are not proved here. Nor does a periodic classical gauge
imply identity-connectedness or settle a quantum theta sector.

Lean checks that diagonal constants are flat, and that constant noncommuting
Pauli potentials are differentiable, periodic, Hermitian and traceless but
not flat. Thus constantness alone does not define the zero-magnetic-energy
sector. The example is not a complete SYM spectrum. One freely stored
predicate family is eliminated; the explicit geometry still requires review.
No reduced independent semantic count, manageable complete review scope,
human approval or library maturity is inferred.

### Large-Field Deformation Control

The unrestricted `deformationPreservesLargeFieldAsymptotics` field is
replaced by one `LargeFieldDeformation.Readout`: configuration type,
field-size map, energy readout and selected parameter path. The complete
argument consumes `deformationHasSourceLargeFieldOrderControl` through
its original admissibility and index-invariance inputs. The readable
characterization retains supersymmetry preservation and quantum state
exclusion; no deformation condition of the full route is omitted.
These quantum predicates now take the actual selected path on the closed
interval from zero to one, rather than just two endpoint labels. State
exclusion is required on this path and on its derived parameter reversal.
The reversal is the same trajectory evaluated at one minus the parameter,
not an independently supplied target-to-source path. Lean checks its
endpoint interchange and involution.

This corrects an omission in the old admissibility definition: p. 259
excludes eigenvalues disappearing as well as appearing. Requiring only
incoming states to be absent in one direction missed that qualification.
The correction strengthens the previously incomplete condition; it is not
claimed equivalent to its old unrestricted predicate interpretation.

The field-size map must be nonnegative and unbounded, excluding empty or
inert large-field domains. The path has the specified endpoints and its
energy readout is pointwise continuous on the selected parameter interval.
One finite coefficient, energy offset and field radius must bound the
absolute change by an affine function of the source energy for every
parameter and every sufficiently large configuration. No unit energy,
numerical tolerance or potential confinement theorem is assigned.
The coefficient is dimensionless; offset and radius use the energy and
field-size units of the supplied readout.

This is the directional no-higher-order input of pp. 259-260, not equality
of asymptotic degrees, quantum spectral continuity or a common-domain
perturbation theorem. It is a refinement of the formerly free predicate,
not an equivalence with every possible interpretation of that old field.
Nonnegative and strictly positive existential bound witnesses are proved
equivalent. Thus those sign conventions do not require separate physical
interpretations, but the fixed energy, field-size and path data still do.

The existing equation-(7) differential model supplies the same energy to
the new readout. In normalized units with mass and Planck constant one,
switching g from zero to one violates every quadratic source-relative bound.
The reverse path obeys a uniform bound while the computed L2 graded kernel
index changes from zero to one. This rules out deriving kernel-index
protection from directional classical growth control and pointwise graded
continuity alone. It does not prove independence of the full SYM inputs or
identify this differential model with a self-adjoint quantum spectrum.

The physical interpretation of the energy readout, common-Hilbert-space
operator control, quantum state exclusion, supersymmetric ultraviolet
limit and actual index transport remain unresolved obligations. The core
now has 26 fields after the box-volume, exact-count, spatial-spin,
approximate-bosonic-count, actual-operator and candidate-domain corrections;
four data fields replace one uninformative predicate
family within its new readout. No minimal independent semantic count,
manageable complete human review or human approval is claimed.

### Source SU(2) Gauge-Projected Calculation

`RankOneCartan.lean` makes the rank-one calculation concrete. Its state space
is four complex coordinates ordered as the empty state, the two singly
occupied states, and the doubly occupied state. The two creation matrices
obey canonical anticommutation with their conjugate transposes. The actual
number operator is the sum of creator times its conjugate transpose;
its checked diagonal is `(0,1,1,2)`. This is the fermionic zero-mode algebra,
not a construction of the four-dimensional gauge-theory Hilbert space.

The coordinate-dependent state has three real Cartan coordinates. Gauge
translations shift each coordinate independently by an integer multiple of
`2*pi/L`. The residual Weyl constraint reverses all three coordinates and
both fermion modes simultaneously. Thus the physical constraint is on the
total state, not on a scalar bosonic factor alone. On constant profiles the
constraint is exactly the fixed subspace of the computed Weyl matrix.
The Hermitian projector `(1+W)/2` selects precisely that subspace.

The unprojected fermion supertrace is zero. Its gauge-projected value is
`+2` for the invariant empty-state character and `-2` for the pseudo-invariant
character, as reported on p. 294. These are unresolved alternatives in the
paper's approximation, not an arbitrary freedom to choose the physical
character in the full theory. The literal disputed general-N formula is
not used to produce the negative rank-one value.

Two controls expose why the definitions matter: a nonzero constant empty
state obeys every gauge translation but fails the pseudo-invariant Weyl
constraint; and a nonconstant odd sine profile with one occupied fermion
obeys the full invariant-character constraint. The latter is not declared
to be a zero-energy state. Gauge invariance by itself does not establish
the unique constant bosonic ground state or identify the zero-energy sector.

`PeriodicIndexData.no_dynamical_supersymmetry_breaking_from_rank_one_projector`
connects the computed projected trace to the complete periodic argument.
Its exact physical trace-identification hypothesis replaces the abstract
graded-sum evaluation, not the reduction, gauge, calculation, cancellation,
finite-volume setup, deformation, energy, or infinite-volume premises.
The generic and rank-one routes share one nonzero-index-to-energy deduction.
The proper gauge measure, the low-energy approximation, and identification
with the physical zero-energy trace remain imported; general SU(N)
quantization, a cofinal regulator family, and infinite-volume normalizable
vacua are not established by this finite calculation. This is source-based
automated checking, not human semantic approval of either complete route.

### Actual Large-Field Diagnostic

Section 2, pp. 259-260, supplies `V_g(x)=(m*x-g*x^2)^2`. The diagnostic
keeps its actual primitive `S_g=m*x^2/2-g*x^3/3` and first-order complex
zero-mode equations. With `m>0` and `hbar=1`, the negative-exponent L2
kernel has dimension one at `g=0`; both chiral L2 kernels vanish for `g>0`.
Their difference is computed from submodule dimensions, not assigned.
Formal charge grading and pointwise continuity hold throughout the family.
For every positive coupling neighborhood and every fixed field bound, a
zero-potential classical minimum lies outside that bound. This is actual
failure of uniform low-energy field containment, not a Boolean flag.

This is a one-dimensional quantum-mechanics diagnostic, not an asserted
four-dimensional SYM spectrum or the source's full regulated index.
Self-adjoint closure, adjoint domains, and regulated-trace identification
remain separate analytic/physical obligations. A classical minimum is not
itself an exact normalizable quantum state. The shared scalar interface is
also consumed by Witten 1981's normalizability route.

### Actual Charges and Regulated Traces

The section-2 refinement uses actual linear operators on a common invariant
domain. Symmetric `Q`, symmetric involutive grading `Gamma`, and
`Gamma Q = -Q Gamma` give `H = Q^2` and the normalized positive-energy
partner `Q psi / sqrt(E)`. A `HilbertBasis` identifies the complete paired
spectrum, including all listed zero modes; domain adequacy and that spectral
representation remain explicit inputs, not consequences of finite volume.

`PairedSpectralData` computes heat weights, graded weights, and their sums.
`HeatTraceDefinedAt beta` requires positive beta and actual summability.
On this domain the unnormalized supertrace is the integer zero-mode
difference. It is not divided by the partition function.
`SpectralOperatorData` connects these spectral labels to normalized
Hilbert-space states and actual energy and grading equations. A nonzero
represented index therefore gives a normalized common-kernel vector.
`SelectedGroundEnergyInfimumAt` identifies the selected ground energy with
the infimum of actual normalized-state expectations; the zero state then
proves that the infimum is attained.

Three added fidelity boundaries separate individually cancelling infinite
parity pairs from a summable unregulated trace, convergence at one regulator
from convergence at every positive regulator, and a beta-independent index
from a beta-independent normalized thermal parity. The logarithmic tower
`E_n = log(n+2)` has positive pairs and finite sublevels, but its heat trace
exists exactly for `beta > 1`. This is a constructed boundary, not a claim
about the density of states of pure `N = 1` Yang-Mills theory.

A complete three-state Hilbert basis and explicit charge and grading operators
realize one bosonic zero state and one positive pair at energy one. Its
index is one, while normalized thermal parity is `1/2` at `beta = log 2`
and `2/3` at `beta = 2 log 2`. These tests replace the old independently
assigned trace-value counterexample. They establish neither QFT trace
convergence nor admissible deformation or infinite-volume transport.

### Physical Momentum and Rotation Representation

Section 2, journal pp. 255-256, now has an explicit physical-sector refinement.
`JointEnergyMomentumData` places the actual Hamiltonian and three momentum
operators on one common invariant domain. A complete joint Hilbert basis
and the natural-unit spectral bound `||p_a|| <= E_a` imply that every
zero-energy vector is in the joint momentum kernel. This is stronger than
zero expected momentum. The same represented spectrum gives nonnegative
actual energy expectations, so a normalized zero mode attains the full
ground energy.

`FiniteVolumeRotationData` provides a selected unitary quarter turn.
`rotationGrading` is its fourth power; the eighth-power spin-cover condition
derives the grading's symmetry and involution. Actual momentum covariance
states the active z-axis rotation `(p_x,p_y,p_z) -> (-p_y,p_x,p_z)`.
The selected geometry and boundary conditions must admit that finite
rotation. No infinitesimal rotation generator, particle-number conservation,
full super-Poincare algebra, or spin-statistics theorem is inferred.

`RestSectorData` is a norm-preserving linear identification of the reduced
common domain with the actual joint momentum kernel. Separate equations
intertwine the full Hamiltonian with `Q^2` and the physical rotation grading
with the reduced grading. The source spectrum supplies Hermitian charge,
oddness, complete basis, and eigenvalue conditions; the grading algebra is
then derived from rotations. Linear isometries preserve the full zero-mode
space and each parity subspace. Multiplicities use finite dimensions, not
cardinalities of normalized state vectors.

`physical_momentum_rotation_and_regulated_index_establish_the_full_vacuum`
uses these conditions and the convergent represented index to obtain an
actual full-space zero-energy ground state of definite physical parity and
the shared unbroken-vacuum result. Its selected-energy input is an infimum
of full-space normalized-state expectations, not an assumed attained ground.

Five inhabited fidelity boundaries distinguish zero mean momentum from the
kernel, nonnegative energy from the relativistic spectral bound, the spin
cover from fourth-power identity, abstract grading sign from the chosen
physical rotation, and zero-mode preservation from heat-trace preservation.
The proper-sector witness has three rest states at energies `(0,1,1)`
and two moving states at energy two. At `beta = log 2`, its full heat trace
is `5/2` while the rest heat trace is `2`, despite identical zero modes.
Both grading signs satisfy its abstract charge algebra, but only one matches
the chosen fourth rotation power.

These finite models do not claim to represent Yang-Mills theory. Physical
domain adequacy and self-adjoint extensions, complete spectral representation
for the actual theory, Yang-Mills heat-trace convergence, deformation and
large-field control, and finite-to-infinite-volume interpretation remain
separate inputs. The new physical-sector interface stays paper-local until
a second independent primary source demonstrates a shared need.

### Four Rest Charges and Dynamical Symmetry

`NOneRestChargeFamily` retains the four actual Hermitian charges of section 2,
p. 255. On the common rest domain, each charge squares to the same `H`,
distinct charges anticommute, and every charge is odd under the grading.
The chosen charge agrees with the existing index-pairing operator. Lean
derives the full rest anticommutator, equality of all four kernels, and a
normalized four-charge vacuum from an actual zero-energy state.

The energy is `(1/4) sum_i Q_i^2`. Halving every charge gives the same energy
as the unweighted sum of their squares. This is a comparison with the
Witten 1981 sum-square convention on this rest domain; it does not assert
that individual global charge squares equal `H/4` away from zero momentum.

`four_charge_source_index_establishes_a_full_supersymmetric_vacuum` derives
the physical vacuum and shared unbroken-vacuum result from the represented,
convergent index. It requires neither momentum-rotation covariance nor
Hamiltonian-rotation invariance. The separate vacuum-orbit theorem uses
`H R = R H` to preserve zero energy under every finite rotation power,
then identifies an actual reduced vacuum in the common kernel of all four
charges. It does not conclude that each vacuum vector is fixed by rotation.

The positive finite witness has a four-state Clifford multiplet and one
bosonic vacuum, embedded as a proper rest sector in a seven-state joint
spectrum. Four new inhabited fidelity boundaries separate repeated
one-charge pairing from the full four-charge algebra, an unrescaled sum
from the physical Hamiltonian, kinematic rotation conditions from energy
invariance, and vacuum-sector preservation from pointwise invariance.
The kinematic-only rotation retains the spin cover, actual grading, rest
representation, and momentum covariance while taking a vacuum to energy one.
These are tests of the finite representation contracts, not constructions
of Yang-Mills dynamics or the complete super-Poincare representation.

### Shared Framework Integration


The conditional chiral-vacuum count now realizes
`Framework.DiscreteSymmetryVacuumContext`: the anomaly and condensate
hypothesis supply the finite breaking pattern, and Witten's one-vacuum-per-
coset statement supplies the separate physical bridge. These inputs first
establish that the selected symmetry-counting route is applicable, and the
shared theorem then establishes an output-led result retaining exact selected
semantics and the direct proper `N`-vacuum output. A checked projection
reconstructs the complete route. The finite-volume index remains a lower
bound and is not represented as an independent exact infinite-volume count.
The selected system/regime/order model is grounded separately from this
route, using only `PureN1SUTheory colors` and explicit theory/world bridges.
It therefore neither assumes nor implies the anomaly, condensate, breaking,
coset, or `N`-vacuum conclusions.
For each `colors`, the context itself owns the selection
`(colors, (), 2 * colors, 2, colors)`, and the named model is its
`selectedCalculation`. Exact semantics therefore cannot be obtained by
changing the rank or any counting integer and then reading the changed values
back from that candidate.

The anomaly calculation separately realizes
`Framework.AnomalyRestrictedSymmetryContext`. Classical current
conservation, quantum nonconservation, anomaly identification, coefficient
`2N`, selection of a nontrivial instanton sector, the order-`2N` residual
calculation, invariance of the candidate subgroup's quantum measure, anomaly-
phase obstruction of larger candidates, and exact-subgroup interpretation are
distinct inputs. The shared theorem establishes the exact finite subgroup
before the paper-local gluino-condensate hypothesis is used to discuss
spontaneous breaking. `ChiralAnomalyCalculation` states those paper-local
calculations and the phase-to-exactness bridge rather than storing the exact
subgroup as an input or aliasing the shared route. Separate theorems assemble
the complete `AnomalyReductionRouteApplicableAt`, realize all fourteen shared
claims, and project the coefficient and phase tests. The source-map claim for
this step denotes the complete calculation: its current-anomaly input is
anchored to p. 269, while its residual-order and maximal-subgroup output is
anchored to section 8, p. 297 and Eq. (74).
`chiral_anomaly_calculation_realizes_structural_anomaly_restricted_symmetry_explanation`
now records the ordinary explanation of the full residual-symmetry route.
`WittenAnomalyRestrictedSymmetryDerivation.pureNOneInstantonPhaseRestriction`
and `wittenAnomalyRestrictedSymmetryDerivationObtains colors` retain the full
`ChiralAnomalyCalculation`, including the subgroup phase tests, residual-order
calculation, and exactness bridge. The source theorem
`pure_n1_instanton_phase_restriction_realizes_source_structural_anomaly_restricted_symmetry_explanation`
adds that provenance without consuming the established finite-symmetry
endpoint or the ordinary explanation. This full-route source relation is
separate from the narrower current-anomaly source relation, which stops before
the subgroup tests.

The established residual-symmetry result is exact selected semantics together
with the direct completed anomaly outputs. Its public projections reconstruct
the embedded current-anomaly result, phase-to-exactness bridge, and complete
route. Consequently a completed calculation at a different context selection
cannot be reused as Witten's `Z_(2N)` result merely because its output shape
matches.

The current-level calculation also includes the target
`PureN1SUTheory colors` scope. Its shared physical-system and current labels
are both the selected color rank, so the anomaly, residual-order, and vacuum
selection routes cannot silently change `SU(N)` rank. A paper-local
theory/model/world interpretation then proves the grounded anomaly theorem
for pure four-dimensional `N = 1` `SU(N)` Yang-Mills at that rank.
Its named current model retains the two selected indices and all six
route-used relation families exactly. Current-model grounding uses
`PureN1SUTheory colors`, exact retention, the selected classical chiral-current
setup, and explicit interpretation bridges. Quantum nonconservation and
anomaly identification remain outputs of the separate technical route.
The residual-symmetry interpretation reuses that same theory and world. Its
named order-`2N` model must retain the three selected indices, the exact
upstream current model, and all six downstream relation families, with a
checked equality to the unique context-owned `selectedModel`. The embedded
current context fixes both rank labels at `colors`, and the parent fixes
`selectedOrder := 2 * colors`; a changed candidate cannot select a new rank or
order. Mutation theorems reject all three index changes and all seven model-
family changes. That model is grounded using
only the retention certificate, pure-theory scope, exact current-model
grounding, and explicit theory/world interpretation. Grounding the retained
maps does not establish their coefficient, instanton-sector, phase, residual-
order, or exact-law propositions at the selected arguments.

The complete chiral route also realizes
`Framework.AnomalySelectedVacuumContext`. Its selection step is explicitly
the identity selection: the anomaly-surviving order-`2N` group is the parent
symmetry used in the vacuum regime. The composite theorem then consumes the
existing scoped spontaneous-breaking route, residual-order calculation,
subgroup arithmetic, and one-vacuum-per-coset bridge to establish the
conditional `N`-vacuum prediction. It does not turn the condensate hypothesis
or the finite-volume index into an independently established infinite-volume
vacuum count. A named composite applicability theorem must assemble those
inputs before the shared deduction. The established result must retain the
exact anomaly route, identity-selection calculation and bridge, breaking
data, arithmetic, coset bridge, the rank-matched child exact-selection
certificate, and derived prediction.
It must also realize every one of the shared component's nineteen declared
semantic claims. The grounded paper theorem must transfer that exhaustive
claim family to both the selected pure-gauge theory and its represented
world, rather than exposing only the final vacuum-count projection.
Its composite theory/model/world interpretation must embed both mature parent
groundings and explicitly choose the same pure `N = 1`, `SU(N)` theory and
represented world for the anomaly-source and vacuum-regime roles. That
identity is a paper-local fact, not a shared-framework assumption.
The vacuum child must use a paper-local regime carrying spacetime dimension
four and an explicit spatial-volume status whose selected value is infinite.
That type must also admit finite volume scales, so the selection cannot be a
renamed `Unit`. Every child relation and composite parent-selection bridge
must be guarded by the selected infinite-volume regime.
The composite model grounding itself requires that pure-theory scope, the two
route-independent parent groundings, and the explicit composite
interpretation. Its current parent grounding includes the selected classical
chiral-current setup, but it must not consume the quantum anomaly calculation,
identity-selection route, condensate hypothesis, spontaneous
breaking, subgroup arithmetic, coset bridge, or conditional vacuum count.
The finite-vacuum calculation must also have a paper-local proof-free
theory/model/world interpretation at the same selected color rank. Its
grounded theorem must transfer the exact order-`2N` law, condensate-dependent
breaking, subgroup arithmetic, coset bridge, and conditional `N`-vacuum count
to the pure `N = 1`, `SU(N)` theory and represented world without converting
the finite-volume index into an independent infinite-volume count.

`PhysicsLogic/Papers/WittenIndex1982.lean` is the primary formalization.

- The index has type `Int` and is defined by
  `indexFromZeroEnergyCounts`.
- `PeriodicHeatKernelIsBetaIndependentAtEveryVolume` and
  `TwistedHeatKernelIsBetaIndependentAtEveryVolume` keep the regulated trace
  universal over the corresponding finite-volume families. Their projection
  theorems consume `PositiveEnergyCancellationPrinciple` together with the
  finite-volume setup rather than reading beta-independence out of setup.
  The periodic and twisted realization theorems consume those propositions
  explicitly, while
  `zero_energy_difference_does_not_supply_beta_independent_regularization`
  blocks treating the zero-state difference alone as a regulator argument and
  `positive_energy_pairing_without_principle_does_not_supply_beta_independence`
  blocks replacing the imported pairing-to-regularization bridge by a bare
  pairing label.
- `PeriodicWeakCouplingReduction` applies only to
  `calculablePeriodic`.
- `indexProtectionContext` directly realizes
  `Paradigm/ProtectedPredictionTransfer`: admissible deformation supplies the
  connection, invariance supplies equality of index values, and a separate
  uniform bridge realizes the selected pointwise transfer calculation for
  each periodic finite-volume theory.
- The shared periodic protected-index context is explicitly selected at one
  finite volume and one explicit integer value. A setup-only adapter first
  retains supersymmetry-preserving finite-volume conditions at both the
  calculable source and target. A separate premise proves the actual source
  equality `index(calculablePeriodic) = value`; the adapter no longer chooses
  the source index expression as its value and discharges that premise by
  reflexivity. Its named proof-free model retains the seven selected objects
  and all nine route-used relation families. The output-led established result is exact
  selection plus `NonvacuousProtectedIndexTransportAt`; it does not retain
  the implication-valued calculation or applicability route. All nine shared
  claims remain indexed by the same model, and the direct facts reconstruct
  the pointwise route when needed.
- In `NonvacuousProtectedIndexTransportAt`, validity, descriptions,
  source calculation, connection, protection, and target prediction hold
  directly at one model after the section-2 pp. 257-260 deformation
  calculation is consumed. Journal pp. 259-260 explicitly require gentle
  changes controlled at large field strength within the original Hilbert
  space, with energy eigenvalues neither appearing nor disappearing.
- `periodic_inputs_realize_structural_protected_index_explanation` projects
  those same source-local premises to a typed structural explanation of the
  situated finite-volume target index. Its constraint retains the actual
  source calculation, admissible deformation, protection, and pointwise
  transfer route; its phenomenon contains only the valid selected target and
  target index value. It does not add a supersymmetry-breaking or vacuum-count
  conclusion.
- The stronger source-sensitive projection retains how that source value was
  obtained. `wittenProtectedIndexTransportDerivationObtains` contains the
  section-2 pairing and finite-volume regulator setup, the section-8
  weak-coupling reduction, Cartan/Weyl data, zero-mode calculation data and
  evaluation, `SelectedPeriodicIndexValueBridge`, and the admissible
  deformation premises. The bridge explicitly selects one value from
  Witten's unresolved true-invariant/pseudo-invariant branches.
- `witten_source_derivation_establishes_selected_periodic_index_value`
  executes `periodic_index_calculation_from_zero_modes` before applying that
  bridge. The source-sensitive route then derives target regularization,
  zero-state realization, the full large-field-safe deformation, and the
  target index equality without using an established transport result or the
  ordinary paper route wrapper.
- Protected-index model grounding uses exact model selection, the pure
  four-dimensional `N = 1` SYM theory role, the represented periodic
  finite-volume world, and the complete selected source/target setup. It does not
  consume index invariance, admissible deformation, source calculation,
  transfer, or the established transport result.
- `chiralSymmetryContext` realizes the anomaly-free discrete law and the
  condensate-selected non-invariant state in
  `Philosophy.Symmetry.SymmetryContext`. Its generator acts by
  `phase -> phase + 1 mod N` on the `N` condensate phases. The physical
  `N >= 2` theory scope proves that phase zero is not invariant; an explicit
  `N = 1` countermodel shows why that scope is necessary. The finite
  breaking-pattern theorem consumes the shared foundation-to-technical
  bridge rather than treating a nonzero condensate alone as the complete
  definition of spontaneous breaking.
- `chiral_symmetry_counting_establishes_vacuum_prediction` consumes the named
  counting route and establishes exact selected semantics together with its
  direct breaking pattern, subgroup arithmetic, coset bridge, exact
  `N`-vacuum count, and multiplicity. The complete route remains recoverable.
- `chiral_symmetry_counting_exhibits_nonvacuous_shared_vacuum_prediction`
  projects that established route to the direct shared endpoint: for the
  physical `N >= 2` scope, residual order two is strictly below parent order
  `2N`, and the predicted count is genuinely greater than one.
- `anomaly_condensate_and_counting_realize_shared_chiral_vacua` composes the
  named complete composite route with the shared deduction. The output-led
  result retains exact anomaly and vacuum child selections plus direct anomaly,
  identity-selection, and proper multiple-vacuum outputs. Shared theorems
  reconstruct both child results and the complete route; the `PureN1SUTheory`
  premise remains visible and necessary.
- `anomaly_condensate_and_counting_exhibit_nonvacuous_shared_chiral_vacua`
  projects the completed composite route to the direct endpoint requiring
  active anomaly restriction, identity selection of the surviving
  `Z_(2N)` parent, and the proper `Z_(2N) -> Z_2` multiple-vacuum
  prediction together.
- `PeriodicZeroModeCalculationData` exposes each exact output needed from the
  Cartan/Weyl calculation.
- `PeriodicCartanGaugeConstraintData` keeps the missing section-8 gauge logic
  explicit: periodic gauge shifts and the identity-connected Gauss-law
  constraint are separate hypotheses, while Lean checks that they imply
  periodic Cartan zero-mode variables and Weyl-invariant physical states.
- The finite-boundary-condition scope lane keeps Witten's section-8 warning
  separate from both periodic and magnetic-flux-twisted SU(N) calculations.
  Commuting symmetry, spontaneous breaking, realization of the globally
  twisted index by zero-energy counts, and spectral exclusion of zero-energy
  states are premise-free source facts; the nonzero twist-energy bridge is a
  separate proposition-valued source contract. Lean then derives nonzero
  twist energy from the two selected symmetry facts plus that contract,
  derives zero index for the global-symmetry twist, and derives finite-volume
  boundary-index dependence when the ordinary periodic index can remain
  nonzero. A finite data countermodel separately shows that equal
  infinite-volume energies do not force equal finite-volume indices.
- `NonvacuousPeriodicZeroModeIndexCalculationAt` keeps the pure-theory scope,
  weak-coupling reduction, Cartan gauge-constraint data, complete Cartan/Weyl
  data, and the two signed index branches together at one paper-local system.
  The constructor
  `periodic_zero_mode_inputs_exhibit_nonvacuous_index_calculation` consumes
  the deferred evaluation rather than allowing its implication to count
  without those premises.
- `NonvacuousTwistedSectorIndexCalculationAt` similarly keeps the pure-theory
  scope, twisted-sector classification data, and exact `I = N` result
  together. `twisted_sector_inputs_exhibit_nonvacuous_index_calculation`
  consumes the deferred sector sum before the final twisted route uses it.
- `TwistedSectorRouteCalculationData` is the source-facing section-7
  contract: zero-mode elimination feeds pure-gauge classification, those
  selected conclusions feed the one-state-per-sector result, and pure
  `SU(N)` scope plus classification feed the fixed-theta sector count.
  `TwistedCheckedRouteIndexEvaluation` then consumes the two twisted
  setups and every routed sector conclusion separately before yielding the
  calculable twisted index. The coverage theorem therefore does not use the
  older bundled `twisted_index_calculation_from_sectors` theorem as a
  shortcut.
- `ElectricFluxSectorCalculationData` keeps electric-flux commutation,
  ordinary flux-shift action, Cartan-independent zero-mode wavefunctions,
  transverse twisted invariance, and the parallel `T_z` eigenstate orbit
  explicit. `electric_flux_data_locates_ordinary_zero_energy_states`
  checks that the shift action and Cartan independence imply support only in
  the zero ordinary electric-flux sector.
- `ElectricFluxSectorIndexEvaluation` consumes both already calculated
  ordinary and twisted indices before supplying the sector refinement.
  `NonvacuousElectricFluxSectorIndexRefinementAt` keeps those calculations,
  the flux data, and both exact sector conclusions together. The ordinary
  zero-flux sector deliberately inherits the unresolved `N` versus
  reported-grade branch instead of silently selecting the positive branch. The
  ordinary nonzero sectors retain typed nonzero flux vectors; twisted
  nonparallel sectors retain typed flux vectors with an actual transverse
  component; and parallel sectors are represented by `Fin N`. The conclusion
  therefore quantifies over every nonzero ordinary vector, every nonparallel
  twisted vector, and every allowed `T_z` eigenvalue rather than three
  aggregate direction tags.
- `ElectricFluxRouteCalculationData` is the source-facing causal package:
  pure scope feeds the two commutation facts, periodic gauge shifts feed the
  ordinary flux-shift action, the bosonic zero-mode result feeds Cartan
  independence, and the twisted calculation plus fixed-theta count feed the
  two twisted directional facts. `OrdinaryElectricFluxCheckedRouteIndexEvaluation`
  and `TwistedElectricFluxCheckedRouteIndexEvaluation` then consume the
  routed conclusions separately. Coverage does not use the older bundled
  `ElectricFluxSectorIndexEvaluation` as a shortcut.
- The zero-energy state conclusion constructs the explicit shared
  `UnbrokenVacuumRouteApplicableAt` proposition from exact finite-volume
  regime selection, the calculated state, the paper-local ground-energy
  bridge, and the breaking-energy criterion before deriving
  `EstablishedUnbrokenZeroEnergyVacuumAt`. The established result is exact
  selection plus the direct nonvacuous finite-volume vacuum facts, not the
  stored applicability route; those facts reconstruct the route when needed.
- The named proof-free vacuum-energy model retains the finite-volume regime,
  ground energy, zero-energy value, and the complete zero-state, ground-
  energy, and breaking predicates. Its interpretation accepts only the
  unbroken assessment. Each finite-volume regime is assigned as the context's
  `selectedRegime`, and the named model is that context's `selectedModel`.
  Model grounding requires exact retention, pure four-
  dimensional `N = 1` `SU(N)` scope, finite-spatial-volume representation,
  and explicit theory/world identity, but no supersymmetry-preserving
  boundary condition, index realization, nonzero index, zero-state result,
  or energy bridge. Ordinary-periodic and twisted routes supply those technical
  premises separately before combining them with the grounded model. Their
  ground-energy theorems consume the shared grounded projection rather than
  bypassing the framework.
  The same finite-volume route now realizes a source-sensitive structural
  explanation with a typed Witten-index derivation token. Its source relation
  retains realized index, nonvanishing index, and the separate spectral
  bridge; the zero-energy state is still derived from the nonzero index rather
  than stored in the token. Forgetting that provenance yields the ordinary
  shared explanation without identifying this route with Witten 1981's
  Hamiltonian-square argument.
  The result remains finite-volume scoped: original journal pp. 254-255 state
  that finite-volume unbroken supersymmetry implies the infinite-volume
  conclusion, but finite-volume breaking may be restored at infinite volume.
- `InvariantPairTower` stores only the length of the `U^p|Omega>` candidate
  tower when used as a reported readout. The periodic argument instead derives
  this length from its finite candidate domain; physical dimension agrees
  only under complete classification. The next label and exterior creation number are derived, and the
  axial readout uses the p. 297 creator-charge +1, empty-state-charge zero
  convention. `RealizesCartanPairPowers` fixes the represented levels to
  `p=0,...,r`; the normalized charge sequence `2p` is no longer an extra input.
  Exact readbacks recover the former constraints on represented levels;
  actual operator nilpotence remains separate. This is a candidate construction until the true-invariant
  Weyl branch is selected; it is not asserted to be the physical invariant
  spectrum in the pseudo-invariant branch.
- The tower realizes the shared charge framework through admissible sector
  occupancy, not merely a numerical label. Functional tower charge data and
  level admissibility first establish applicability of the exact tower-charge
  route after `chiralChargeModel` is certified as the exact selected model.
  For each route, `chiralChargeContext tower level` itself owns the tower's
  full charge map, that particular level `p`, and the unit regime; the model is
  its `selectedModel`, not a reconstruction from candidate-model fields.
  The output-led established result directly retains functional realization,
  occupancy of its selected sector, and well-definedness. A separate tower
  `ChargeInterpretation` and
  `tower_charge_model_inputs_establish_theory_model_grounding` prove the
  conditional theory/world bridges from exact selection and the premise that
  the level lies in the finite tower, without assuming functional realization
  or an established assignment. The computed map value then transfers to the
  level's theory-level and physical chiral-charge claims. The shared
  combination theorem then constructs the grounded
  assignment. The adapter exhaustively realizes and transfers the seven shared
  technical claims: selected semantics, functional realization, level
  admissibility, route applicability, selected-sector occupancy, charge
  well-definedness, and the established assignment. Lean also proves that distinct levels occupy
  distinct charge sectors.
  The raw tower route now separately realizes
  `tower_level_realizes_structural_functional_charge_assignment_explanation`,
  so the selected `2p` assignment is explained before an established
  assignment is consumed. `WittenChiralChargeAssignmentDerivation` retains
  the Cartan-pair-power construction, the `rank + 1 = colors` relation, and
  the selected level bound; `cartan_pair_tower_realizes_source_structural_functional_charge_assignment_explanation`
  adds that typed provenance to the same shared route. It does not select the
  true-invariant branch or manufacture the source relation from the common
  charge endpoint.
- `PseudoInvariantMultiplet` separately represents Witten's
  `V_{alpha_1...alpha_r}|Omega>` construction.
  `RealizesVConstruction` fixes only its component count to `r+1` and twice
  its spin to `r`. The common reported fermion grade is separate.
  `HasSpinParity` explicitly compares its sign with the full-rotation sign.
  The p. 296 printed exponent `r+1` contradicts that identification and the
  p. 294 rank-one alternative. The formalization preserves the printed formula
  rather than silently correcting it or claiming an author-approved erratum.
- `v_construction_has_rank_plus_one_components_and_spin` and
  `pseudo_invariant_multiplet_has_paper_quantum_numbers` check the pseudo
  branch's component count, spin, and signed contribution.
- `cartan_pair_creation_raises_quantum_numbers_by_two` checks that every
  represented `U` step raises fermion number and chiral charge by two.
- `periodic_zero_mode_tower_structure` derives the `N`-state count, the
  terminating pair-creation chain, common even relative fermion parity, and
  charge sequence `0,2,...,2N-2` from the same calculation data used by the
  index theorem.
- `PeriodicZeroModeIndexEvaluation` imports the technical basis/branch
  selection after the Cartan gauge constraints are present: the index is a
  finite sum of the actual `U` fermion grades or the reported common `V` grade.
  The sums are evaluated in Lean, not supplied as completed branch answers.
- `periodic_cartan_gauge_constraints_force_periodicity_and_weyl_invariance`
  checks the two section-8 deductions used by the deferred quantization:
  gauge-shift identification plus Gauss law gives periodic Cartan variables,
  and identity-connected Weyl transformations plus Gauss law gives physical
  Weyl invariance.
- `periodic_index_calculation_from_zero_modes` specializes this to `N` or
  `(-1)^f N`, with `f` the retained reported `V` grade. Both have magnitude
  `N`; no printed-exponent hypothesis is required by the full periodic
  no-breaking route. `the_printed_pseudo_branch_requires_the_printed_grade`
  recovers the literal printed formula only under its separate grade hypothesis.
- `calculated_index_bounds_zero_energy_multiplicity` proves the elementary
  integer multiplicity bound in Lean.
- `ZeroIndexIsLogicallyInconclusive` and
  `zero_index_is_logically_inconclusive` encode Witten's alternatives (A) and
  (B) without an actual-system witness.
- `TwistedSectorCalculationData` and `TwistedSectorIndexEvaluation` expose the
  independent section 7 route.
- The twisted source route now contains the full logical chain
  `beta-independent trace -> I=N -> I != 0 -> zero-energy state ->
  finite-volume unbroken SUSY -> zero ground energy at every twisted volume`.
  Its large-volume limit and Witten's boundary-condition-independence
  expectation are separate premises of the final physical conclusion.
- `ChiralAnomalyCalculation`, `GluinoCondensateBreakingHypothesis`,
  `DiscreteChiralBreakingVacuumCountRule`, and `ChiralChargeEvidence` expose
  the separate epistemic status of the chiral interpretation. The charge
  sequence is derived from the zero-mode tower; selecting the true-invariant
  branch and interpreting Fourier combinations as vacua remain explicit.

Major checked conclusions include:

- `periodic_index_calculation_from_zero_modes`;
- `periodic_cartan_gauge_constraints_force_periodicity_and_weyl_invariance`;
- `pseudo_invariant_multiplet_has_paper_quantum_numbers`;
- `twisted_index_calculation_from_sectors`;
- `electric_flux_data_locates_ordinary_zero_energy_states`;
- `electric_flux_sector_inputs_exhibit_nonvacuous_index_refinement`;
- `ordinary_zero_flux_sector_retains_periodic_index_branches`;
- `ordinary_flux_sector_refinement_has_every_nonzero_sector_zero_index`;
- `twisted_flux_sector_refinement_has_every_nonparallel_sector_zero_and_every_parallel_sector_unit_index`;
- `electric_flux_sector_refinement_exhibits_nonvacuous_ordinary_and_twisted_sector_families`;
- `one_parallel_sector_unit_index_does_not_supply_every_parallel_sector_unit_index`;
- `periodic_finite_volume_ground_state_multiplicity`;
- `no_dynamical_supersymmetry_breaking_from_zero_mode_route`;
- `no_dynamical_supersymmetry_breaking_from_twisted_sector_route`;
- `chiral_breaking_predicts_n_vacua`;
- `finite_volume_multiplicity_supports_chiral_vacuum_interpretation`.

## Provenance And Coverage

`PhysicsLogic/Papers/WittenIndex1982/SourceMap.lean` records six routes:

- section 2 finite-volume index logic;
- section 8 ordinary-periodic calculation;
- section 7 twisted-boundary calculation;
- section 8 finite-volume boundary-condition scope;
- section 8 electric-flux sector refinement;
- section 8 chiral-vacuum interpretation.

The weak-coupling calculation stage and arbitrary finite-volume stage are
distinct source-map stages. The transport step explicitly consumes the
inherited periodic finite-volume setup, the weak-coupling reduction, the
admissible-deformation transport result, and the calculated signed branch;
none of those physical premises is hidden in the value-transfer adapter.

The source graph also checks the exact six-route predecessor structure.
Dependent periodic, twisted, electric-flux, and chiral steps name the
certified outputs they reuse; transitive checks then verify that the final
claims really inherit those steps. The general finite-boundary warning is
kept independent of the particular `SU(N)` periodic and magnetic-flux
calculations, while the later flux and chiral extensions are prevented from
feeding back into the main nonbreaking conclusion. A dedicated route guard
also checks that both periodic and twisted index-definition steps consume
their beta-independent regularization claims, while a second guard checks
that both regularization steps consume positive-energy pairing.

The foundational periodic-index route keeps raw source inputs separate from
deductions. Pure-theory scope, periodic finite-volume setup, positive-energy
cancellation, admissible deformation, deformation invariance, the zero-energy
criterion, the large-volume bridge, and zero-index underdetermination are
premise-free source hypotheses. Beta-independent regularization, index
realization, transport, and nonzero-index consequences consume their exact
checked premise maps.

The ordinary-periodic route now has the same premise-aware boundary. Its
weak-coupling reduction, Cartan gauge-constraint package, zero-mode
calculation data, and branch-valued index evaluation are four independent
proposition-valued source contracts. Each ordinary result step reconstructs
either one of those checked contracts or the exact inherited finite-volume
claims it names; the coverage theorem no longer extracts predecessor outputs
from a route certificate or ignores a premise map. The grouped contracts
remain honest imported section-8 calculation packages rather than claims
that the library has proved the underlying gauge-theory quantization.

The twisted-boundary route now has the same premise-aware boundary. Its
all-volume regulator, causal section-7 classification package, and checked
sector-sum evaluation are three explicit proposition-valued source
contracts. Zero-mode elimination is projected from the selected contract;
pure-gauge classification consumes that elimination; the one-sector result
consumes elimination and classification; the fixed-theta count consumes
pure-theory scope and classification; and the final sum consumes every routed
conclusion separately. Admissible connection, the zero-state energy
criterion, the twisted large-volume limit, and boundary-condition
independence remain honest independent source hypotheses rather than fake
consequences of nearby setup claims.

The electric-flux route now has the same premise-aware boundary. One causal
flux-data contract records the imported bridges from pure scope, periodic
gauge shifts, the bosonic zero-mode result, the calculated twisted index, and
the fixed-theta count to their corresponding flux facts. Separate ordinary
and twisted evaluation contracts then consume only the selected inherited
index and branch-local flux conclusions needed for that sector result.

The chiral route now has the same premise-aware boundary. One causal
calculation contract retains the ordered scope-to-classical-symmetry,
classical-symmetry-to-anomaly, and anomaly-plus-condensate-to-residual-
subgroup bridges. Four separate checked contracts retain the conditional
vacuum count, Witten's author-qualified true-invariant branch selection, the
Fourier-vacuum construction, and the large-volume identification. The
condensate remains a premise-free conjectural source claim. Every later step
reconstructs the exact routed scope, anomaly, residual order, charge tower,
finite-volume multiplicity, or matching contract that it names; coverage no
longer extracts route outputs or calls the old bundled chiral counting
theorem as a shortcut.

`PhysicsLogic/Papers/WittenIndex1982/Coverage.lean` gives every atom a
compile-checked interpretation. Each route theorem proves
`RouteSemanticallyCertified`, which requires:

- semantic soundness of every individual source-mapped inference step;
- truth of every declared route output under the same explicit hypotheses.

`PhysicsLogic/Papers/WittenIndex1982/Fidelity.lean` adds the second
Lean-native paper-fidelity certificate. Its independent ledgers check the
ordinary no-breaking conclusion, the twisted-boundary conclusion, the
finite-boundary warning, both electric-flux refinements, and the conditional
chiral interpretation. The epistemic ledger is deliberately sharp: the
ordinary route keeps its open Weyl-sign obligation, the twisted
infinite-volume route keeps Witten's boundary-condition author expectation,
and the chiral route keeps its gluino-condensate conjecture,
author-qualified large-volume identification, and interpretive conclusion.

The certificate also requires all six declared routes to have checked
semantic certificates and carries a typed twenty-row physical countermodel
matrix. Its independently inhabited rows block misreading zero or paired
indices, manufacturing a regulated trace from spectral pairing, transporting
an index through an uncontrolled large-field deformation, omitting the
`2*pi/L` gauge quotient, continuing the `U` tower beyond rank, allowing
forbidden `UV` or cubic expressions, discarding `V^2 ~ U^r`, resolving the
literal printed signed Weyl formula incorrectly (not selecting a physical
grading), trivializing `(T_z)^N`, confusing one sector
with its complete sum, transferring finite-volume breaking without a limit
bridge, universalizing one flux representative, or dropping the `N >= 2`
chiral-orbit scope.
The fidelity theorem itself now reconstructs that six-route coverage from the
same thirty-two raw paper-local inputs, rather than accepting completed route
certificates as its public hypotheses.

## Non-Goals

- constructing four-dimensional Yang-Mills theory;
- proving spectral discreteness or trace-class results;
- proving the Born-Oppenheimer approximation;
- proving the Cartan/Weyl fermion calculation;
- proving the twisted pure-gauge classification and sector topology;
- proving that a broken global-symmetry twist carries nonzero finite-volume
  energy or that nonzero ground energy excludes zero-energy states;
- proving the electric-flux operator, `T_z` orbit, or sector-eigenstate
  calculations;
- proving infinite-volume boundary-condition independence;
- proving a nonzero gluino condensate;
- proving that finite-volume states become chirally distinct vacua.

Each non-goal appears as an explicit proposition and theorem hypothesis with
the exact logical output consumed downstream.

## Acceptance

- `tower_level_exhibits_nonvacuous_shared_charge_assignment` derives an
  inhabited tower-charge route from level admissibility and the established
  assignment, without selecting the true-invariant branch or repeating the
  `2p` calculation.

- The original paper is locally archived and source locations refer to it.
- The primary semantics contain no source-map identifiers or citation wrappers.
- The all-routes theorem reconstructs all six route certificates in source
  order from thirty-two raw finite-volume, periodic, twisted, boundary-scope,
  electric-flux, and chiral-vacuum inputs. Its exhaustive corollary accepts no
  completed route certificate.
- No `sorry`, `admit`, custom axiom, or proof-carrying assumption registry is
  present in the active lane.
- The index arithmetic and elementary logical consequences are proved in Lean.
- Weak-coupling calculation and deformation transport are not conflated.
- The periodic finite-volume value theorem performs deformation transport
  through the checked protected-prediction adapter rather than by an
  unstructured equality rewrite.
- The periodic and twisted calculations are independently checked.
- Both periodic and twisted nonzero-index routes establish a
  theory/model/world-grounded unbroken finite-volume vacuum before zero
  ground energy is projected.
- Exact vacuum-model grounding consumes finite-spatial-volume representation
  but not supersymmetry-preserving boundary conditions, a realized or nonzero
  index, zero-state inference, or energy bridge; those remain visible in the
  technical routes.
- The twisted route does not jump directly from its sector sum to the
  infinite-volume conclusion. Nonvanishing, zero-state existence,
  finite-volume unbroken supersymmetry, zero ground energy, the twisted
  large-volume limit, and boundary-condition independence are separate
  source-mapped steps. Its regulator, causal sector-classification package,
  and final sector-sum evaluation are explicit source contracts, and coverage
  reconstructs each displayed step from its exact premise map.
- The twisted finite-volume ground-energy result is independent of the
  author-expectation status attached to boundary-condition independence; only
  the final infinite-volume conclusion inherits that expectation.
- Finite-volume boundary-condition dependence is retained separately from
  infinite-volume boundary-condition independence.
- The global-symmetry twist example is not identified with the magnetic-flux
  twist used for the SU(N) sector calculation.
- The deferred periodic index evaluation cannot be used without the
  paper-local Cartan gauge constraints. Periodic gauge shifts plus Gauss law
  derive periodic Cartan variables, and identity-connected Weyl
  transformations plus Gauss law derive Weyl-invariant physical states.
- The electric-flux refinement cannot be used without both the ordinary and
  twisted index calculations. The ordinary zero-flux sector keeps the same
  unresolved branch as the full periodic calculation, while every nonzero
  ordinary vector, every nonparallel twisted flux vector, and each `Fin N`-
  indexed parallel twisted sector remain distinct. A finite countermodel
  blocks replacing the universal parallel conclusion by one chosen
  representative. The physical `N >= 2` scope also yields explicit ordinary
  nonzero, twisted nonparallel, and twisted parallel witnesses, so the three
  universal sector claims cannot pass vacuously. Its causal flux-data contract
  and separate ordinary/twisted evaluation contracts are reconstructed from
  exact source-map premise lists rather than a bundled route certificate.
- The periodic state count and common parity are derived from an explicit
  Cartan-pair tower, rather than supplied by unrelated count and parity
  predicates.
- The `U`-generated tower is named and used as the true-invariant branch
  candidate. It is never identified with the physical invariant spectrum
  before the Weyl-vacuum branch is selected.
- The pseudo-invariant branch is represented by a distinct `V` multiplet with
  its `r+1` components, spin `r/2`, and signed index contribution; it is not
  compressed into an unexplained overall sign on the `U` tower.
- The tower contains the represented action of the Cartan gluino-pair creator
  and its terminal level; `U^p|Omega>` is not merely prose attached to an
  integer level.
- The chiral charge sequence follows from the tower's source axial-charge
  constraint. It is not supplied again as an independent theorem input or
  equated with exterior creation number by definition.
- The computed charge sequence and the true-invariant Weyl-branch selection
  are separate claims. The former is an output of the ordinary periodic
  calculation; the latter remains an author-qualified premise of the chiral
  interpretation.
- Witten's true-invariant branch choice for the chiral interpretation remains
  explicit, consistent with his footnote on page 297.
- The finite-volume route derives its outputs from ordered sound steps. The
  ordinary and twisted routes consume its certified public outputs through
  the checked dependency graph rather than restating the theory scope,
  cancellation, or deformation-invariance principles.
- In the foundational route, raw setup and imported contracts have empty
  premise lists, while regularization, index definition, transport, and
  zero-energy consequences are reconstructed from checked premise maps.
- Exact predecessor-graph, inherited-step, and transitive-consumption guards
  now make that route composition mechanically auditable. They check the
  ordinary conclusion against beta-independent regularization, deformation
  transport, zero-mode evaluation, and the nonzero-index criterion; the
  twisted conclusion against its own beta-independent regularization,
  cancellation, sector summation, and the boundary expectation; and the flux
  and chiral conclusions against the particular earlier calculations they
  actually reuse.
- The general section-8 boundary-condition warning is checked not to inherit
  either the ordinary periodic zero-mode evaluation or the magnetic-flux
  sector sum. Conversely, the main no-breaking conclusion is checked not to
  consume the later electric-flux refinement, chiral interpretation, or
  general finite-boundary scope argument.
- The chiral route consumes both the finite-volume and ordinary-periodic
  certificates. Its finite-volume multiplicity is derived from the certified
  index realization and magnitude, and its charge evidence uses the certified
  zero-mode charge sequence; it does not repeat the zero-mode calculation as
  a theorem parameter. Its anomaly package, vacuum count, branch selection,
  Fourier construction, and large-volume identification are separately
  supplied contracts, and every result step consumes the exact source-map
  premise list rather than a bundled route certificate.
- The anomaly route distinguishes the classical `U(1)` current, its quantum
  conservation obstruction, the anomaly criterion, the `2N` residual-order
  calculation, and the exact-law bridge. None of these supplies the later
  gluino-condensate hypothesis or spontaneous-breaking conclusion.
- Original p. 269 gives the current-level anchor: the chiral current is
  naively conserved, but its divergence acquires an anomaly proportional to
  the gauge-field topological density. Page 297 and Eq. (74) then state that
  instantons and the Adler-Bell-Jackiw anomaly leave `2N` transformations.
  That maximal residual subgroup remains a separate downstream calculation.
- The current-level anomaly calculation first establishes the complete shared
  `CurrentAnomalyRouteApplicableAt` proposition. The output-led established
  result retains selected classical setup and direct calculation,
  nonconservation, and anomaly outputs; it reconstructs the obstruction bridge,
  anomaly criterion, and exact route.
- `chiral_current_anomaly_calculation_realizes_structural_quantum_current_anomaly_explanation`
  gives the ordinary explanation of that current-level phenomenon from the
  complete technical route.
- `wittenQuantumCurrentAnomalyDerivationObtains colors` identifies
  `pureNOneInstantonABJCurrentObstruction` with Witten's current anomaly,
  coefficient `2N`, and nontrivial instanton sector. Candidate-subgroup phase
  invariance, obstruction of larger groups, residual-order calculation, and
  the exactness bridge are not premises of this upstream source relation.
  `chiral_instanton_anomaly_inputs_realize_source_structural_quantum_current_anomaly_explanation`
  retains that provenance while projecting only the current-anomaly route as
  the shared explained phenomenon. It does not conclude the residual subgroup,
  condensate breaking, or vacuum count.
- `chiral_current_anomaly_calculation_exhibits_nonvacuous_shared_anomaly`
  projects the complete technical route, actual conservation obstruction, and
  identified current anomaly without using exact model equality as its
  conclusion. The generic finite audit proves both selected indices and all
  six relation families directly active in that proposition.
- For each paper parameter `colors`, the current-anomaly context owns both
  selected indices at that same rank and constructs one exact `selectedModel`.
  Changing either rank label or any of the six route-used relation families
  fails exact semantics, so the current, residual-symmetry, and vacuum routes
  cannot silently drift to different `SU(N)` theories.
- The established current anomaly exhaustively realizes all nine shared
  claims, and its grounded certificate transfers them to the selected pure
  `N = 1`, `SU(N)` theory and represented gauge system.
- Its exact current-anomaly foundation contains no phantom background type or
  unrelated mixed-anomaly relations.
- The source-sensitive current-anomaly explanation entails the ordinary one,
  but a checked generic countermodel shows that an ordinary explanation does
  not determine Witten's instanton/ABJ derivation.
- The full residual-symmetry route separately realizes
  `DirectStructuralAnomalyRestrictedSymmetryExplanationAt` from
  `ChiralAnomalyCalculation`. Its typed
  `pureNOneInstantonPhaseRestriction` derivation retains the complete section-8
  coefficient, instanton-sector, subgroup-invariance, maximality, order, and
  exactness chain, and realizes
  `DirectSourceStructuralAnomalyRestrictedSymmetryExplanationAt` without
  consuming the established endpoint. The generic false-source countermodel
  shows that the ordinary residual-symmetry explanation does not determine
  Witten's full instanton-phase derivation.
- The current-model grounding can be established without, and does not imply,
  the chiral-current anomaly calculation or technical route.
- The grounded residual-symmetry adapter exhaustively transfers every shared
  anomaly-reduction and exact order-`2N` claim to that same selected theory and
  represented gauge system, without importing condensate breaking or vacuum
  counting.
- Residual-order model grounding neither consumes nor implies the coefficient,
  instanton-sector, phase, order, or exact-law route.
- Composite anomaly-vacuum model grounding consumes only the two setup-level
  parent groundings and the paper-local interpretation. It neither consumes
  nor implies anomaly reduction, parent selection, condensate breaking,
  subgroup counting, or the `N`-vacuum conclusion.
- The finite-vacuum adapter constructs one named context-induced model at
  system `SU(N)`, a four-dimensional infinite-spatial-volume regime, parent
  order `2N`, residual order `2`, and predicted count `N`. Its retention
  theorems fix the rank, both regime fields, all three counting values, and all
  five route-used relation families before either counting applicability or
  grounding. Applicability separately requires and proves the proper
  residual-order inequality `2 < 2N`; it is not inferred from the word
  "broken."
- The protected-index adapter now distinguishes four-dimensional `N = 1` SYM
  from a selected periodic finite-volume world, requires the actual
  supersymmetry-preserving finite-volume setup at both endpoints, transports
  an explicitly calculated integer, and transfers all nine
  protected-transport claims.
- `witten_source_transport_and_nonzero_value_realize_protected_index_and_unbroken_vacuum_explanations`
  composes that source-sensitive protected transport with the nonzero-index
  vacuum route. It retains both explanations in the result: regulated
  pairing, zero-mode evaluation, branch selection, and gentle deformation are
  not forgotten when the transported nonzero index and separate spectral
  bridge establish the source-sensitive unbroken-vacuum explanation.
- A false setup cannot fake the direct protected-index result through a
  vacuous transfer calculation, and a bare target prediction without source
  transport is not established. Direct mutation theorems make all seven
  selected objects and nine retained relation families destroy the
  nonvacuous result.
- Setup-complete grounding without a source prediction does not create the
  transport route, and direct outputs attached to an unselected model cannot
  acquire theory/world grounding.
- `grounded_chiral_symmetry_counting_transfers_every_discrete_vacuum_claim`
  separately transfers the complete finite-breaking and vacuum-counting
  route, without deriving it from the index calculation.
- Zero-index underdetermination is modal, not an assumed physical witness.
- The chiral interpretation preserves anomaly, conjecture, counting rule,
  evidence, and large-volume identification as distinct dependencies.
- `conditional_gluino_condensate_and_identity_parent_realize_source_sensitive_anomaly_selected_vacua`
  independently retains the sourced instanton restriction, the sourced
  conditional `Z_(2N) -> Z_2` vacuum count, the sourced composite route, and a
  fourth joining derivation. The last relation explicitly contains the
  separately assumed nonzero gluino condensate and the conditional `N`-vacuum
  count; it never concludes the finite-volume/infinite-volume identification.
- `source_sensitive_witten_vacua_require_separate_large_volume_bridge`
  can produce that identification only from an independently supplied
  `ChiralLargeVolumeIdentificationContract` and finite-volume ground-state
  evidence. The concrete `SU(3)` countermodel has established index magnitude
  three while both the condensate and large-volume identification remain
  formally unestablished.
- Every claim and step has a primary-source anchor.
- Every route has a compositional step-soundness and output certificate.

### Ground Energy From The Same Spectrum

The older general-N candidate-spectrum route takes
`PeriodicSpectralGroundEnergyIdentification` rather than the freely imported
`ZeroEnergyStateSetsGroundStateEnergy` implication. At every periodic volume,
the selected ground-energy readout is the greatest lower bound of the energy
range of the same paired spectral readout used by the index. A checked readable
characterization displays both lower-bound inequalities, every label and every
competing real lower bound. This is an explicit physical identification input,
not a construction of the SYM Hilbert space or self-adjoint Hamiltonian.

Journal pp. 255-257, equation (1), Figure 1 and the nonzero-index inference
use nonnegative energies and actual zero-energy states. In the selected
candidate spectrum, Lean constructs a zero-mode label from the nonzero
transported index. The existing setup supplies positive pair energies;
their nonnegativity and that label prove an attained minimum at zero.
Uniqueness of the identified infimum then gives zero finite-volume ground
energy. No count-to-energy implication or assumed zero ground energy is used
in this primary route. The zero SUSY origin remains in the cofinal limit.

This is a refinement, not an equivalence with the former unrestricted
count bridge. Compatibility routes retain that bridge. The twelve candidate-spectrum
input positions and the then-current thirty core fields were unchanged;
the later canonical count normalization removes two repeated readouts. Physical spectral
completeness, the identification of the reported ground energy with its
infimum and all other unresolved inputs remain explicit and unreviewed.
Attainment is proved in the candidate label spectrum only; the separate
actual-operator routes retain their stronger normalized-vector obligations.

The finite diagnostic compares two inhabited paired spectra: one zero mode
and one positive pair, with index one and minimum zero; and only one positive
pair, with index zero and minimum one and a heat trace at every positive beta.
One spectrum's nonzero index does not identify the other's ground energy.
This is not a nuclear, SYM or other operator realization. It tests the same-
spectrum identification, rather than assigning a conclusion through a flag.
