# Witten 1981 Dynamical Breaking of Supersymmetry

## Primary Source

- Edward Witten, *Dynamical Breaking of Supersymmetry*, Nuclear Physics B
  188 (1981), 513-554.
- DOI: `10.1016/0550-3213(81)90006-7`.
- `references/paradigm/qft/witten-dynamical-supersymmetry-breaking-1981/`
  contains the complete original 42-page article scan and bibliographic
  provenance. No author TeX source is known to be available.

## Target

Parse the paper's eight principal logical routes:

1. the Hamiltonian sum-of-squares criterion, zero-energy supersymmetric
   vacuum, positive ground energy in the broken phase, and Goldstino
   current-algebra argument, with derivative supercurrent creation kept
   distinct from the nonderivative surface-term coupling;
2. finite-order perturbative protection for semisimple gauge groups and the
   fundamental-`U(1)` `D`-term exception;
3. the exact supersymmetric-quantum-mechanics example in which two tree
   vacua survive every finite perturbative order but no normalizable exact
   supersymmetric state exists;
4. the `2+1`-dimensional monopole-instanton calculation, its two fermion zero
   modes, discrete cancellation, and the deformation that permits a nonzero
   supersymmetry-breaking order parameter;
5. the preliminary four-dimensional conditions, plausible grand-unified
   scale estimate, obstruction from four zero modes, raised three-fermion
   saturation loophole and its qualified simple-model closure, and the
   separate deferred unbroken-gauge two-zero-mode possibility;
6. the pure-supergravity obstruction and the conditional gravity-plus-matter
   two-zero-mode route;
7. the conditional supersymmetric-technicolor proposal and the failure of
   chiral breaking alone to establish supersymmetry breaking;
8. the explicit qualitative scope, global-versus-local vacuum-energy
   distinction, and unresolved four-dimensional question.

## Actual Zero Modes

The first-order spin equations now act on complex functions on the real
line. Their exponential integrating-factor solutions retain the actual
Planck constant, and normalizability requires Lebesgue L2 membership and
a nonzero initial coefficient. The source formula contract supplies a
quantitative inequality on actual primitive tails, not just leading-sign
labels. Conversion from the source's qualitative large-field hypothesis to
that inequality is an explicit mathematical-calculation input. The selected
`W(x)=x^2-1` polynomial proves the inequality and excludes every nonzero
normalizable solution in either component.

The shared interface is also used in the 1982 large-field diagnostic, with
independent differential consumer tests at `hbar=2` and different wells.
This does not construct a self-adjoint Hilbert-space operator realization,
identify a regulated trace, or eliminate the separate exact-state-count
and supersymmetry-breaking interpretation inputs.

## Logical Cautions

- The paper does not establish a realistic four-dimensional dynamical
  supersymmetry-breaking mechanism.
- Finite-order nonrenormalization does not establish nonperturbative
  unbroken supersymmetry.
- A massless fermion is a Goldstino only when the supercurrent has the stated
  nonderivative coupling.
- A derivative supercurrent coupling can create a massless fermion without
  supplying the surface term, so it does not establish a Goldstino.
- The `2+1`-dimensional instanton and anti-instanton contributions cancel
  unless the relevant discrete symmetry is broken.
- The four-dimensional zero-mode argument blocks the straightforward target
  matrix element; it is not a proof that all four-dimensional mechanisms are
  impossible.
- Four zero modes alone do not close the possible three-fermion supercurrent
  coupling; Witten separately reports that detailed analysis appears to
  exclude it only in reasonably simple models.
- Instantons in the broken gauge sector and unbroken gauge sector retain
  different zero-mode status. The unbroken-sector two-zero-mode possibility
  is postponed, not promoted to an established breaking mechanism.
- Gravity-plus-matter and technicolor routes remain author-qualified
  possibilities.
- Global supersymmetry's positive-vacuum-energy criterion is not silently
  extended to supergravity.

## Source-Valued Physical Content

The opening charge-square argument now has an actual operator
representation. Its source normalization is `H = sum_alpha Q_alpha^2`
with four charges, not a separate `H = Q_alpha^2` for each charge.
Admissibility is identified with norm one, the paper's state energy with
the actual Hamiltonian expectation on admissible states, and charge
annihilation with the actual linear action. These correspondences derive
the former Hamiltonian-square calculation input.

Ground-state attainment remains a separate premise for the positive-energy
breaking criterion. Two new fidelity tests use an actual infinite-dimensional
supersymmetric system to show that zero energy infimum need not be attained
and that strictly positive energy for every normalized state need not give a
uniform positive gap. This constructed boundary is not Witten's analyzed
quantum-mechanics potential or a finite-volume field-theory spectrum.
Symmetric common-domain operators do not assert essential self-adjointness,
the full super-Poincare algebra, or the supergravity criterion.

The current-algebra route retains the original pp. 517-518 equations:
`E = f^2`, the `|x|^-3` current-correlator falloff, surface residue `f^2`,
and a separate derivative matrix element `g*p` that vanishes at zero
momentum. Positive vacuum energy therefore proves a nonzero nonderivative
Goldstino coupling; falloff or derivative coupling alone does not.

The supersymmetric-quantum-mechanics route retains equations (28)-(31):

`Q1 = (sigma1*p + sigma2*W)/2`;

`Q2 = (sigma2*p - sigma1*W)/2`;

`H = (p^2 + W^2 + hbar*sigma3*W')/2`;

All four supercharge Pauli-axis assignments and the independent `sigma3`
Hamiltonian axis are retained as explicit typed data, not inferred from
coefficient names.

`W(x)` is arbitrary subject to `|W(x)| -> infinity`; figure 7b has two
classical zeros. Equation (30) is `dpsi/dx = W*sigma3*psi/hbar`, and equation
(31) is the integral solution
`psi(x) = exp[(sigma3/hbar)*integral_0^x W(y)dy]*psi(0)`.

An even zero count gives the same sign of `W` at both spatial tails, so its
integral has opposite signs there. The paper explicitly illustrates this with
`W ~ x^4` and `integral W ~ x^5`. Lean proves that neither exact spin
component is normalizable on both tails even though two tree-level vacua
exist and every finite perturbative vacuum-energy coefficient vanishes. A
separately named quadratic polynomial is only an inhabited verification
witness for this general argument; it is not attributed to the paper.

The `2+1`-dimensional model retains equation (32),
`V=(lambda^2/2)*phi^2*(phi^2-a^2)^2`; Lean proves that both `phi=0` and
`|phi|=a` have zero classical potential energy. It explicitly selects an
adjoint Higgs triplet and the `|phi|=a` vacuum that breaks `SU(2)->U(1)`,
leaving one massless gauge boson and its massless fermionic partner. The
distinct `phi=0` vacuum remains an unresolved strongly coupled `SU(2)`
branch. The analyzed branch retains
monopole charges `+1` and `-1`, quantized magnetic flux, the magnetic Bianchi
identity, and its bulk-to-surface insertion `(2*pi*a/e)*Q`, as well as exactly
one gaugino and one Higgsino zero mode in each sector, vacuum insertion
capacity zero, and the species-resolved mixed-bilinear insertion. Equal
positive undeformed weights cancel in
the signed sum. Subject to the paper's argued theta-independence, a pure
total-derivative theta term does not implement the physical deformation;
genuine discrete-symmetry breaking yields unequal weights and a provably
nonzero signed order parameter. This remains a lower-dimensional result and
does not establish four-dimensional supersymmetry breaking.

The independent fidelity certificate has **29 inhabited physical boundaries**,
including the original four-dimensional loophole and scope distinctions plus
the current residue, two-tail normalizability, independent Pauli axes,
Hamiltonian spin term, Higgs-vacuum branch, adjoint triplet, massless
Goldstino candidate, magnetic Bianchi identity, zero-mode insertion
capacities, signed cancellation, genuine deformation, dimension mismatch,
and finite-order-versus-exact-energy distinctions.

## Lean Semantics

`PhysicsLogic/Papers/WittenDynamicalBreaking1981.lean` defines paper-local
states, regimes, supercharges, fermions, auxiliary fields, instanton sectors,
effective operators, order parameters, and local/global supersymmetry
predicates.

The Hamiltonian identity, current algebra, superspace nonrenormalization,
wavefunction normalizability, instanton zero-mode saturation,
Rarita-Schwinger mass generation, and strong-coupling binding are named
proposition-valued calculation hypotheses with exact outputs. Checked Lean
theorems compose those outputs into the paper's conclusions.

The current-algebra lane now defines `GoldstinoAt` as the conjunction of a
massless neutral fermion and the nonderivative supercurrent coupling. The
separate `DerivativeSupercurrentCouplingQualificationAt` proposition retains
Witten's p. 518 warning that a derivative coupling is insufficient, and a
finite derivative-only countermodel blocks collapsing the two couplings.

The quantum-mechanics and `2+1`-dimensional routes keep their final physical
bridges explicit. Absence of an exact invariant state becomes dynamical
breaking only through the selected exact-state-count criterion. A nonzero
deformed instanton order parameter becomes supersymmetry breaking only
through the selected order-parameter criterion. Neither bridge is smuggled
into a route theorem as an untracked argument.

The four-dimensional lane now keeps Witten's p. 547 qualification intact.
The four-zero-mode obstruction is followed by a separate proposition for the
three-fermion channel that could absorb the remaining modes if the
supercurrent coupled to it, together with the reasonably-simple-model scope
and the reported analysis that appears to exclude that coupling. A second
proposition separates broken-gauge instantons, which retain four zero modes,
from unbroken-gauge instantons annihilated by two supercharges and carrying a
deferred two-zero-mode possibility. Neither proposition establishes a
realistic four-dimensional mechanism.

Witten 1981 and Witten 1982 independently realize
`Framework/SupersymmetricVacuumEnergy.lean`. The shared framework contains
the repeated unbroken route from zero-energy-state evidence through the
ground-energy bridge and the nonzero-energy breaking criterion. This paper
also realizes the separate breaking route from absence of zero-energy states
and its full bidirectional vacuum criterion. Both routes first consume the
named exact regime-selection adapter. The established unbroken and breaking
results are output-led: exact selection plus direct nonvacuous branch facts;
their complete routes are reconstructed from those facts. Supercharge
algebra, index theory, Goldstini, instantons, and supergravity stay
paper-local.

The repeated unbroken route also has a source-sensitive structural
explanation. Its typed 1981 derivation token is realized only by the actual
Hamiltonian-square calculation, ground-state calculation, and zero-state
premise. The source-sensitive explanation entails the ordinary shared
explanation after forgetting that provenance, but it is not identified with
Witten 1982's finite-volume nonzero-index derivation.

The shared calculation is additionally separated from the theory and physical
vacuum it represents. The named proof-free global model retains the selected
regime, calculated ground energy, zero-energy value, and the paper's complete
zero-state, ground-energy, and breaking predicates. The context owns that
regime and exposes the model as `selectedModel`; a candidate
cannot choose another regime. The retention certificate proves no route
premise. The theory and world bridges identify
that model independently of the Hamiltonian sum-of-squares, selected-ground-
state calculation, zero-state premise, and symmetry conclusion. Separate
grounded theorems combine this same grounding with the zero-state unbroken
route or no-zero-state breaking route. Neither adapter applies the global
vacuum-energy criterion to local supergravity.

The source anchor is the original journal pp. 515-516: the Hamiltonian is a
sum of supercharge squares, zero energy is equivalent to annihilation by all
supercharges, and absence of such a state gives positive ground energy. Two
countermodels show that even all direct branch outputs at another regime do
not establish a result at the context-selected physical regime.

`SourceMap.lean` records eight source-anchored routes.
`Coverage.lean` interprets every atom and proves a semantic certificate for
every route.

## Non-Goals

- proving the Hamiltonian, current-algebra, superspace, or instanton
  calculations;
- proving existence of a four-dimensional breaking mechanism;
- treating the scale estimate as current phenomenology;
- identifying chiral-symmetry breaking with supersymmetry breaking;
- promoting gravitational or technicolor expectations to established
  dynamics;
- defining a generic supersymmetric quantum field theory.

## Acceptance

- The original paper is archived and checksum-audited.
- Implication-valued calculations, criteria, and physical bridges are
  premise-free source contracts; only result steps consume checked premises.
- Every nonempty result step reconstructs its exact declared `ClaimsHold`
  inputs, and no route certificate is used as a hidden source of semantic
  conclusions.
- The global vacuum criterion is derived from explicit state, energy, and
  supercharge predicates.
- The Goldstino result retains the nonderivative supercurrent coupling through
  `GoldstinoAt`; a source-mapped derivative-coupling qualification and finite
  countermodel prevent a derivative coupling from being promoted to a
  Goldstino surface term.
- `SelectedGoldstinoCurrentFormulaAt` retains the original `E = f^2`,
  `|x|^-3` surface residue, and vanishing derivative soft matrix element.
- `SelectedQuantumMechanicsFormulaAt` retains both printed supercharges,
  all five typed Pauli-axis assignments, the spin-dependent Hamiltonian,
  an arbitrary growing two-zero
  superpotential, its actual antiderivative and integral solution, equal
  asymptotic superpotential signs, and all four spin-tail coefficients.
- `SelectedMonopoleZeroModeFormulaAt` retains opposite signed monopole
  charges, the selected `SU(2)->U(1)` Higgs-triplet vacuum, its unique
  massless gauge boson and fermionic partner, quantized magnetic flux,
  the Bianchi-reduced `(2*pi*a/e)*Q` insertion, exactly two zero modes
  per sector, distinct vacuum/bilinear capacities, and undeformed
  cancellation; the unbroken `SU(2)` vacuum remains unresolved.
- `SelectedMonopoleDeformationFormulaAt` requires genuinely unequal deformed
  weights and non-total-derivative discrete breaking before the signed
  order parameter becomes nonzero.
- Twenty-nine independently realized fidelity boundaries exclude incorrect
  physical converses and promotion of a three-dimensional example to a
  four-dimensional mechanism.
- Perturbative, exact, semiclassical, obstructed, expected, and unresolved
  routes retain distinct statuses.
- Both lower-dimensional examples terminate in substantive checked theorems.
- The quantum-mechanics exact-state-count criterion and the `2+1`-dimensional
  order-parameter criterion are separate source-mapped propositions.
- The four-dimensional route exposes the two-versus-four zero-mode mismatch.
- The four-dimensional route retains the three-fermion saturation loophole,
  its qualified simple-model exclusion, and the deferred unbroken-gauge
  two-zero-mode sector as distinct source-mapped propositions.
- The three-fermion and gauge-sector assessments are independent source
  inputs; the bare four-zero-mode count does not manufacture either one.
- The pure-supergravity obstruction and gravity-plus-matter conditional route
  are separate.
- Every claim and step has a primary-source page anchor and semantic
  realization.
- `all_routes_are_semantically_realizable` reconstructs all eight route
  certificates from the raw source-facing inputs; the older exhaustive name
  is an alias of that stronger theorem.
- The narrow shared vacuum-energy framework has two active paper clients.
- Both global vacuum-energy branches have explicit theory/model/world
  grounding independent of their technical routes, while the local-
  supergravity route remains outside that grounding.
- Source, policy, build, formal-logic, and axiom audits pass.
