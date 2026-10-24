# Boundary Majorana Mode

`PhysicsLogic/Framework/BoundaryMajoranaMode.lean` is earned independently by
Kitaev 2001, Oreg-Refael-von Oppen 2010, and Fu-Kane 2009.

## Actual Fermionic Operators

`FermionicModeAlgebra` supplies a finite matrix representation shared by
Kitaev's equations (1)-(3), Fu-Kane's BdG redundancy and equation (5), and
Oreg-Refael-von Oppen's equation (6). Raw data contain annihilation operators
and complex coefficient maps, not proofs of their physical properties.
Canonical anticommutation is an explicit premise. Creation operators are
actual adjoints, and a linear mode is the computed finite operator sum.

On a nonempty canonical representation, taking its anticommutators with the
elementary operators extracts both coefficient maps. Consequently literal
self-conjugacy is equivalent to conjugate annihilation/creation coefficients.
A nonzero coefficient supplies an actual nonzero self-adjoint operator through
`NonvacuousLinearMajoranaAt`. Its square is the sum of squared coefficient
norms times the identity; self-conjugacy alone does not fix normalization.

For a canonical fermion `a`, the computed pair
`c1 = a + a_dag`, `c2 = -i (a - a_dag)` is self-adjoint, anticommutes,
and has unit squares. Its parity is `P = -i c1 c2 = 1 - 2 a_dag a`.
The finite coupling `H_t = (i t/2) c1 c2` preserves this parity but has
commutators `[H_t,c1] = -i t c2`, `[H_t,c2] = i t c1`.
Nonzero coupling therefore rules out exact zero modes for these end operators.

For a Hermitian Hamiltonian, adjoint eigenoperators have opposite signed
commutator energies. A nonzero self-adjoint eigenoperator must have zero
energy, but a selected zero-energy operator need not itself be self-adjoint.
At least one of its two Hermitian components is a nonzero zero-energy
operator. This representative choice is explicit in the Fu-Kane adapter.
Oreg's literal imaginary rephasing is kept separate from a self-adjoint
representative rather than silently changed.

These theorems do not establish spatial localization, a gapped bulk phase,
continuum point-field anticommutation, or physical realization of the finite
mode representation. Those inputs retain their existing paper-local roles.
The parity-response framework consumes the actual nonvacuous canonical pair,
not merely the name of this module.

## Shared Route

The selected description is valid in a declared regime and represents a
superconducting physical system. Two Hamiltonians govern that system and
belong to physically distinct phases separated by a selected interface. The
two selected phase objects must also be unequal: a nominal
`phasesPhysicallyDistinct` predicate cannot make one phase occupy both roles.

A paper-local bulk calculation must establish:

- selection of both phases by the paper's own bulk criterion;
- a bulk spectral gap in each phase.

A separate paper-local boundary calculation must establish:

- solution of the interface equation for the selected boundary description;
- localization at the interface;
- zero energy for that boundary description;
- self-conjugacy of the selected mode.

Only the conjunction of setup, bulk calculation, and boundary calculation is
route-applicable. The checked theorem then establishes a boundary Majorana
mode by retaining the selected physical setup and the eight realized bulk
and boundary outputs. It does not store the implication-valued calculations
inside the established result. Named theorems reconstruct those calculations,
and hence the complete route, from the retained outputs when needed.

The established route also projects to the model-level
`NonvacuousBoundaryMajoranaModeAt` proposition. This direct proposition does
not quantify over a hypothetical setup: at one selected description, system,
pair of unequal phase roles, interface, mode, and regime, it requires the
setup relations, both phase selections and gaps, boundary equation,
localization, zero energy, and self-conjugacy to hold together.

## Paper Realizations

Kitaev maps its trivial and nontrivial chain domains, boundary root equation,
end localization, zero energy, and Majorana self-conjugacy to the shared
route. Its direct nonvacuity adapter is anchored to the author TeX discussion
of gapped domains, boundary roots, and unpaired localized end modes at lines
358-400.

Oreg-Refael-von Oppen map their spin-gap and superconducting-gap domains,
chemical-potential interface, matched decaying wavefunctions, zero energy,
localization, and self-conjugacy to the same route. Their direct adapter is
anchored to author TeX lines 82-121, where the two gapped regimes and exact
zero-energy self-adjoint interface solution are stated.

Fu-Kane map their superconducting-gap- and magnetic-gap-dominated regions,
physical interface, comparison of `Delta_0` with `|M|`, and the localized
zero-energy self-conjugate mode to the route. Their boundary calculation
retains the low-energy SSH reduction, sign-changing mass, and explicitly
imported known SSH zero-mode result as paper-local semantics. The separate
BdG relation and explicit self-conjugate representative identify the selected
operator; zero energy alone does not fix an arbitrary operator's adjoint.
Their direct adapter is anchored to author TeX lines 92-142.

The shared component does not equate Kitaev's Majorana-number criterion with
Oreg's gap-closing criterion or Fu-Kane's gap-dominance criterion. Each
remains an explicit paper-local bulk calculation, and the three boundary-mode
calculations are likewise not identified.

## Structural Explanation

The complete route projects to `StructuralExplanationContext` through a
typed `GappedPhaseInterfaceConstraint` and a separate
`LocalizedZeroEnergySelfConjugateModePhenomenon`. The constraint retains the
selected description, governed system, two Hamiltonians, two unequal
physical phases, interface, and regime. It is satisfied only through the
complete selected interface route: valid setup, both paper-local bulk
classifications and gaps, and the paper-local boundary-equation calculation.

The explained phenomenon retains the actual description, interface, and
mode. It obtains only when that mode solves the boundary equation, is
localized at the interface, has zero energy in the selected description, and
is self-conjugate. Kitaev, Oreg-Refael-von Oppen, and Fu-Kane each derive this
same structural form from their own complete route without identifying their
bulk criteria or interface calculations.

The finite classified-bulk countermodel has two unequal physically distinct
gapped phases and a separating interface, but every boundary-mode relation is
false. It therefore refutes the shortcut from phase labels and gaps to either
the boundary Majorana phenomenon or its structural explanation. The
projection asserts neither topological protection under perturbations nor
braiding, fault tolerance, or material realization.

## Source-Sensitive Explanation

`GappedPhaseInterfaceDerivationConstraint` strengthens the ordinary
constraint with a typed paper-local derivation and a proposition-valued
realization relation. Satisfaction requires that derivation independently and
the complete `BoundaryMajoranaRouteApplicableAt`; it cannot be obtained from
the shared endpoint alone. The generic theorem executes the bulk and boundary
calculations directly and is policy-forbidden from consuming an established
Majorana result, the direct nonvacuous endpoint, or the ordinary structural
explanation.

The three source tokens retain different physical arguments. Kitaev retains
the gapped open-chain domains and boundary-root construction. Fu--Kane retains
the superconducting/magnetic mass calculation, imported SSH sign-changing-
mass zero mode, and separate BdG self-conjugacy identification. Oreg--Refael--
von Oppen retain the homogeneous BdG gap criterion, chemical-potential profile
crossing, matched decaying interface wavefunction, and the governance facts
used by the selected wire model. The source-sensitive explanation entails the
ordinary one, but a finite converse model retains the complete route,
established endpoint, and ordinary explanation while interpreting the source
relation as false.

## Grounding

The calculation model, physical theory, and represented system are distinct.
Each paper supplies its own interpretation and proves theory/model/world
grounding before obtaining a grounded shared result. Grounding requires the
exact selected setup: a valid description, the governed superconducting
system, unequal physically distinct phase roles, and their separating
interface. Exact model selection alone is insufficient. Named certificates
then transfer every retained interface, bulk, boundary, and
established-result claim to the selected theory and represented wire or QSHI
edge system.

The paper adapters expose that boundary without consuming their completed
mode results. Kitaev uses `BoundaryMajoranaGroundingSetup`, Fu--Kane uses
`MajoranaInterfaceSetup`, and Oreg--Refael--von Oppen uses
`ChemicalInterfaceGroundingSetup`. Their grounding constructors consume
those paper-local physical setups but no bulk-classification, gap,
boundary-equation, localization, zero-energy, or self-conjugacy output.

## Exclusions

The neutral common route requires no lattice-chain, semiconductor, QSHI,
spin-orbit, Zeeman, superconducting-mass, magnetic-mass, chemical-potential,
SSH, Pfaffian, Majorana-number, explicit-wavefunction, Josephson, braiding,
protected-qubit, or material-realization premise. Separate source-valued
readouts retain the paper-specific physical distinctions described below.

Countermodels show that:

- implication-valued bulk and boundary calculations can both hold under a
  false setup without exhibiting a direct boundary Majorana mode;
- an interface setup does not supply the bulk classification;
- two classified gapped phases do not solve the boundary equation;
- two classified gapped phases do not structurally explain a boundary mode;
- a completed route and ordinary explanation do not identify its paper-local
  derivation;
- a localized zero-energy mode need not be self-conjugate;
- nominal phase and interface predicates cannot turn one selected phase into
  two distinct bulk phases;
- the selected setup can be grounded while all later outputs remain false;
- all bulk and boundary outputs without the selected setup cannot be grounded;
- a completed technical calculation does not supply semantic grounding.

The three paper-local countermodel suites retain the different physics that
make these exclusions meaningful. Kitaev keeps a positive bulk gap,
finite-chain tunneling and splitting, different on-site and shifted boundary
mode counts, and odd normal-state Fermi-point parity with no pairing gap.
Fu-Kane keeps the nonnegative pairing/combined-gap domain and magnetic
criterion, together with two parity sectors and an explicit parity-violating
transition when crossing protection fails. Oreg keeps the printed central
gap `|B - sqrt(Delta^2 + mu^2)|`, a positive finite-momentum gap, an
interface-equation residual, localization, zero energy, and a distinct
self-conjugacy mismatch. These are value-level witnesses, not renamed
truth-value labels.

## Direct Activity

A separate finite Boolean witness realizes
`NonvacuousBoundaryMajoranaModeAt` with genuinely different selected phase
roles. Nine selected-index mutations and twelve retained-relation mutations
each destroy that direct proposition. This activity audit is separate from
the older exact-model retention audit: it checks that the shared inference
uses every selected object and physical relation in an inhabited route, not
merely that record fields are preserved.

## Source-Valued Chain, Wire, and Edge Audit

Kitaev's governed chain witness retains the solvable point `mu = 0` and
`Delta = w > 0`, the distinct on-site and shifted Majorana couplings, two
opposite-parity endpoints, and the actual topological requirements
`2 |w| > |mu|`, `Delta != 0`, and two decaying boundary roots. A finite wire
has `t exp(-L/xi) > 0`; exact finite-length ground-state degeneracy is
explicitly rejected.

Oreg-Refael-von Oppen's independent wire witness uses
`E_0 = |B - sqrt(Delta^2 + mu^2)|`, with `B = 5`, `Delta = 3`, and a
critical chemical potential `mu = 4`. The `mu = 0` and `mu = 5` sides are
topologically distinct, and a spatial interface is required. A linear mass
profile has separate zero and positive oscillator branches. A sign-changing
pairing profile instead admits two mutually splittable modes, so it cannot
be silently identified with a single-Majorana chemical-potential wall.

Fu-Kane's source branch retains opposite superconducting and magnetic mass
signs, `E(phi) = sqrt(D) Delta cos(phi/2)`, and the distinction between a
`2 pi`-periodic Hamiltonian and a `4 pi` branch with conserved local parity.
Local parity exchange restores `2 pi` equilibrium while global parity remains
conserved. Claimed fault-tolerant braiding, already realized nanowire
networks, and experimentally observed telegraph noise remain unestablished.
