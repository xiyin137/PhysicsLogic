# Parity-Resolved Fractional Josephson Response

`PhysicsLogic/Framework/ParityResolvedFractionalJosephsonResponse.lean` is
earned independently by Kitaev 2001 and Fu-Kane 2009.

## Computed Parity Sectors

`FiniteMajoranaParity.Data` contains only an actual Majorana pair and a real,
signed coupling. It computes the same pair's occupation parity `P`,
projectors `Pi_plus = (1 + P)/2`, `Pi_minus = (1 - P)/2`, and
Hamiltonian `H = -(t/2) P`. A checked constructor consumes the child's
`NonvacuousCanonicalMajoranaPairAt` and derives
`NonvacuousEffectiveParityPairAt`: both projectors are nonzero, the
Hamiltonian is self-adjoint and parity preserving, and its two blocks have
energies `-t/2` and `t/2`.

The projectors are complementary, orthogonal, self-adjoint idempotents.
Conjugation by a Majorana exchanges them. Any perturbation commuting with
this pair parity has zero blocks between the two sectors. This is an
actual framework composition with `BoundaryMajoranaMode`, independently
used by Kitaev's finite-end and Fu-Kane's single-Andreev-level adapters.

The parity labels do not assert energy ordering when the coupling changes
sign. Pair occupation parity is not automatically the physical parity of a
full wire, and conservation of total parity does not imply conservation of
a subsystem's parity. The finite algebra establishes no phase-cycle law,
current, protection lifetime, bulk gap, anomaly, or material realization.
In particular it is not a replacement for the separate fractional-Josephson
route below.

## Shared Route

The route selects:

1. a superconducting junction in a declared regime;
2. two physically distinct sectors with opposite fermion parity;
3. a paper-local condition retaining the selected parity branch;
4. a local junction description that returns after a `2pi` phase advance;
5. a paper-local branch calculation that exchanges the sectors after `2pi`
   and returns each sector after `4pi`;
6. a separate current calculation establishing that the fixed-sector current
   is not `2pi` periodic and is `4pi` periodic;
7. a paper-local interpretation of this response as a fractional Josephson
   effect.

`SelectedParityResolvedJosephsonSetupAt` is the pre-output boundary: exact
paper semantics together with an actual superconducting junction, two
physically distinct opposite-parity sectors, and the paper-local branch-
retention condition. The proof-free model retains all six selected indices
and all eleven proposition-valued relation families used by the route. The
context owns the selected junction, sectors, advances, and regime, and its
`selectedModel` is the unique exact model accepted by establishment or
grounding. A candidate therefore cannot choose the physical data against
which it is judged.

`EstablishedParityResolvedFractionalJosephsonResponseAt` is output-led. It
stores that exact inhabited setup and the seven direct response outputs:
local `2pi` return, `2pi` sector exchange, return of each sector after `4pi`,
failure of `2pi` current periodicity, `4pi` current periodicity, and the
fractional-effect conclusion. Checked eliminators reconstruct the branch,
current, and interpretation contracts and the complete technical route.

The checked
`NonvacuousParityResolvedFractionalJosephsonResponseAt` endpoint consumes
the direct outputs and keeps the inhabited physical content
together: the superconducting-junction setup, parity sectors and branch
retention, local `2pi` return, `2pi` sector exchange, both `4pi` sector
returns, non-`2pi` and `4pi` fixed-sector current facts, and the fractional
effect. It deliberately drops exact context equality while retaining every
setup and output needed for the response itself.

Its grounded form separately records the theory using the exact model and the
physical junction represented by it, then transfers all fifteen shared
claims to both. The generic grounding constructor uses the exact selected
junction setup, theory use, world representation, and conditional claim
transfers. It does not assume local return, sector evolution, current
periodicity, the fractional-effect output, either calculation, route
applicability, or an established fractional response. Directional
countermodels show both that setup grounding can precede every response output
and that all response outputs without the junction setup cannot ground.

## Structural Explanation

The complete route also projects to the mature structural-explanation
contract. A typed branch constraint retains the selected junction, two parity
sectors, `2pi` and `4pi` advances, and regime. A separate typed phenomenon
retains the selected junction and regime of the fractional response. The
constraint is satisfied only by the exact selected setup together with the
branch-evolution calculation, current-period calculation, and physical
fractional-effect interpretation. Kitaev and Fu-Kane independently derive
the explanation from their established responses.

Finite countermodels show that branch exchange without a current response,
and a calculated `4pi` current without the fractional-effect interpretation,
do not structurally explain the phenomenon. The projection asserts no
experimental observation, exact crossing protection, Majorana ontology, or
universal Josephson mechanism.

## Source-Sensitive Explanation

The ordinary structural explanation deliberately forgets how the branch was
obtained. `ParityResolvedBranchDerivationConstraint` pairs the same shared
branch constraint with one typed paper-local derivation and a
proposition-valued realization relation. Kitaev supplies
`finiteMajoranaWireParityCycleAndLocalizedJosephsonBranch`; Fu-Kane supplies
`andreevCrossingParityAnomalyAndFixedParityCurrent`.

Kitaev's relation starts before the local Josephson result. It retains the
finite-chain setup and tunneling calculation, constructs the adiabatic phase
cycle, requires localization of the transported quasiparticle, executes the
Josephson response calculation, and preserves the paper's two negative scope
statements about physical realization and fault-tolerant gates. Fu-Kane's
relation starts from the QSHI junction setup, calculates the Andreev spectrum,
derives the protected parity anomaly, imposes the short low-temperature
single-level regime, executes the fixed-parity current calculation, and
preserves the absence of an experimental observation.

Paper-local intermediate theorems make those differences inspectable without
unfolding conjunction positions. Kitaev's source relation exposes electron
transfer between the wire ends, retained quasiparticle localization, the
`2pi`-periodic two-valued energy, and its finite-length avoided crossing.
Fu-Kane's source relation exposes the protected Andreev crossing, QSHI bulk
parity transfer with total parity conserved, the physically distinct global
flux-inserted Hamiltonian, and the opposite branch currents.

Each adapter reconstructs the common route directly from those raw premises
before invoking the generic source-sensitive explanation theorem. The source
exposure theorem recovers the selected derivation relation; a separate theorem
forgets it and recovers the ordinary structural explanation. A finite
countermodel completes the common response and ordinary explanation while its
source relation is false. Successful `4pi` branch response therefore cannot
retroactively identify either original derivation.

## Independent Realizations

Kitaev retains a transported quasiparticle localized on a Majorana-wire
junction. Its phase-cycle and Josephson calculations supply branch exchange,
branch return, and the fixed-parity current period. The finite-chain avoided
crossing, two-valued `2pi`-periodic energy, Majorana number, Pfaffian
criterion, proposed material realization, and gate proposal remain local.
Its named setup adapter is supplied by the paper-local `JosephsonTestSetup`.

Fu-Kane retains local fermion-parity conservation in a quantum-spin-Hall
Josephson junction. Its Andreev-level and current calculations supply the
same branch evolution and response. Exact crossing protection, bulk parity
transfer, the parity-anomaly interpretation, switching rates, telegraph
noise, the HgCdTe proposal, and experimental status remain local.
Its named setup adapter requires the paper-local `FractionalResponseSetup`
and the explicit absence of parity-violating transitions needed to retain the
selected branch.

## Logical Cautions

- Two parity sectors and a retention condition do not calculate branch
  exchange or return.
- Branch exchange does not calculate a current response.
- A `2pi`-periodic local Hamiltonian is compatible with a non-`2pi`,
  `4pi`-periodic selected branch.
- The implication-valued branch, current, and interpretation contracts can
  all hold when the superconducting-junction setup is false. Even declaring
  all direct outputs true cannot establish or ground the selected response
  without that setup.
- A completed technical route does not supply theory/model/world grounding.
- A completed technical route and ordinary structural explanation do not
  supply a paper-local derivation relation.
- Exact theory/model/world grounding does not supply the technical route.
- Theory and world declarations do not reconstruct a missing branch
  calculation.

The paper-local countermodels also keep the source-specific branch and scope
data. Kitaev retains two parity branches, a locally `2pi`-periodic two-valued
energy, a `4pi` selected-branch current, a proposed signature, and no
validated material. Fu-Kane retains two parity sectors, an explicit
parity-changing transition and crossing gap when conservation fails, a
`2pi` local Hamiltonian with a `4pi` branch current, and a positive noise
prediction with no completed observation. The shared response is therefore
not earned by naming a crossing, current, or experiment.

An exhaustive mutation audit still proves that every selected index and
relation family matters to exact model retention. A separate route-shaped
finite witness proves the direct endpoint, then changes each of the six
selected indices and eleven relation families one at a time; every mutation
destroys the same nonvacuous response proposition.
