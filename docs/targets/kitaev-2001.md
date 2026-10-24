# Kitaev Majorana-Wire Target

## Primary Source

Alexei Kitaev, *Unpaired Majorana Fermions in Quantum Wires*,
arXiv:cond-mat/0010440v1 (October 27, 2000), published in 2001.

The original PDF, author-source archive, extracted TeX, and figures are in:

- `references/paradigm/condensed-matter/kitaev-2001/`

## Formal Scope

`PhysicsLogic/Papers/Kitaev2001.lean` must capture:

1. the exactly solvable inter-site pairing point and its unpaired endpoint
   Majorana operators;
2. the two orthogonal ground states and their opposite fermion parities;
3. the boundary-root calculation distinguishing the trivial and Majorana
   gapped domains;
4. the fact that a local Majorana-index shift does not establish physical
   equivalence of boundary phases;
5. finite-length end-mode tunneling, exponential energy splitting, and
   persistence under small parity-preserving interaction;
6. the adiabatic `2pi` superconducting-phase cycle and its parity-resolved
   action on the two-state sector;
7. the `Z2` Majorana number, stacking rule, and closed-loop parity diagnostic;
8. the noninteracting ground-parity/Pfaffian relation and endpoint-Pfaffian
   formula;
9. the weak-pairing odd-Fermi-point criterion together with the indispensable
   superconducting gap-opening condition;
10. the conditional `4pi` Josephson-current response, the more precise
    two-valued `2pi`-periodic energy, and finite-size avoided crossing;
11. the speculative status of material realization and quantum-gate claims as
    separate source-mapped open obligations.

## Shared Framework Boundary

Oreg-Refael-von Oppen 2010 and Fu-Kane 2009 supply independent uses needed to
extract and retain `Framework/BoundaryMajoranaMode.lean`. The Kitaev adapter
maps only:

- two physically distinct gapped superconducting phases;
- a physical interface separating them;
- the paper-local bulk phase calculation;
- the separate root and boundary-condition calculation producing a
  localized, zero-energy, self-conjugate endpoint mode.

The source-anchored adapter from author TeX lines 358-400 projects the
established route to a direct
`NonvacuousBoundaryMajoranaModeAt` proposition. It therefore exhibits one
selected chain description, two unequal phase roles, one interface, and one
localized zero-energy self-conjugate mode, rather than relying only on
implication-valued calculations.

The adapter separately exposes the exact selected shared setup used by
theory/model/world grounding. Grounding therefore retains the governed
superconducting chain, unequal phase roles, and separating endpoint before
any bulk or boundary output is transferred. The established endpoint stores
that setup plus the realized outputs; the calculation route is reconstructed
by named shared theorems. `BoundaryMajoranaGroundingSetup` is the paper-local
pre-output proposition, and
`boundary_majorana_grounding_setup_realizes_shared_selected_setup` maps it to
the shared boundary.

The source-sensitive adapter uses the typed token
`gappedOpenChainBoundaryRootsAndUnpairedEndMode`. Its realization relation
requires `BoundaryPhaseSetup` and `BoundaryModeCalculation` directly, and
`boundary_root_inputs_realize_source_structural_boundary_majorana_explanation`
constructs the shared route from those inputs. It does not accept a
`BoundaryPhaseResult`, established shared endpoint, or ordinary structural
explanation as a premise.

Fu-Kane 2009 independently supplies the same narrower parity-resolved
Josephson inference, earning
`Framework/ParityResolvedFractionalJosephsonResponse.lean`. The Kitaev
adapter maps only the two opposite-parity sectors, quasiparticle localization
as the branch-retention condition, local `2pi` Hamiltonian return, `2pi`
branch exchange, `4pi` branch return, and the fixed-parity current response.
Its shared context owns the wire junction, the even and odd sectors, the
`2pi` and `4pi` advances, and the selected unit regime; the adapter uses that
  context's exact `selectedModel` with all eleven relation families.
  `kitaev_inputs_realize_selected_fractional_josephson_setup` derives the
  exact inhabited shared setup from the paper-local `JosephsonTestSetup`.
  The independent grounding theorem consumes that setup but not local return,
  sector evolution, current periodicity, the fractional-effect output, either
  calculation, the route, or the established response.

The local Josephson result additionally projects to
`NonvacuousParityResolvedFractionalJosephsonResponseAt`. The direct
proposition keeps the superconducting junction, opposite-parity sectors,
localized-branch retention, local `2pi` return and branch exchange, both
`4pi` branch returns, non-`2pi`/`4pi` fixed-parity current facts, and the
fractional-effect interpretation together. The output-led established result
stores the same direct outputs and reconstructs all route contracts. A model
with every response output but no junction setup cannot establish or ground
the response; a separate finite witness loses the direct endpoint under each of six
selected-index and eleven relation-family mutations.

The source-sensitive response adapter starts earlier than
`JosephsonTestResult`. The relation
`kitaevFractionalJosephsonDerivationObtains` retains the finite-chain setup and
end-mode tunneling calculation, superconductivity and adiabaticity of the
phase cycle, the phase-cycle calculation, Majorana-wire junction use,
localization of the transported quasiparticle, the Josephson response
calculation, and both open-scope negations. The checked theorems
`kitaev_source_derivation_establishes_phase_cycle_result` and
`kitaev_source_derivation_exposes_phase_transfer_and_two_valued_energy`
derive the author-TeX lines 403-442 phase cycle and expose its electron
transfer together with the lines 709-722 retained junction localization,
two-valued energy, and avoided crossing. Author-TeX lines 69-73 and 793-794
support the separately retained open implementation and gate status. The
theorem
`kitaev_source_derivation_makes_shared_fractional_josephson_route_applicable`
derives the finite-size and phase-cycle results from those raw inputs before
constructing the shared route. The final source-sensitive explanation retains
the typed token
`finiteMajoranaWireParityCycleAndLocalizedJosephsonBranch`; it consumes no
paper-local or shared established response and no ordinary explanation.

The paper's `2pi` cycle is still not identified with the scalar
adiabatic-cycle-phase interface. Majorana number, bulk-boundary diagnosis,
Pfaffian endpoint reduction, finite-size avoided crossing, the two-valued
energy, and realization proposals remain local. Neither shared component
identifies Kitaev's Majorana number with Oreg's gap criterion or Fu-Kane's
QSHI parity anomaly.

## Value-Level Scalar Formula Boundary

The boundary, finite-size, phase-cycle, loop, Pfaffian, and weak-pairing
routes now retain a selected
`MajoranaWireScalarFormulaReadout` rather than stopping at names such
as "boundary-root calculation" or "endpoint-Pfaffian formula."
`ScalarFormulaReadoutRepresentsSelectedPhysicsAt` ties the readout
to the exact trivial, Majorana, normal, and weakly paired Hamiltonians,
quadratic matrix, and `q = 0, pi` endpoint momenta selected by the
paper-local framework.

The boundary package retains the author-TeX scalar spine

```text
epsilon_±(q) =
  ±sqrt((2 w cos q + mu)^2 + 4 |Delta|^2 sin^2 q)

x_± =
  (-mu ± sqrt(mu^2 - 4 w^2 + 4 |Delta|^2))
  / (2 (w + |Delta|)).
```

It separately keeps the trivial-domain one-inside/one-outside root pattern
for `2 |w| < |mu|` and the selected positive-`w` Majorana-domain
conditions `2 w > |mu|`, `|Delta| != 0`, and both roots inside
the unit disk. Squared complex norms encode the source's `|x_±|`
inequalities without choosing an extra modulus square-root branch.

The later packages retain

```text
t = C exp(-L/l0),   Delta E = t
V|psi_0> = +|psi_0>,   V|psi_1> = -|psi_1>
P(H(L1+L2)) = M(H) P(H(L1)) P(H(L2))
M(H) = sgn Pf B(0) sgn Pf B(pi)
M(H0) = (-1)^(nu(pi)-nu(0)).
```

The proportionality constant `C` is existential and nonzero, matching
the source's `t proportional to exp(-L/l0)` rather than inventing a
normalization. The weak-pairing sign is represented by the parity of the
integer endpoint-count difference instead of forcing Lean to interpret an
integer exponent syntactically. Checked consequences verify that both
Majorana-domain roots are inside the unit disk, opposite endpoint Pfaffian
signs force negative Majorana sign, and an odd endpoint-count difference
forces the weak-pairing sign negative.

General quadratic diagonalization, boundary-mode construction,
Fourier/Pfaffian factorization, and Josephson response remain explicit
imported physics and mathematics. The finite operator refinement below
separately derives the canonical pair and effective two-mode Hamiltonian
identities without replacing operators by commuting complex numbers. Six source-map
formula atoms are recovered from the exact setup/calculation pairs before the
corresponding result steps consume them, and a finite countermodel shows that
a merely named Majorana-wire output does not supply the printed scalar
formulas.

## Logical Cautions

- Exact degeneracy at the solvable special point does not imply exact
  degeneracy for a finite generic chain.
- A bulk gap alone does not calculate endpoint modes.
- An algebra automorphism does not by itself preserve the physical boundary
  interpretation of sites and perturbations.
- Odd normal-state Fermi-point parity is gapless and does not establish a
  Majorana wire without superconducting gap opening.
- A `4pi` current is conditional on following a localized parity branch; the
  energy itself is described as `2pi` periodic and two-valued.
- A proposed signature does not establish that a material realization or a
  fault-tolerant gate has been built.

## Acceptance Criteria

- Every route terminates in a substantive Lean theorem.
- Every source-map atom has a proposition-valued interpretation.
- Every route has an exhaustive semantic realization theorem.
- Spectral, root, tunneling, Pfaffian, weak-pairing, and response calculations
  are independent explicit theorem hypotheses used only at the result steps
  whose paper-local theorems apply them.
- Boundary, finite-size, phase-cycle, loop, Pfaffian, and weak-pairing
  calculations each retain a selected scalar formula package tied to the
  exact paper-local Hamiltonians, matrix, and endpoint momenta.
- The retained formulas include the bulk-spectrum branches, boundary roots
  and phase inequalities, exponential tunneling relation, parity-cycle
  eigenvalues, loop-parity law, endpoint-Pfaffian sign product, and weak
  endpoint-count parity.
- A name-only countermodel prevents a named Majorana output from replacing
  those printed scalar formulas.
- The reduced countermodels retain positive chain/localization scales and
  pairing for the named scalar output, a positive bulk gap with nonzero
  tunneling and finite splitting, unequal on-site and shifted boundary-mode
  counts, odd endpoint-count parity with zero pairing/gap opening, and two
  parity branches with `2pi` local energy, `4pi` branch current, and no
  validated material. No constant proposition substitutes for these
  distinctions.
- Finite-chain, phase-cycle, Pfaffian, weak-pairing, and Josephson setup
  packages are rebuilt from local hypotheses plus exact checked `ClaimsHold`
  predecessor maps; Coverage never accepts a fresh copy of an inherited
  result inside a complete downstream setup.
- `all_routes_are_semantically_realizable` constructs all nine routes from
  eighteen raw paper-local setup, calculation, and open-scope inputs; the
  exhaustive theorem is a direct alias rather than a certificate wrapper.
- Infinite-chain, finite-chain, quadratic, weak-pairing, and speculative
  realization scopes remain distinct.
- The unestablished material-realization and fault-tolerance statements are
  independent source-map claims consumed by the qualified Josephson result,
  not hidden theorem parameters.
- A named grounded certificate transfers every retained shared interface,
  bulk-phase, and boundary-mode claim to the selected chain theory and world.
- The shared boundary-mode route consumes an exact named model retaining all
  nine selected objects and all twelve relation families; theory/world
  grounding of that model is independent of the boundary-root calculation.
- The established boundary-mode route projects to the direct nonvacuous
  proposition, and the generic finite witness loses that proposition under
  every one of nine selected-index mutations and twelve relation-family
  mutations.
- A second grounded certificate transfers every retained parity-resolved
  fractional-Josephson claim to the selected wire theory and junction.
- A typed source relation reconstructs the common fractional-Josephson route
  from the finite-chain, phase-cycle, localization, and response calculations
  while preserving the manuscript's unestablished-realization and
  fault-tolerance caveats; ordinary `4pi` output cannot recover this relation.
- The established fractional-Josephson route projects to the direct
  nonvacuous response, and the route-shaped finite witness loses that
  proposition under every one of six selected-index mutations and eleven
  relation-family mutations.
- `kitaev_fractional_josephson_model_inputs_establish_grounding` delegates to
  the route-independent shared constructor and consumes the named exact
  inhabited setup plus explicit world representation, but no response output.
- The shared context owns all six selected indices, and direct mutation of
  any index or relation family fails both exact selected semantics and the
  direct nonvacuous response witness.
- Source, policy, build, formal-logic, and axiom audits pass.

## Actual Operator Refinement

The shared finite CAR representation derives the normalized, self-adjoint
Majorana pair from a canonical electron operator and reconstructs the same
complex fermion. It computes `P = 1 - 2 a_dag a` and
`H_t = t (a_dag a - 1/2)`, two actual nonzero parity projectors, and their
energy blocks. A signed nonzero `t` preserves parity but gives nonzero
end-operator commutators, so exact zero modes do not follow.

`FiniteEndPairRepresentationAt` binds the selected end modes, coupling
readout, and zero-energy predicates to the actual matrices. It explicitly
uses `finiteToyChain`, not the infinite/general-open-chain description.
The exponential length dependence, effective-sector validity, spatial
localization, and full-wire bulk parity factor remain separate source
inputs. The independent two-site consumer is a finite algebraic realization,
not a thermodynamic phase classification.

The thirteen fidelity boundaries now include actual canonical operators
with nonzero coupling: self-conjugacy does not imply zero energy, and
parity-preserving coupling does not imply exact end zero modes.

## Non-Goals

- proving canonical diagonalization or Pfaffian identities in Lean;
- proving the spectral gap or localization estimates from analysis;
- replacing the paper's criterion by a later topological classification;
- asserting an experimental material realization;
- asserting fault-tolerant quantum computation from the proposed couplings.
