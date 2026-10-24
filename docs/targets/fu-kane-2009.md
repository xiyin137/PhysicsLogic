# Fu-Kane Fractional Josephson Target

## Primary Source

Liang Fu and C. L. Kane, *Josephson Current and Noise at a
Superconductor-Quantum Spin Hall Insulator-Superconductor Junction*,
arXiv:0804.4469v1 (April 29, 2008), published in Physical Review B 79,
161408(R) (2009).

The original v1 PDF, author-source archive, extracted TeX, and figures are
stored locally in:

- `references/paradigm/condensed-matter/fu-kane-2009/`

## Formal Scope

`PhysicsLogic/Papers/FuKane2009.lean` must capture:

1. the helical quantum-spin-Hall edge, its Bogoliubov-de Gennes description,
   and superconducting-gap- and magnetic-gap-dominated regions;
2. a selected scalar readout for the `M > mu` magnetic-gap condition
   and the smaller-of-`|Delta_0 +/- M|` combined gap, with a checked
   consequence that `Delta_0 = |M|` forces zero selected gap; the
   paper's stronger single-band interpretation, near-transition SSH reduction,
   and sign change of `Delta_0 - |M|` across the physical interface
   remain explicit physical outputs;
3. the explicitly imported known SSH bound-state result and the resulting
   localized zero-energy mode, followed separately by the BdG
   `Gamma_{-E} = Gamma_E^dagger` relation and an explicit self-conjugate
   representative of the zero sector;
4. the proximity-coupled Josephson junction;
5. the short-junction magnetic-barrier decay `kappa^2 = M_0^2 - mu^2`,
   `D = 1 / [1 + (M_0 sinh(kappa L) / kappa)^2]`, the separately controlled
   transparent `M_0 = 0, D = 1` limit, and
   `epsilon_0(phi) = sqrt(D) Delta_0 cos(phi/2)`;
6. the exact occupation Hamiltonian
   `H = epsilon_0(phi) (N_0 - 1/2)` for the empty and occupied Andreev states
   `N_0 = 0,1`, together with their opposite fermion-parity sectors;
7. local parity protection of the zero-energy crossing;
8. `2pi` sector exchange, `4pi` sector return, and the bulk parity-transfer
   resolution of the local parity anomaly;
9. the printed current normalization
   `I_0(phi) = (1/2) sqrt(D) e Delta_0 sin(phi/2)` and the fixed-parity branch
   that is `4pi` rather than `2pi` periodic;
10. positive-temperature parity-changing transitions, their separately
   calculated upward and downward rates, detailed balance, conditional
   symmetric-bath assumption, and the distinct activation mechanisms
   `exp(-Delta_0/T)` and `exp(-(T_0/T)^(1/3))`;
11. the `2pi`-periodic thermal equilibrium current
   `I_0(phi) tanh(epsilon_0(phi)/(2T))`,
   `tau^-1 = 4w cosh^2(epsilon_0/(2T))`, the full Lorentzian spectrum
   `S(omega) = 4 I_0^2 tau / [cosh^2(epsilon_0/(2T)) (1+omega^2 tau^2)]`,
   and the derived limit
   `S(0) = I_0^2 / [w cosh^4(epsilon_0/(2T))]`;
12. the distinction between the paper's proposed HgCdTe probe and an
   established observation.

## Shared Framework Boundaries

Kitaev 2001 and Oreg-Refael-von Oppen 2010 already independently earned
`Framework/BoundaryMajoranaMode.lean`. Fu-Kane supplies a third realization:

- the superconducting-gap- and magnetic-gap-dominated regions are the two
  selected gapped bulk phases;
- their physical interface is retained explicitly;
- comparison of `Delta_0` and `|M|` supplies the paper-local bulk
  classification;
- the selected `mu`, `Delta_0`, `M`, and combined-gap
  values are tied to the framework's exact selected energy scales before the
  paper-local readout may retain `M > mu` and
  `min(|Delta_0 + M|, |Delta_0 - M|)`;
- the scalar minimum formula checks the zero-gap equality consequence, while
  the single-band interpretation and near-critical regime remain explicit
  paper-local calculation outputs;
- the SSH reduction and known sign-changing-mass zero-mode result supply the
  separate boundary calculation;
- localization and zero energy are retained from that imported result, while
  self-conjugacy is obtained by a distinct particle-hole relation bridge.

The source-anchored adapter from author TeX lines 92-142 projects the
established route to a direct
`NonvacuousBoundaryMajoranaModeAt` proposition. The direct statement keeps
the selected QSHI/BdG description, unequal superconducting and magnetic phase
roles, interface, localized zero-energy mode, and self-conjugacy together
without allowing the implication-shaped calculations to become vacuous.

The adapter separately exposes the exact selected QSHI/BdG interface setup
for theory/model/world grounding. Thus a selected record is not grounded
unless its valid description, governed Hamiltonians, proximity pairing,
unequal phase roles, and physical interface hold. The established endpoint
stores this setup and the direct mode outputs; named shared theorems recover
the paper-local calculation route.
`fu_kane_interface_setup_realizes_shared_selected_majorana_setup` performs
the setup-only projection; it does not consume
`EstablishedMajoranaInterface`.

The adapter does not identify Fu-Kane's gap-dominance criterion with Kitaev's
Majorana number or Oreg's homogeneous gap-closing criterion. The QSHI edge,
superconducting and magnetic masses, and SSH reduction remain paper-local.
The known SSH zero-mode result is not silently proved by the shared framework:
it is an explicit theorem hypothesis and is marked as an imported result in
the source map.

The source-sensitive adapter uses the typed token
`superconductingMagneticMassInterfaceSSHZeroModeAndBdGSelfConjugacy`. Its
realization relation retains `MajoranaInterfaceSetup`, the bulk mass and gap
calculation, the selected scalar source formula,
`ImportedSSHZeroModeCalculation`, and the separate
`BdGZeroModeSelfConjugacyIdentification`. The theorem
`mass_interface_inputs_realize_source_structural_boundary_majorana_explanation`
recovers the formula from checked setup-plus-bulk premises and constructs the
common route without consuming an established shared endpoint or ordinary
explanation.

Kitaev 2001 supplies the independent second use needed to extract
`Framework/ParityResolvedFractionalJosephsonResponse.lean`. The Fu-Kane
adapter maps only:

- two physically distinct opposite-parity sectors;
- local parity conservation as the branch-retention condition;
- local `2pi` return with sector exchange;
- sector return after `4pi`;
- the fixed-parity current calculation;
- the fractional-Josephson interpretation.

The shared context owns the selected S-QSHI-S junction, even and odd sectors,
`2pi` and `4pi` advances, and short low-temperature regime. The adapter uses
that context's exact `selectedModel` with all eleven relation families.
`fu_kane_inputs_realize_selected_fractional_josephson_setup` combines the
paper-local `FractionalResponseSetup` with the explicit absence of parity-
violating transitions needed to retain the selected branch. Its grounding
theorem uses that exact inhabited setup, explicit theory use and world
representation, and conditional claim transfers. It does not accept local
return, sector evolution, current periodicity, the fractional-effect output,
either calculation, the route, or the established response.

The local fractional-response theorem also projects to
`NonvacuousParityResolvedFractionalJosephsonResponseAt`. This direct
statement keeps the selected superconducting junction, opposite-parity
sectors, local parity conservation, `2pi` return and exchange, both `4pi`
returns, non-`2pi`/`4pi` fixed-parity current facts, and fractional-response
interpretation together. The output-led established response stores those
direct outputs and reconstructs the implication-valued contracts. The shared
converse countermodel gives every response output to a model without the
junction setup and proves that it still cannot establish or ground the
response. The direct finite witness loses this endpoint under every one of
six selected-index mutations and eleven relation-family mutations.

The source-sensitive response relation begins with `JunctionSetup` and the
raw `AndreevSpectrumCalculation`, not an established spectrum. It then applies
the parity-anomaly calculation, retains the near-degenerate, subgap,
short-junction single-level regime, executes the Josephson current
calculation, and preserves the paper's open experimental status. The checked
theorems `fu_kane_source_derivation_establishes_parity_anomaly` and
`fu_kane_source_derivation_exposes_crossing_transfer_and_branch_currents`
expose the protected crossing, bulk parity transfer, conserved total parity,
physically distinct flux-inserted global Hamiltonian, and opposite branch
currents from author-TeX lines 196-335. The theorem
`fu_kane_source_derivation_makes_shared_fractional_josephson_route_applicable`
derives the spectrum and parity anomaly before constructing the shared route.
`fu_kane_source_derivation_realizes_source_structural_fractional_josephson_explanation`
retains the typed token
`andreevCrossingParityAnomalyAndFixedParityCurrent`. Neither theorem consumes
`EstablishedFractionalJosephsonResponse`, a shared established endpoint, or
the ordinary structural explanation.

The separately retained open experimental status is anchored in the proposed
measurements of author-TeX lines 441-461, not inferred from the calculation.

The QSHI edge, Andreev spectrum, exact protected crossing, bulk parity
transfer, anomaly interpretation, finite-temperature switching, noise,
material proposal, and experimental status remain paper-local.

## Acceptance Criteria

- Every source-map atom has a proposition-valued interpretation.
- Every named route has a checked semantic realization theorem.
- The interface-Majorana route remains independent of the later Josephson
  spectrum, parity, current, switching, and noise routes.
- The SSH zero-mode calculation is an explicit imported-result hypothesis
  used by the checked interface theorem.
- The self-conjugacy step has paper-derivation status and cannot be inherited
  merely from the imported-result label.
- The selected scalar readout binds `mu`, `Delta_0`, `M`, and
  the combined gap to the framework's exact selected energy scales before it
  can enter the bulk route.
- The value-level minimum formula is checked to force zero selected gap at
  `Delta_0 = |M|`; a named combined-gap label alone cannot supply the
  source formula, as witnessed by a finite countermodel.
- The selected junction, spectrum, empty and occupied states, current
  branches, finite-temperature regime, switching rate, and telegraph-noise
  object are explicitly tied to the real values in the original source
  equations before their corresponding established conclusions can hold.
- A transparent junction realizes `D = 1`, `epsilon_0(0) = 2`,
  `epsilon_0(pi) = 0`, and `I_0(pi) = 1`; a nonzero magnetic barrier
  independently realizes `0 < D < 1` and the same protected crossing.
- Quasiparticle activation realizes `w = 1`, upward and downward rates `2`,
  relaxation time `1/4`, and `S(0) = 1`. Two-dimensional hopping independently
  realizes `w = 1/2`, rates `1`, relaxation time `1/2`, and `S(0) = 2`.
- The protected fixed-parity current changes sign after `2pi` and returns
  after `4pi`; the thermal equilibrium current is `2pi` periodic and
  vanishes at the same protected crossing where the fixed-parity current is
  nonzero.
- Equation (13) is derived from equation (12), the separate switching-rate
  identities, and kinetic relaxation; it is not assumed as an independent
  source premise.
- Twenty-one independently inhabited fidelity boundaries reject, among other
  failures, full-phase spectra, missing current normalization, unshifted
  occupations, avoided crossings, impossible barrier transparency,
  zero-temperature switching, asymmetric bath weights, mistaking a fixed
  branch for thermal equilibrium, flat noise, incorrect zero-frequency
  readouts, and unsuppressed thermal activation.
- The reduced countermodels retain the nonnegative pairing and combined-gap
  domain plus the magnetic criterion, two parity sectors and a nonzero
  parity-changing-transition count when crossing protection fails, a `2pi`
  local Hamiltonian with a `4pi` branch current, and a positive proposed
  noise signal with zero completed observations. No constant proposition
  substitutes for these distinctions.
- The source map retains the bulk formula as its own atom, reconstructs it
  from checked setup and bulk premises, and requires the Majorana result step
  to consume it.
- The eight implication-valued bulk, SSH, self-conjugacy, spectrum, parity,
  current, rate, and noise calculations are premise-free source contracts;
  only their result steps apply them to checked physical premises.
- Fractional-response and switching-noise setups reconstruct their inherited
  parity and fractional-response results through `ClaimsHold` rather than
  accepting certificate-extracted conclusions.
- Every nonempty result step reconstructs its exact semantic inputs through
  `ClaimsHold`; route certificates certify transitive availability only.
- Later routes recover inherited results from certified predecessor routes.
- Spectrum, parity, current, rate, and noise calculations remain explicit
  theorem hypotheses.
- Both shared adapters prove route applicability, the established result,
  theory/model/world grounding, and exhaustive claim transfer.
- The boundary-Majorana adapter also proves the direct nonvacuous shared
  result; the generic finite witness fails it under each of nine selected
  index mutations and twelve retained-relation mutations.
- The fractional-Josephson adapter also proves the direct nonvacuous shared
  response; the generic route-shaped witness fails it under each of six
  selected-index mutations and eleven retained-relation mutations.
- Its typed source relation reconstructs the shared response from the raw
  Andreev-spectrum, parity-anomaly, regime, and current calculations while
  retaining unobserved experimental status; the common endpoint cannot
  identify this route with Kitaev's finite-wire parity cycle.
- `fu_kane_fractional_josephson_model_inputs_establish_grounding` delegates to
  the route-independent shared constructor and has no established-result
  parameter.
- Direct mutation of any of the six context-selected indices or eleven
  retained relation families fails both exact selected semantics and the
  direct nonvacuous response witness.
- The original v1 PDF, author source, TeX, and figures are checksum-enforced.
- Source, policy, build, formal-logic, and axiom audits pass.

## Actual Operator Refinement

The canonical electron algebra now derives the source definitions
`gamma1 = (a + a_dag)/2`, `gamma2 = -i (a - a_dag)/2` and equation (5),
`H = 2 i epsilon gamma1 gamma2 = epsilon (a_dag a - 1/2)`.
These source operators square to `I/4`, not the `I` of Kitaev's
normalization. The same Andreev-energy readout supplies a signed coupling
whose computed nonzero parity blocks carry the source's empty and occupied
energies; no fixed ordering of the parity labels is inferred.

`SelectedZeroModeOperatorRepresentationAt` binds the selected mode to
an actual finite linear fermionic operator. Canonical anticommutation,
nonzero coefficients, and conjugate creation coefficients derive the
paper's `BdGZeroModeSelfConjugacyIdentification` bridge. The shared
adjoint-energy theorem does not claim that an arbitrary selected zero-energy
operator is self-adjoint: a Hermitian representative must be chosen.
Neither the imported SSH solution nor its localization is proved by
this finite representation.

The two new fidelity boundaries reject identifying zero energy with
literal selected-operator self-conjugacy and replacing the source's
half-sized Majoranas by unit-square operators. The independent consumer
also exhibits hopping that preserves total parity while changing a
subsystem's parity; the source's local branch-retention input is not
silently replaced by global conservation.

## Non-Goals

- proving the BdG spectrum or bath integrals in Lean;
- replacing the paper's parity anomaly by a broader anomaly framework;
- identifying Fu-Kane's exact crossing with Kitaev's finite-wire avoided
  crossing;
- identifying the SSH sign-change calculation with either Kitaev's boundary
  root calculation or Oreg's explicit chemical-interface matching;
- asserting an experimental observation or material realization.
