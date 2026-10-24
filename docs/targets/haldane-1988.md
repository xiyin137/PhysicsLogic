# Haldane 1988 Formalization Target

## Primary Source

F. D. M. Haldane,
*Model for a Quantum Hall Effect without Landau Levels:
Condensed-Matter Realization of the "Parity Anomaly"*,
Physical Review Letters **61** (1988), 2015-2018.

The archived original APS Letter and metadata are:

- `references/paradigm/condensed-matter/haldane-1988/haldane-1988-original.pdf`;
- `references/paradigm/condensed-matter/haldane-1988/openalex-metadata.json`;
- `references/paradigm/condensed-matter/haldane-1988/crossref-metadata.json`.

No author TeX is available for this 1988 paper. The publisher PDF is used
for semantic parsing and stable pagination.

## Required Formal Content

The paper-local Lean semantics must distinguish:

1. the spinless two-sublattice honeycomb tight-binding model;
2. nearest-neighbor hopping, second-neighbor hopping, and staggered
   sublattice potential;
3. periodic local magnetic flux with zero net flux per unit cell;
4. periodic vector potential and phased second-neighbor hopping;
5. the complete equation-(1) two-band Bloch Hamiltonian: cyclic
   `b1 = a2-a3` neighbor geometry, the scalar
   `2*t2*cos(phi)*sum_i cos(k.b_i)` term, both nearest-neighbor Pauli
   coefficients, the odd `M-2*t2*sin(phi)*sum_i sin(k.b_i)` mass term,
   `|t2/t1| < 1/3`, and the band gap;
6. the two corner Dirac masses and their gap-closing lines;
7. same-sign masses and a selected continuous deformation path to a
   time-reversal-symmetric zero-Hall reference, with gap preservation stated
   separately along that same path;
8. opposite-sign masses and introduction of a weak uniform probe field;
9. the two effective Dirac Hamiltonians, opposite valley momentum
   commutators, and the literally printed relativistic Landau-level ladder
   `epsilon_(alpha,n,+/-) = +/- sqrt((m_alpha*c^2)^2 +
   n*hbar*abs(e*B0)*c^2)` for `n >= 1`;
10. paired nonzero levels and mass-dependent zero-mode spectral flow;
11. the one-filled-level occupation, particle-number density difference, and
    distinct electric charge-density difference;
12. the Streda thermodynamic derivative of electric charge density and the
    unit-magnitude integer Hall index;
13. the normal/anomalous phase diagram;
14. the critical undoubled massless low-energy fermion;
15. the continuum half-integer ambiguity and high-energy lattice restoration
    of integral response;
16. spin doubling, Zeeman gap closure, microscopic realizability, and the
    time-reversal objection to the proposed domain-wall realization.
17. the literal pp. 2016-2017 mass-sign and Streda chain
    `m+ = M - 3 sqrt(3) t2 sin(phi)`,
    `m- = M + 3 sqrt(3) t2 sin(phi)`,
    `Delta n = nu e B0 / h`,
    `Delta rho_charge = nu e^2 B0 / h` to leading weak-field order,
    `sigma_xy = d rho_charge / d B0`,
    `2 nu = sgn(m-) - sgn(m+)`, and
    `sigma_xy = nu e^2 / h`.

## Shared-Layer Decision

Comparison with TKNN 1982 earns only the selected gapped-band setup,
paper-local integer Hall invariant, transport normalization, and
theory/model/world grounding. The shared layer keeps index and transport as
sibling outputs because Haldane's Streda calculation supplies them together;
it does not rewrite Haldane into TKNN's integrality-before-normalization
order. Deformation arguments remain paper-local
because the papers deform different kinds of physical data.

The honeycomb model, mass-sign criterion, weak-field spectral flow, Streda
calculation, and parity-anomaly interpretation remain paper-local. The paper
is not rewritten as a Berry-curvature or Chern-number derivation and does not
realize the curvature-specific `TopologicalTransverseResponse` framework.

The source ledger distinguishes source-supplied contracts from the outputs
obtained by applying them. Bloch and mass calculations do not become true
because their antecedent setups are available; the same-sign and
opposite-sign parameter selections are explicit hypotheses rather than
consequences of the calculated masses; and the Streda, critical-mode,
continuum-ambiguity, and lattice-restoration bridges remain first-class
paper-local inputs. The coverage layer recovers every declared premise from
`ClaimsHold` before producing a route output. A route certificate is used only
to certify predecessor availability, never as a shortcut to a physical atom.

The Haldane adapter constructs one exact shared model retaining seven selected
indices and all ten route-used relation families. It proves that the
established anomalous phase realizes all nine retained claims and projects to
the direct `NonvacuousGappedBandHallQuantizationAt` proposition, which now
defines the output-led established result. A separate grounding theorem uses
the anomalous pre-output gapped-band setup, paper-local theory use, world
representation, and conditional claim transfer, but no spectral-flow, Streda,
integer-index, or Hall-response output, before those claims can reach the
selected honeycomb-band theory and zero-field Hall material.

The framework additionally carries an inhabited source-specific
`PhysicalSourceGappedHallReadout`, rather than retaining Haldane only as a
typed derivation label. It requires zero uniform background field, canceling
local flux with complex second-neighbor hopping, the original
`|t2/t1| < 1/3` condition, and the exact masses
`M - 3*sqrt(3)*t2*sin(phi)` and `M + 3*sqrt(3)*t2*sin(phi)`. Independent
predicates retain the weak auxiliary uniform probe, separately normalized
number and electric charge densities, direct charge-density Streda response,
ambiguous continuum half, restoring lattice half, same-sign trivial insulator,
opposite-sign anomalous insulator, gapless undoubled critical cone,
gap-protected spin doubling, and Zeeman-overlap metal. Countermodels reject a
nonzero background field, time-reversal-invariant hopping, an incorrect mass
coefficient, a missing probe, a wrong density shift, treating number density
as charge density, inserting an extra charge into the original Streda
relation, unnormalized continuum/lattice half-contributions, a substituted
Berry calculation, a missing lattice half, and unsupported microscopic
realizability. The shared witness uses `e = 2`, so these distinctions cannot
collapse accidentally in unit-charge conventions.

The adapter also realizes
`RouteStructuralGappedBandHallQuantizationExplanationAt` directly from the
paper-local `OppositeMassWeakFieldSetup`, `DiracLandauLevelCalculation`,
`SpectralFlowCountingCalculation`, the actual Streda density-conductance
relation, and `StredaHallCalculation`. The weak uniform field remains a probe
used in Haldane's calculation; the explained response is attached to the
selected zero-net-flux gapped-band model in the band regime. This theorem
does not consume `EstablishedAnomalousHallPhase` or either shared terminal
wrapper.

## Logical Cautions

- Zero net magnetic flux does not imply time-reversal invariance.
- A band gap alone does not distinguish the trivial and anomalous phases.
- Continuity of a selected deformation does not imply that its gap stays open,
  and gap preservation alone does not supply a continuous path.
- Opposite mass signs do not by themselves supply Hall conductance; the
  weak-field counting and Streda bridge remain explicit.
- A single continuum Dirac cone does not fix absolute Hall response.
- The full lattice high-energy completion is required for integrality.
- Including spin can close the insulating gap through Zeeman overlap.

## Acceptance Criteria

- Every declared route ends in a substantive Lean theorem.
- Every source-map atom has a paper-local proposition-valued interpretation.
- Every route has an exhaustive semantic realization theorem.
- The all-routes theorem reconstructs all five route certificates in source
  order from twenty raw model, deformation, weak-field, transport,
  parity-interpretation, and scope inputs. Its exhaustive corollary accepts no
  completed route certificate.
- Bloch, band/mass, deformation, reference-index, transport, Landau-level,
  spectral-flow counting, Streda, phase-diagram, and parity-interpretation
  contracts are declared independently from their outputs.
- Same-sign and opposite-sign mass regions are explicit selected hypotheses;
  neither is silently inferred from the mass calculation.
- Every dependent result step recovers its exact declared `ClaimsHold`
  premises; route certificates provide predecessor availability only.
- The same-sign route selects one deformation object and separately retains
  continuity, gap preservation, and Hall-index transport along that object.
- Band, mass, Landau-level, spectral-flow, density, and Streda calculations
  remain explicit theorem hypotheses.
- The source Bloch atom itself entails the exact scalar and three Pauli
  coefficients; independent controls reject an incorrect scalar term,
  nearest-neighbor coefficient, chiral mass term, and neighbor geometry.
- The source Landau atom itself entails opposite valley commutators, both
  Dirac Hamiltonians, the printed `n >= 1` ladder, paired upper/lower levels,
  and the valley-signed field-odd unpaired zero mode.
- The low-energy parity-anomaly interpretation remains separate from the
  lattice transport derivation.
- The shared adapter exhaustively realizes every retained claim, preserves the
  full technical route, and transfers claims to theory and world only through
  explicit grounding.
- Exact semantics is required by route applicability, and the shared mutation
  audit detects changes to every selected index and relation family.
- The established anomalous route projects to a direct nonvacuous proposition;
  a finite witness realizes that proposition and a vacuity countermodel blocks
  implication-valued calculations without a selected gapped setup.
- `shared_gapped_band_hall_model_retains_all_physical_indices` directly
  exposes all seven selected indices. The lifted occupied-band relation must
  reject a foreign description, and the lifted Fermi-gap relation must reject
  a foreign description or physical system.
- Opposite-mass spectral flow, filled-level counting, and Streda inputs
  directly realize the route-bounded structural explanation without a
  bundled anomalous-phase or shared established-result shortcut.
- Source, policy, build, formal-logic, and axiom audits pass.

- `PrintedOppositeMassStredaFormulaAt` retains real-valued staggered
  potential, chiral hopping shift, both corner masses and signs, probe field,
  one-level particle-number density, electric charge density, both density
  derivatives, direct charge-density Streda response, Hall index,
  conductance, and conductance quantum rather than relabeling them as a
  calculation.
- `SignedSpectralFlowFormulaAt` supplies actual mass signs and the signed
  density slope. `opposite_mass_signs_force_a_signed_unit_index` derives
  `nu = 1` or `nu = -1`. `StredaHallCalculation` supplies the density input
  and formula-to-predicate bridge, not the normalized conductance itself.
  The separate Streda principle constrains the actual charge-density
  derivative at fixed chemical potential and zero temperature. Derivative
  uniqueness then derives the conductance in
  `streda_hall_calculation_retains_printed_mass_and_response_formula`.
- `HaldaneSignedDensityReadout` keeps leading weak-field values separate
  from actual density curves. Inhabited controls retain negative chirality,
  reject scalar finite-field values as evidence for a derivative, and
  distinguish a first-order density law from an exact finite-field law.
- The anomalous source route exports the formula claim alongside its
  predicate-valued Hall output, and coverage reconstructs that claim from the
  exact checked density, relation, and calculation premises.
- `named_streda_calculation_does_not_supply_printed_mass_and_response_formula`
  blocks the shortcut from a Streda-calculation label to Haldane's displayed
  mass, density, index, and conductance equations.
- The directional paper-local countermodels retain the original-PRL
  values and distinctions: canceling local fluxes `(1,-1)` with nonzero
  chiral phase, equally gapped anomalous masses `(-1,1)`/index one and
  trivial masses `(2,2)`/index zero, a continuum contribution `1/2` without
  lattice completion, exact Bloch/Dirac/Landau terms, an explicit non-unit-
  charge separation of number and electric charge density, an opposite-mass
  Streda residual, continuous-gap-
  closing versus gapped-discontinuous paths, and spin multiplicity two with
  Zeeman shift two against gap one. The named Streda setup requires opposite
  masses and positive probe/Planck values. No proposition-pair or status-enum
  truth table replaces these Haldane distinctions.

## Non-Goals

- proving the tight-binding spectrum or Landau-level formulas;
- proving the Streda relation;
- importing a later Chern-insulator classification into the 1988 argument;
- proving microscopic realizability of the proposed magnetic texture;
- extending the result to interacting or disordered Hall plateaus.
