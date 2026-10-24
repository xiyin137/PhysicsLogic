# Oreg-Refael-von Oppen Majorana-Wire Target

## Primary Source

Yuval Oreg, Gil Refael, and Felix von Oppen, *Helical Liquids and Majorana
Bound States in Quantum Wires*, arXiv:1003.1145v1 (March 5, 2010).

The original PDF, author-source archive, extracted TeX, bibliography, and
figures are in:

- `references/paradigm/condensed-matter/oreg-refael-von-oppen-2010/`

## Formal Scope

`PhysicsLogic/Papers/OregRefaelVonOppen2010.lean` must capture:

1. the paper's four-term Bogoliubov-de Gennes Hamiltonian, including the
   perpendicular propagation, spin-orbit, and Zeeman axes, and its
   homogeneous-spectrum route;
2. the central-gap formula, finite-momentum gap, transition criterion, and
   distinction between spin-gap and superconducting-gap phases;
3. the qualified helical-liquid regime, including the clean conductance
   plateaus `4e^2/h` and `2e^2/h`, and weak smooth backscattering without a
   false claim that local backscattering is strictly forbidden;
4. the spatially varying Zeeman interface's `ub sigma_y tau_z` gradient
   term, oscillator branches, Gaussian localization, and explicit
   self-adjoint zero-mode coefficients;
5. the pairing interface's distinct `ud sigma_z tau_y` gradient term and
   symmetry-related oscillator calculation;
6. the chemical interface's strict phase inequalities, signed decay rates,
   phase components, and printed piecewise wavefunction matching;
7. localization, zero energy, self-conjugacy, and excitation-gap separation
   for each claimed single Majorana mode;
8. the pairing-sign interface with exactly two Majorana modes, squared
   excitation gap `2u_tilde d`, and weak-coupling splitting to `+/-epsilon`;
9. the proposed material, tunneling, fractional-Josephson, shot-noise, and
   network signatures, with `h/e` explicitly distinguished from `h/(2e)`;
10. the author's expectation about vortex action, distinct from the deferred
    detailed braiding analysis;
11. the open status of material realization and fault-tolerant processing.

`SourceMap.lean` now records eight routes, thirty claims, and thirty sourced
steps. Sixteen setup, local-data, calculation, expectation, and open-scope
contracts are premise-free source hypotheses. Fourteen dependent setup,
result, and synthesis steps reopen their exact `ClaimsHold` maps before
applying paper-local theorems; route certificates establish availability but
are not used to extract physical witnesses.

## Shared Framework Boundary

The paper is an independent client, alongside Kitaev 2001 and Fu-Kane 2009,
of a narrow shared boundary-Majorana inference:

- two physically distinct, bulk-gapped superconducting phases;
- an interface separating those phases;
- an explicit boundary calculation producing an equation-solving,
  localized, zero-energy, self-conjugate mode;
- a checked conclusion that the interface supports an established Majorana
  boundary mode.

The source-anchored adapter from author TeX lines 82-121 further projects the
established route to a direct
`NonvacuousBoundaryMajoranaModeAt` proposition. This keeps one selected wire
description, two unequal phase roles, one chemical interface, and one
localized zero-energy self-adjoint mode together without treating
implication-valued bulk or boundary calculations as an inhabited example.

The paper adapter also exposes the exact selected shared setup from the
description-validity, Hamiltonian-governance, proximity, phase-distinction,
and interface assumptions. Theory/model/world grounding consumes that setup,
not merely the identity of the selected record. The established result then
retains the setup and direct outputs while named theorems reconstruct the
bulk and boundary calculations. The setup-only grounding path is
`ChemicalInterfaceGroundingSetup` followed by
`chemical_interface_grounding_setup_realizes_shared_selected_setup`; the
completed chemical-interface mode result is not a grounding premise.

The shared framework does not contain semiconductor, spin-orbit, Zeeman,
Pfaffian, Majorana-number, Josephson, braiding, material, or qubit semantics.
Those remain paper-local.

The source-sensitive adapter uses the typed token
`bdgPhaseBoundaryChemicalProfileAndMatchedDecayingZeroMode`. Its realization
relation retains the homogeneous BdG setup and spectrum calculation, the
chemical-potential profile crossing, the matched decaying boundary solution,
and the exact description and Hamiltonian governance used by the selected
wire model. The theorem
`chemical_potential_matching_inputs_realize_source_structural_boundary_majorana_explanation`
builds the common route from those raw contracts without consuming a terminal
chemical-interface result or ordinary explanation.

## Logical Cautions

- A bulk gap does not solve an interface equation.
- A zero-energy localized state is not a Majorana mode without
  self-conjugacy.
- The helical-liquid conclusion does not strictly prohibit local
  backscattering because the Zeeman field breaks time reversal.
- A linear gap crossing does not determine its squared-Hamiltonian gradient
  term, and a zero oscillator branch does not imply a gapped second branch.
- Opposite bulk phases do not determine decay rates; decay rates do not
  determine the paper's phase-sensitive matching coefficients.
- A persistent central gap does not imply a pairing-sign doublet, and weak
  coupling removes exact degeneracy.
- Fractional and conventional Josephson flux periods are distinct, as are
  the clean conductance plateaus inside and outside the Zeeman gap.
- The three interface constructions are distinct calculations, not aliases
  for one source claim.
- Helical, Zeeman, pairing, chemical, pairing-sign, and experimental local
  data are distinct from the completed setups that combine them with checked
  predecessor outputs.
- Spectrum, interface, matching, pairing-sign, and response calculations are
  implication-valued source contracts; they are not consequences of the
  setup atoms to which they are later applied.
- A calculated Majorana mode does not complete a braiding protocol.
- A proposed response signature does not establish a material realization.

## Acceptance Criteria

- Every route terminates in a substantive Lean theorem.
- Every source-map atom has proposition-valued paper-local semantics.
- Every route has an exhaustive semantic realization theorem.
- Spectrum, interface, matching, response, and mode-splitting calculations
  remain explicit hypotheses used by checked deductions.
- Every dependent route step consumes exactly the source-map premises it
  declares, and the complete result is rebuilt from seven checked outputs
  rather than extracted from route certificates.
- Expected, deferred, and open experimental claims remain logically distinct.
- All seventeen paper-specific fidelity boundaries have independently
  inhabited physical countermodels.
- The reduced countermodels retain the printed central gap
  `|B - sqrt(Delta^2 + mu^2)|`, a positive finite-momentum gap, an explicit
  boundary-equation residual, localization, zero energy, and a distinct
  self-conjugacy mismatch. A completed Majorana calculation can still have
  zero braiding calculations, and a positive proposed signal can still have
  zero validated materials. No constant proposition substitutes for these
  distinctions.
- The shared framework is realized independently by Kitaev 2001, this paper,
  and Fu-Kane 2009.
- A named grounded certificate transfers every retained shared interface,
  bulk-phase, and boundary-mode claim to the helical-wire theory and
  represented quantum wire.
- The shared route consumes an exact named model retaining all nine selected
  objects and all twelve relation families; theory/world grounding requires
  the exact selected physical setup but remains independent of the later bulk
  and boundary outputs.
- The established shared route proves the direct nonvacuous proposition, and
  the generic finite witness loses it under every one of nine selected-index
  mutations and twelve retained-relation mutations.
- Source, policy, build, formal-logic, and axiom audits pass.

## Actual Operator Refinement

The eight real coefficient readouts of equation (6) now determine actual
complex annihilation/creation coefficients. Their conjugate relation derives
literal operator self-conjugacy. On a nonempty canonical finite wavepacket
representation, the selected mode is nonzero and has square `I/2`.
This does not identify an unsmeared continuum field with a unit-normalized
orbital or establish normalization of the spatial envelope.

`ExactInterfaceDynamicsCalculation` retains the differential-equation,
localization, zero-energy, and oscillator-gap inputs but no self-conjugacy
output. The selected readout's operator representation supplies that
property by the shared adjoint theorem and reconstructs the existing exact
interface calculation. This is an optional finite representation of the
operator step, not an extra assumption imposed on every continuum route.

The archived v1 TeX and PDF page 3 print
`-i (eta1 + eta2)/sqrt(2)` for the second crossing. Literal substitution
of the same eta definitions gives `L = -i Q_plus`, where
`Q_plus = (a_up + i a_down - i a_down_dag + a_up_dag)/2`.
The actual nonzero operator obeys `L_dag = -L`, not `L_dag = L`;
`i L = Q_plus` is the explicit self-adjoint representative.
The formalization preserves the printed phase and records the discrepancy.
It neither silently edits the original nor rejects the physical zero sector.
Two new fidelity boundaries guard normalization and literal phase separately.

## Non-Goals

- proving the spectral diagonalization or differential equations in Lean;
- replacing the paper's phase language by a later classification;
- proving that a proposed candidate material realizes the model;
- completing a braiding protocol or fault-tolerant quantum computer;
- generalizing paper-local semiconductor and response vocabularies.
