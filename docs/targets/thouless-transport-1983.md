# Thouless 1983

## Primary Source

- D. J. Thouless, *Quantization of Particle Transport*, Physical Review B 27
  (1983), 6083-6087.
- DOI: `10.1103/PhysRevB.27.6083`.
- `references/paradigm/condensed-matter/thouless-1983/` contains the complete
  APS copy of the original article, a layout-preserving text extraction,
  provenance, and checksums.

No author TeX is known. The formalization follows the original five-page
article rather than later reviews of topological pumping.

## Target

Parse the paper's complete logical structure:

1. retain a potential periodic in time and space, its slow cycle, the finite
   torus and infinite periodic regimes, and the selected particle sector;
2. expose the adiabatic eigenfunction expansion and current calculations in
   equations (2.3)-(2.7), retaining the printed filled-band current formula
   rather than only naming it;
3. retain the weak moving-potential example showing continuously variable,
   noninteger transfer on a finite torus;
4. separately retain the infinite periodic filled-band route from Bloch
   current to the displayed two-parameter integral and integer transported
   particles;
5. retain the first-Chern-class, singularity-sum, and node-flux readings as
   separate interpretations of that integer;
6. retain a nonempty phase family with the Fermi crossing strictly inside its
   gap at every phase, the phase-independent integer component index, a
   positive least common period `g = p_i g_i`, and the printed equation
   `sum_i p_i t_i = m`, separately distinguishing gap-closure phase
   dependence and the single-crossing half-integer result;
7. preserve the incommensurate extension as an expectation based on
   continuity rather than a completed derivation;
8. distinguish unconstrained type-A soliton charge from repeatable type-B
   charge; and
9. retain the periodic construction, two translation cycles, Prange
   relation, and the requirement of net chain charge for fractional type-B
   charge.

## Logical Cautions

- Slow periodic evolution on a finite torus does not generally quantize
  transport.
- Filled-band occupation and the infinite periodic limit are substantive
  premises of the integer route.
- The integer topological index requires a separate correspondence to the
  transported particle unit.
- The Section-IV transport integral is not an opaque label: equation (4.5)
  retains its occupied-band curvature integrand, `i/(2 pi)` prefactor,
  period, and Brillouin-zone upper bound.
- The Section-II filled-band current is also not an opaque label: equation
  (2.7) retains its `hbar^2/(2 pi m)` prefactor, occupation factor,
  band-energy denominator, and paired Bloch matrix elements.
- Gap closure invalidates the one-phase index used in the open-gap regime.
- A gap open at one phase does not imply a gap open at every other phase.
- Positive commensurate periods and integer component indices do not imply
  the printed weighted particle-count relation without its separate
  translation calculation.
- Alternating type-A solitons do not by themselves have quantized charge.

## Printed-Formula Domain Audit

The filled-band countermodels retain positive Planck/mass scales and positive
spatial and temporal periods while withholding the printed current and
curvature-integral formulas. No constant named-output predicate replaces
these distinctions.

The Section V competing-period route owns an actual phase type, represented
phase membership, phase-dependent lower and upper gap energies, and the
phase-dependent Fermi crossing. The quantified gap premise has a witnessed
phase and retains `E_lower(phase) < E_F(phase) < E_upper(phase)` at every
represented phase; the contour crossing is allowed to move with the phase,
as in the original paper. The selected component's integer transport index
is independently proved constant across that same phase family.

For a nonempty, duplicate-free finite family of components, each positive
component period `g_i` has a positive integer multiplicity `p_i` satisfying
`g = p_i g_i`; the selected positive common period is no greater than any
other positive common multiple. Equation (5.3) then retains the actual
integer sum `sum_i p_i t_i = m`, with positive particle count `m` in the
common period. The incommensurate continuation remains an author
expectation, not a theorem.

One finite countermodel has a proper Fermi gap at its first phase but a
closed gap at its second. Another has positive periods `3` and `2`, least
common period `6`, multiplicities `2` and `3`, component indices `1` and
`1`, and particle count `4`, so the left side is `5` and the printed
translation relation fails. Both countermodels are independently included in
the paper's fidelity certificate.

## Acceptance

- The original publisher paper is archived and source-audited.
- Finite-torus nonquantization and infinite-system quantization remain
  explicit, independent routes.
- Every source route terminates in a substantive checked Lean theorem.
- Shared-framework use retains exact selected semantics and separately exposes
  setup, band-following, integrated-current, Chern-index, and particle-unit
  correspondence calculations.
- Section-IV provenance is no longer hidden inside the final topological
  reading: Bloch derivative substitution, the two-parameter transport
  integral, the literal equation-(4.5) formula, and the
  Chern/singularity/node interpretation calculation are separate source claims
  consumed by the Chern and node-flux conclusions.
- The competing-period and complete-paper semantic atoms retain the
  inhabited all-phase open gap and equation (5.3); the competing-period atom
  also retains the phase-independent component index.
- `PrintedFilledBandTransportFormulaFourFive` keeps the selected
  transported amount equal to the occupied-band time-momentum derivative
  pairing integral with upper bounds `T` and `2 pi / L`. The integral
  operator and pairings remain imported mathematics; Lean checks that the
  formula survives the route rather than reconstructing Bloch analysis.
- `PrintedFilledBandCurrentFormulaTwoSeven` separately keeps the
  filled-band Bloch current equal to the band-pair momentum integral with the
  printed occupation and matrix-element integrand. The current route must
  retain this formula before it can build
  `EstablishedAdiabaticCurrentFormulas`.
- Competing-period and soliton calculations are proposition-valued contracts:
  the source map records them as premise-free imported paper inputs, while
  checked result steps apply them only to the exact setup, gap-closure,
  translation, and quantized-transport predecessors they require.
- The established shared result retains the followed filled-band sector,
  transported particles, selected integer index, exact particle-unit equality,
  and existential quantization conclusion. The implication-valued route is
  reconstructed from those direct outputs.
- The named
  `thouless_inputs_realize_selected_adiabatic_cycle_transport_setup` adapter
  grounds the exact infinite filled-band cycle setup without consuming
  following, transport, index, correspondence, or quantization outputs.
- All fourteen shared claims transfer to the selected theory and represented
  infinite periodic system.
- Topological interpretations, competing periods, and solitons remain
  paper-local.
- Every source claim and route has semantic coverage.
- Coverage reconstructs each nontrivial result from checked premise maps;
  legacy certificate extraction that could ignore declared predecessors is
  rejected by policy.
- Typed countermodels separate every positive-route stage, block existential
  quantization and completed outputs from reconstructing their premises, and
  preserve Thouless's finite-torus nonquantization as a paper-local route.
- A named filled-band transport integral cannot replace the displayed
  equation-(4.5) formula.
- A named filled-band current cannot replace the displayed equation-(2.7)
  formula.
- Technical completion and theory/model/world grounding are independent in
  both directions. The context owns all ten selected indices, and direct
  mutations of any index or retained relation fail exact selected semantics.
- The infinite filled-band route projects to
  `NonvacuousQuantizedAdiabaticCycleTransportAt` through a named paper theorem.
  A separate finite witness makes all ten selected indices and twelve
  relation families directly active in that completed proposition.
- Source, policy, build, formal-logic, and axiom audits pass.
