# Laughlin 1981

## Primary Source

- R. B. Laughlin, *Quantized Hall Conductivity in Two Dimensions*, Physical
  Review B 23 (1981), 5632-5633.
- DOI: `10.1103/PhysRevB.23.5632`.
- `references/paradigm/condensed-matter/laughlin-1981/` contains the complete
  APS copy of the original rapid communication, a layout-preserving text
  extraction, provenance, and checksums.

No author TeX is known. The formalization follows the original two-page
article rather than later Chern-number accounts of the integer quantum Hall
effect.

## Target

Parse the paper's complete logical structure:

1. retain the loop geometry, normal magnetic field, disorder-broadened
   extended bands, localized tails, Fermi level, and mobility-gap regime;
2. state the current as the adiabatic flux derivative of total energy;
3. distinguish localized states, whose flux response is a gauge phase and
   whose loop current vanishes, from phase-coherent extended states;
4. retain the ideal effective-mass and Landau-gauge calculation of state-
   center shift, energy change, one-flux-quantum gauge return, integer edge
   transfer, and equation (11): equations (7)-(9) retain
   `y_0 = omega_c^-1 (hbar k/m* - cE_0/H_0)`,
   `y_0 -> y_0 - Delta A/H_0`, and the displayed Landau-state
   energy before Lean checks the linear energy shift; equation (11) retains
   `DeltaPhi = hc/e` and
   `I = cneV/DeltaPhi = ne^2 V/h`;
5. separately retain the dirty interacting extension: exact gauge return,
   quasiparticle blocking by the mobility gap, and an allowed integer edge
   transfer that may differ from the ideal integer or vanish;
6. expose the bridge from quantized flux-cycle charge transfer to quantized
   Hall conductance with the explicit real value `ne^2/h`;
7. retain edge gap collapse, edge thermalization, equality of the isothermal
   edge derivative and adiabatic interior derivative, and reversible pumping;
8. distinguish finite normal resistance and the printed equation (12)
   correction `|Delta R_H / R_H| = (R_H / R)^2`, including the stated
   negative Hall-resistance shift, from the speculative thermal-activation
   account; and
9. preserve flux dependence, the ring-to-strip replacement, and tunneling as
   unresolved qualifications rather than silently closing them.

## Logical Cautions

- A mobility gap and adiabatic following do not calculate an integer transfer.
- A mobility gap in the extended-state spectrum is not a gap in the complete
  density of states: localized states may remain at the Fermi level.
- Gauge return constrains the allowed final excitation but does not identify
  its integer without a separate paper-local calculation.
- The protected object is the existential property of integer Hall
  quantization, not equality of the ideal and dirty integer witnesses.
- Bulk charge-transfer quantization requires a distinct bridge to Hall
  conductance.
- An integer label alone is not Hall quantization: the selected conductance
  must equal the real coefficient `ne^2/h`, and the source current law must
  retain both displayed equation-(11) forms plus `DeltaPhi = hc/e`.
- A named Landau-gauge shift is not equations (7)-(9): the selected center,
  shifted center, and two energy values must satisfy their printed formulas,
  and the linear energy change is then a checked consequence.
- Edge thermalization is part of the reversible-pump argument, not a source
  of quantization error.
- Positive normal resistance and a Hall-resistance deficit do not determine
  equation (12); its absolute-value equality does not determine the sign
  without the separate statement that the measured resistance is too small.
- A nonzero finite-resistance correction does not establish that thermal
  activation dominates competing effects while tunneling remains unresolved.
- The paper's tunneling and geometry qualifications remain open obligations.

## Lean Semantics

`Coverage.lean` treats the current, ideal-flux, adiabatic-following,
integrated-transfer, integer-transfer, charge-correspondence, conductance,
edge, and resistance-correction calculations as premise-free raw contracts.
It also treats the selected equations-(7)-(9) state-center/energy package as
its own premise-free source claim. The ideal result step must recover that
formula claim together with the ideal setup and calculation before invoking
the paper theorem.
Each result step recovers exactly its declared inputs from checked
`ClaimsHold` premises before invoking the corresponding paper theorem.
In particular, the dirty route first establishes quantized charge transfer,
then derives the protected Hall-transfer bridge from that transfer, current
rigidity, and the raw current-law contract, and only then derives bulk Hall
quantization from the ideal setup/result, bulk loop setup, and established
protected bridge. Predecessor route certificates establish availability only;
they are not mined for physical atoms.

### Finite-Normal-Resistance Formula

The archived publisher image is needed here: text extraction destroys the
superscript and fractional layout of equation (12). The printed equation is

```text
|Delta R_H / R_H| = (R_H / R)^2,
```

where `R_H` is the positive ideal Hall resistance, `R` is the positive normal
resistance per square, and the preceding sentence specifies that the measured
Hall resistance is too small. `HallResistanceCorrectionFormulaReadout` keeps
the ideal value, normal resistance, signed correction, and measured value as
separate real quantities. Its selected representation identifies the ideal
resistance with the reciprocal of the selected Hall conductance and links
the other values to the framework's actual resistance readouts.

Lean proves the signed consequence

```text
Delta R_H = -R_H^3 / R^2.
```

The existing `correctionCalculation` source claim now includes this entire
formula package, and `QualifiedErrorAssessment` cannot be obtained from a
bare named correction. A physical witness uses `R_H = 2`, `R = 4`,
`Delta R_H = -1/2`, and measured resistance `3/2`. Inhabited countermodels
distinguish an arbitrary deficit from equation (12), the absolute correction
from its required negative sign, and the correction itself from thermal-
dominance speculation.

## Printed-Formula Domain Audit

The Landau-gauge countermodel retains positive effective mass, cyclotron
frequency, charge, magnetic field, and light-speed scales while withholding
equations (7)-(9). No constant named-output predicate replaces this
distinction.

## Acceptance

- The original publisher paper is archived and source-audited.
- Every source route terminates in a substantive checked Lean theorem.
- Ideal, dirty interacting, edge, and qualified-error routes remain distinct.
- The dirty route imports the ideal source result through a checked
  protected-prediction route, while permitting a different integer or zero.
- Source-map audits keep independent inputs and implication-valued contracts
  premise-free, while exact result-step audits require each selected
  predecessor, setup, contract, bridge, and qualification explicitly.
- Semantic coverage reconstructs every route from raw paper inputs and
  `ClaimsHold`; the all-routes theorem assumes no completed route certificate.
- Shared-framework use retains exact selected semantics and separately exposes
  setup, adiabatic-following, charge-transfer, integer-transfer, and
  charge-unit correspondence calculations.
- The established shared result retains the followed mobility-gap sector,
  transferred charge, selected electron-count index, exact charge-unit
  equality, and existential quantization conclusion. The implication-valued
  route is reconstructed from those direct outputs.
- The paper-local conductance layer retains real values for charge, current,
  voltage, conductance, `h`, `c`, and the flux quantum. A checked theorem
  shows that equation (11)'s current coefficient agrees with the explicit
  quantized-conductance formula, while a finite countermodel blocks replacing
  the formula by a bare integer-multiple label.
- The ideal Landau-gauge layer retains real values for `m*`,
  `omega_c`, `hbar`, `k`, `e`,
  `E_0`, `H_0`, `c`, the selected Landau index,
  initial and shifted centers, the vector-potential increment, and both
  energy values. Lean checks that equations (8)-(9) imply the printed linear
  energy change, and a finite countermodel blocks replacing equations (7)-(9)
  by a named Landau-gauge shift.
- The named
  `laughlin_loop_inputs_realize_selected_adiabatic_cycle_transport_setup`
  adapter grounds the exact loop/mobility-gap setup without consuming
  following, transport, index, correspondence, or quantization outputs.
- All fourteen shared claims transfer to the selected theory and represented
  Hall-ribbon experiment.
- Every source claim and route has semantic coverage.
- Typed countermodels separate every route stage, show that an unrelated
  integer-multiple conclusion does not recover Laughlin's selected transfer
  calculation, and block completed outputs from reconstructing setup.
- Technical completion and theory/model/world grounding are independent in
  both directions. The context owns all ten selected indices, and direct
  mutations of any index or retained relation fail exact selected semantics.
- The dirty interacting flux route projects to
  `NonvacuousQuantizedAdiabaticCycleTransportAt` through a named paper theorem.
  A separate finite witness makes all ten selected indices and twelve
  relation families directly active in that completed proposition.
- Source, policy, build, formal-logic, and axiom audits pass.
