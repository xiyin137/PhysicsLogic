# Polchinski D-Brane Charge Target

## Primary Source

Joseph Polchinski, *Dirichlet-Branes and Ramond-Ramond Charges*,
arXiv:hep-th/9510017v3 and *Physical Review Letters* **75** (1995),
4724-4727.

The original substantive author TeX and stable v3 PDF are archived under:

- `references/paradigm/string-theory/polchinski-dbranes-1995/`

ArXiv v1 and v2 were withdrawn one-kilobyte placeholders; v3 is the first
available paper.

## Formal Scope

`PhysicsLogic/Papers/Polchinski1995.lean` captures:

1. mixed Neumann-Dirichlet boundary conditions, endpoint confinement,
   IIA/IIB parity, and open-closed consistency as an admissible D-brane
   construction shared by later branches;
2. transverse massless open modes, inverse-coupling disk tension, reflected
   supercharges, and the half-BPS dynamical-brane conclusion, with the
   reflected-supercharge route retained in the established result;
3. mixed Ramond boundary-state gluing and coupling to a rank `p+1`
   Ramond-Ramond potential;
4. the parallel-brane annulus, stretched-string mass shift, open/closed
   factorization, oscillator sum, nonzero NSNS/RR cancellation, and RR source
   normalization, with both open- and closed-channel calculations retained;
5. Hodge-dual `p` and `6-p` branes, generalized Dirac quantization, and
   saturation of the minimum unit;
6. the unresolved conflict between individual-charge normalization
   conventions and the author's separate duality expectation;
7. strong evidence and the explicitly conjectural identification of
   D-branes as intrinsic nonperturbative RR sources and alternate black-brane
   representations;
8. completeness of the displayed electric and magnetic RR source spectrum;
9. compact orientifold charge cancellation, the sixteen-brane type-I route,
   and the D9/crosscap `SO(32)` tadpole condition, retaining equations
   (19)-(20) as selected source-coefficient formulas;
10. the IIA nine-form potential, constant dual ten-form, positive
    cosmological contribution, undetermined magnitude, and open
    quantization/four-dimensional questions, retaining the ten-form kinetic
    action, field equation, and squared-field contribution formula.

The boundary-state, annulus, and Dirac-pair setup propositions contain only
their branch-local physical data. The established dynamical brane, RR source,
and annulus normalization are separate predecessor outputs consumed explicitly
by the calculations that need them. Conversely, the displayed RR-spectrum,
orientifold, and top-form arguments are independent paper branches: their
local hypotheses already state the relevant source or field-equation inputs,
so they are not made descendants of the selected boundary-state route merely
because they occur later in the paper.

The source map also keeps implication-shaped paper contracts separate from
their applications. Open/closed cylinder factorization is its own annulus
premise, rather than being hidden inside the closed-channel calculation. The
D9 ten-form coupling, minus-thirty-two crosscap source, and zero-net-source
ten-form equation are likewise separate orientifold premises. Calculation and
interpretation contracts enter independently; only the corresponding result
step consumes the selected setup, predecessor output, and named contract.

The late branches now also keep their paper equations as typed value
readouts. `D9TadpoleFormulaReadout` stores the equation-(19) D9 coefficient
`n mu_9`, the equation-(20) crosscap-shifted coefficient
`(n - 32) mu_9`, and the zero-source equation. The checked theorem derives
the selected count `n = 32` from those equations and a nonzero source unit,
and the orientifold result retains that same readout. Separately,
`IIATopFormFormulaReadout` stores the `F_10 *F_10` kinetic action,
`d *F_10 = 0`, and the positive-coefficient squared-field contribution.
Its checked theorem proves positivity only for the selected nonzero dual
field, while the route still retains the paper's undetermined magnitude and
open quantization status.
The source map now exports both packages separately:
`orientifold_route_exposes_selected_d9_tadpole_formula` projects the D9
readout from the checked orientifold result, and
`top_form_route_exposes_selected_iia_top_form_formula` projects the IIA
readout from the checked top-form result. Coverage recovers those exact
result premises from `ClaimsHold`; it does not add a second formula
hypothesis or replay either late calculation.

The mixed-boundary construction is now its own predecessor output. The BPS
route and the direct Ramond boundary-state route both consume that admissible
construction, but the boundary-state source result does not inherit the BPS
conclusion. This follows the paper's distinction between BPS/tension evidence
that suggests RR charge and the later direct boundary-state calculation that
establishes the coupling.

Semantic coverage now reconstructs each nonempty result step from its checked
`ClaimsHold` premise map. Route certificates establish only predecessor
availability: they are not used to recover a predecessor atom, to replay a
calculation, or to certify a conclusion independently of the selected
paper-local setup and contract. The exhaustive theorem starts from all
twenty-seven raw construction, boundary-state, annulus, Dirac-pair,
normalization, spectrum, orientifold, and top-form inputs and constructs the
ten routes in source order.

## Shared Framework Boundary

The selected D-brane source realizes
`PhysicsLogic.Framework.Charge`: an admissible physical carrier is assigned
the paper-local RR charge data by an exact functional relation, and the
assignment is grounded separately in theory and world semantics. The named
`rrChargeContext` owns `selectedBrane`, the complete RR-charge map, and the
unit regime; `rrChargeModel` is its unique `selectedModel` and is certified
before applicability or grounding. The adapter
exhaustively realizes and transfers all seven shared technical assignment
claims rather than grounding only the numerical RR charge.
`rr_charge_model_inputs_establish_theory_model_grounding` consumes the
selected brane's admissibility and the explicit physical statement that it
carries its map-selected RR charge; it does not consume the boundary-state
route, functional realization, or established assignment. The source theorem
supplies both setup facts and the technical route separately, while the
output-led established endpoint constructs occupancy and uniqueness directly.

The generic adapter now also separates ordinary charge explanation from
boundary-state provenance. `selected_rr_source_realizes_structural_functional_charge_assignment_explanation`
uses the raw selected-source route before the established endpoint, while
`boundary_state_annulus_dirac_pairing_realizes_source_structural_functional_charge_assignment_explanation`
adds the typed boundary-state, annulus, and minimal-Dirac-pairing derivation.
The source relation is not reconstructed from the common RR charge map.

The later boundary-state, annulus, and Dirac route also realizes the narrower
`PhysicsLogic.Framework.QuantizedBraneRRFluxCharge` component independently
shared with Maldacena 1997. Its carrier is the selected electric-magnetic
brane pair because the paper computes their integer Dirac pairing rather than
an independently fixed integer normalization for either brane. The paper-local
source derivation retains mixed-boundary construction, Ramond ground-state
coupling, both annulus channels, Hodge duality, Dirac-string invisibility, and
the minimal-quantum calculation. The shared endpoint retains `n = 1`,
quantized flux, and occupied sector; it does not settle the individual-charge
normalization conflict or intrinsic-source conjecture.

No generic D-brane framework is extracted. This paper does not independently
repeat Maldacena/Itzhaki worldvolume decoupling, and the existing
`BraneWorldvolumeDecoupling` component does not define D-branes, RR source
couplings, annulus factorization, BPS force cancellation, Dirac pairing,
orientifold tadpoles, or top forms.

## Logical Cautions

- Half-BPS behavior and inverse-coupling tension are evidence for RR charge,
  not the direct source calculation.
- The direct Ramond boundary-state source calculation requires the admissible
  mixed-boundary construction, not the completed BPS conclusion.
- Vanishing total force is cancellation of nonzero NSNS and RR exchanges,
  not absence of either exchange.
- The annulus fixes a charge normalization and the electric-magnetic product;
  a product does not determine both individual charges.
- Minimum Dirac pairing is strong evidence for the duality identification,
  not a proof that the D-brane and black-brane descriptions are identical.
- The paper explicitly leaves one individual normalization comparison
  unreconciled.
- The `SO(32)` result is a scoped D9/crosscap source-cancellation argument,
  not a generic classification of all orientifolds.
- A constant top form gives the stated cosmological contribution but does not
  establish flux quantization or resolve four-dimensional physics.

## Printed-Formula Domain Audit

The Dirac, D9, and IIA countermodels retain positive kinetic normalization,
nonzero D9 source unit, and positive-coefficient/nonzero top-form domains
while withholding the printed flux, tadpole, and squared-field formulas. No
constant named-output predicate replaces these distinctions.

## Acceptance Criteria

- `selected_rr_source_realizes_structural_functional_charge_assignment_explanation`
  exposes the ordinary generic charge explanation, while
  `boundary_state_annulus_dirac_pairing_realizes_source_structural_functional_charge_assignment_explanation`
  retains the boundary-state/annulus/Dirac source token without consuming the
  established assignment or intrinsic-source interpretation.
- `selected_rr_source_exhibits_nonvacuous_shared_charge_assignment` exposes
  an inhabited RR charge route from the established boundary-state source
  while leaving intrinsic-source and completeness interpretations separate.
- `dynamical_bps_brane_retains_reflected_supercharge_route` keeps the
  reflected-supercharge mechanism together with half-supersymmetry and BPS
  status instead of dropping it after the spectrum calculation.
- `mixed_boundary_conditions_establish_admissible_dbrane` gives the common
  mixed-boundary construction its own proposition-valued result, while
  `direct_boundary_source_depends_on_construction_not_bps` checks that the
  direct Ramond source branch consumes that result without inheriting the BPS
  route.
- `annulus_normalization_retains_open_and_closed_channel_calculations` keeps
  the oscillator sum, cylinder factorization, separated exchanges, and
  no-force conclusion together with the normalization endpoint.
- `annulus_normalization_retains_rr_charge_value` exposes the exact charge
  normalization equation consumed by the later Dirac-pair calculation.
- `annulus_charges_saturate_one_dirac_unit` retains the proved integer
  equation `diracQuantumAt selectedBrane magneticDualBrane = 1`, rather than
  replacing it with an unconnected minimality label.
- `polchinski_inputs_realize_source_structural_quantized_rr_flux_charge_explanation`
  exposes the complete boundary-state/annulus/Dirac derivation while
  establishing only the shared pair-charge phenomenon.
- `grounded_polchinski_quantized_rr_flux_charge_transfers_every_claim`
  transfers every shared quantized-flux claim to the selected theory and
  represented brane pair.
- `downstream_setups_are_local_to_their_routes` and
  `dependent_routes_consume_certified_predecessor_outputs` ensure that the
  boundary-state, annulus, Dirac, intrinsic-source, and final routes do not
  restate inherited conclusions as fresh setup assumptions.
- `routes_have_exact_predecessor_graph` fixes the direct route graph, while
  `local_setups_and_raw_inputs_are_independent_hypotheses` keeps annulus
  factorization, normalization evidence, D9 coupling, crosscap source,
  ten-form equation, and top-form scope as explicit paper inputs.
- `calculation_and_interpretation_contracts_are_independent_hypotheses` and
  `result_steps_apply_selected_inputs_and_contracts` ensure that supplied
  calculations and interpretations are not disguised consequences of earlier
  claims and that each result consumes the exact inputs used by its theorem.
- `independent_late_routes_have_no_spurious_dependencies` keeps the
  RR-spectrum, orientifold, and top-form branches independent until the final
  paper assessment recombines them.
- `zero_orientifolded_source_forces_thirty_two_d9_branes` derives the
  selected D9 count from the literal equations (19)-(20) readout, and
  `orientifold_result_retains_selected_d9_tadpole_formula` keeps that readout
  in the scoped orientifold endpoint. The source route then exposes the same
  package through `orientifold_route_exposes_selected_d9_tadpole_formula`
  only after recovering the checked orientifold result.
- `source_formula_gives_positive_cosmological_contribution` derives
  positivity from the selected nonzero dual field and positive coefficient,
  while `top_form_result_retains_selected_iia_formula` keeps the kinetic,
  field-equation, and squared-field formulas in the open top-form endpoint.
  `top_form_route_exposes_selected_iia_top_form_formula` makes that package a
  separate route output projected from the checked top-form result.
- `named_d9_tadpole_calculation_does_not_supply_equations_nineteen_and_twenty`
  and `named_iia_top_form_calculation_does_not_supply_squared_field_formula`
  block replacing either formula package by a name alone.
- Every nonempty coverage step extracts its selected atoms from a checked
  `ClaimsHold` map and applies the corresponding paper-local theorem; no route
  certificate is mined for a semantic witness.
- `all_routes_are_semantically_realizable` and
  `route_semantic_realization_is_exhaustive` construct all ten routes from
  twenty-seven raw paper-local inputs rather than assuming completed route
  certificates.

- Every main route terminates in a substantive Lean theorem.
- Every imported string calculation has an exact proposition-valued output
  used by downstream deductions.
- Every source-map atom has paper-local semantic content.
- Every named route has a checked semantic realization theorem.
- The charge adapter retains the exact paper-local map, admissibility,
  assignment, and theory/model/world grounding.
- Countermodels separate BPS evidence from source identification, no-force
  cancellation from zero exchange, open-channel vanishing from closed-channel
  factorization, product quantization from individual normalization, charge
  assignment from intrinsic identity, expectation from establishment, and
  constant top forms from quantization.
- The value-bearing `p=3` countermodel retains the mixed-boundary split
  `(4,6)`, one of two bulk supercharges, six transverse modes,
  inverse-coupling disk tension, a nonzero direct boundary source, a vanishing
  three-term oscillator sum, nonzero `(1,-1)` NSNS/RR exchange, the printed
  annulus normalization, and one Dirac unit. The separate two-brane witness
  retains `mu_2 alpha'=2 pi`, `alpha_2(2 pi alpha'^3)=1`, and the
  factor-of-two conflicting convention. The constant positive top-form
  witness records quantization as an open question, not as a claim of
  nonquantization. No proposition-pair truth table replaces these D-brane
  distinctions.
- Source, policy, build, formal-logic, and axiom audits pass.

## Non-Goals

- proving boundary conformal field theory or the Ramond boundary state;
- evaluating the annulus or theta-function asymptotics in Lean;
- proving generalized Dirac quantization;
- reconciling the normalization discrepancy left open in the paper;
- constructing black p-branes or proving their identity with D-branes;
- developing later K-theoretic D-brane charge classification;
- classifying orientifolds or proving all consistency conditions sufficient;
- resolving top-form quantization or the cosmological constant problem.
