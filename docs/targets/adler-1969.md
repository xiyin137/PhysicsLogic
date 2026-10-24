# Adler 1969 Formalization Target

## Primary Source

Stephen L. Adler, *Axial-Vector Vertex in Spinor Electrodynamics*, Physical
Review 177 (1969), 2426-2438.

The archived original is:

- `references/paradigm/symmetry/adler-1969/adler-1969.pdf`

This is the publisher-hosted original article. No author TeX exists. Source
anchors use the original journal pagination.

## Required Formal Content

`PhysicsLogic/Papers/Adler1969.lean` must distinguish:

1. the usual axial-current divergence and Ward identity obtained by formal
   field-equation manipulation;
2. external-line vertex diagrams from closed-loop diagrams;
3. the two-photon triangle as the exceptional linearly divergent loop for
   which loop-momentum translation is not valid;
4. the vector-gauge-invariant prescription and its extra divergence term;
5. failure of the axial Ward identity as a checked consequence of the
   literal equation-(22) surface term against the expected equation (21);
6. the two additional physical uniqueness restrictions, the real-photon
   spin-one constraint and heavy-fermion decoupling, which force the selected
   vector-gauge-invariant triangle value;
7. the fact that an anomaly-removing prescription violates those physical
   requirements;
8. failure of naive multiplicative renormalization and fourth-order axial
   vertex divergence;
9. divergent radiative corrections in local neutrino-lepton scattering and
   the separate muon-electron anomaly-cancellation modification;
10. gamma-five invariance of massless electrodynamics together with
    nonconservation of the associated quantum current;
11. the distinct modified conserved generator;
12. modification of the sigma-model PCAC equation and its effect on the
    neutral-pion two-photon prediction;
13. the note-added all-orders statement as an author claim rather than a
    locally proved loop theorem.

## Shared Framework Extraction

Adler 1969, Witten 1982, and Seiberg-Witten 1994 independently realize
`Framework/QuantumCurrentAnomaly.lean`.

The shared component contains only:

- a selected physical system and current;
- classical current conservation;
- a paper-local quantum calculation;
- an explicit bridge from that calculation to failed quantum conservation;
- a separate criterion identifying the obstruction as a current anomaly.

The output-led established shared result retains selected classical-current
setup and direct quantum-calculation, obstruction, and anomaly outputs; it
reconstructs the complete current-anomaly route. A separate interpretation grounds every shared claim in massless spinor
electrodynamics at the selected massless regime and axial current. The
foundation uses the exact `CurrentAnomalyContext`; it contains no dummy
background, global-symmetry, improvement, gauging, or mixed-anomaly fields.
The calculation remains distinct from both the containing theory and represented
physical regime.
The shared context itself owns that massless regime and axial current and
constructs one unique `selectedModel`; no candidate calculation can select a
different regime or current by presenting different indices. Framework
mutation theorems reject both changed indices and each of the six changed
route-used relation families. This selection is anchored at original journal
p. 2426, where Adler states nonconservation of the axial current despite the
gamma-five invariance of massless electrodynamics.
The separate direct audit constructs an inhabited current-anomaly route and
proves that either changed index or any changed relation destroys
`NonvacuousQuantumCurrentAnomalyAt`. Adler's
`massless_anomaly_exhibits_nonvacuous_quantum_current_anomaly` theorem obtains
that direct result from the complete massless calculation and anomaly
criterion.
`massless_anomaly_inputs_realize_structural_quantum_current_anomaly_explanation`
realizes the ordinary structural explanation from that complete route.
`adlerQuantumCurrentAnomalyDerivationObtains` separately identifies
`vectorGaugeInvariantTriangleAndMasslessGammaFiveReduction` with the formal
identity, triangle loop, vector-gauge-invariant divergence bridge, massless
setup, massless reduction, and anomaly-identification inputs.
`vector_gauge_invariant_triangle_inputs_realize_source_structural_quantum_current_anomaly_explanation`
reconstructs the triangle anomaly and then the massless-current route from
those source inputs. It does not consume an established shared anomaly or an
ordinary explanation.
`massless_current_model_inputs_establish_theory_model_grounding` uses the
selected massless spinor-electrodynamics setting, exact model retention, and
the classical massless axial-current setup. It does not use
`MasslessAnomalyCalculation`, the quantum
nonconservation result, or the anomaly-identification criterion.
`massless_anomaly_realizes_every_shared_quantum_current_anomaly_claim`
certifies all nine shared current-level claims, while
`grounded_massless_anomaly_transfers_every_shared_claim` transfers that
complete vocabulary to massless spinor electrodynamics and its represented
regime.

Triangle integrals, regulator prescriptions, anomaly coefficients, chiral
groups, residual finite subgroups, and vacuum structure remain paper-local or
in downstream components. `Framework/AnomalyRestrictedSymmetry.lean` now
consumes an established current-anomaly route before adding the independent
residual-order calculation and exact finite-law bridge.

The central triangle route now also retains original pp. 2429-2430 equations
(21)-(22), (30), and (32) as a selected value package.
`TriangleWardFormulaReadout` keeps the expected equation-(21) Ward
identity separate from the actual equation-(22) triangle divergence, including
the explicit `8 pi^2 k_1^alpha k_2^beta epsilon_(alpha beta sigma rho)`
surface term. It also keeps equation (32)'s mass term,
`-i (alpha_0 / 4 pi)` anomaly vertex, and two inverse-propagator
terms. The readout is bound to the same selected triangle,
vector-gauge-invariant prescription, bare mass, and bare fine-structure
constant as the paper route, while the existing pointwise equation-(30)
formula remains part of the package. A checked theorem derives failure of the
expected equation (21) from the nonzero equation-(22) surface term; it is not
accepted as a free failed-Ward predicate.

The Appendix A PCAC route now also retains the printed sigma-model equations
as value-level propositions over distinct divergence readouts. Equation
(A11) keeps the formal equation-of-motion prediction
`partial_mu j^5_mu|formal = (mu_0^2 / f_0) phi` as a selected starting
point. Equation (A22) keeps the actual quantum divergence with
the same `alpha_0 / (4 pi)` epsilon-contracted field-strength term
used by the selected anomaly logic. The sigma-model pion field, mass squared,
decay constant, formal divergence, quantum divergence, and field-strength
product remain distinct from
the spinor-electrodynamics equation (30) readouts.

`PCACAnomalyContributionNonzero` requires a genuinely nonzero selected
electromagnetic contribution, and
`nonzero_pcac_anomaly_separates_formal_and_quantum_divergences` proves that
equations (A11) and (A22) give different values. The independently sourced
`pcacDivergenceMismatch` conclusion is derived from the triangle anomaly,
formal PCAC setup, and modified-PCAC calculation alone. Its checked
dependency and epistemic ledgers exclude both the decay calculation and its
controlled-approximation status. A concrete selected witness has formal
divergence `6`, quantum divergence `8`, and anomaly contribution `2`.

## Logical Cautions

- Formal equation-of-motion manipulation is not treated as a valid quantum
  derivation in the singular triangle case.
- Equation (21) is retained as the identity one would expect if the Ward
  argument held; it is not conjoined with the actual equation (22).
- The external-line Ward-identity calculation and the closed-loop triangle
  are represented by distinct paper-local diagrams.
- Linear divergence does not itself select a physical prescription.
- Vector gauge invariance is a property of Adler's selected triangle value,
  not an independent a priori uniqueness axiom; Appendix A's real-photon and
  heavy-fermion restrictions force that value.
- Vector gauge invariance and the axial Ward identity cannot both be imposed
  by silently shifting loop momentum.
- A current anomaly does not imply a surviving finite subgroup.
- Gamma-five invariance of the massless Lagrangian does not imply conservation
  of the naive axial current.
- The modified conserved generator is not identified with conservation of
  that current.
- The conventional PCAC equation is represented as a posited starting point,
  now with its literal formal equation (A11), not as an assertion that the
  anomaly-corrected physical divergence obeys both equations simultaneously.
- A nonzero anomaly establishes the formal-versus-quantum divergence mismatch
  before any smooth decay extrapolation; the mismatch does not inherit the
  decay calculation's approximation status.
- Vector gauge invariance, the real-photon spin constraint, and
  heavy-fermion decoupling are independent physical restrictions rather than
  interchangeable labels.
- The PCAC decay estimate retains its smooth-extrapolation approximation.
- The all-orders statement retains its note-added epistemic status.

## Printed-Formula Domain Audit

The triangle countermodel retains a nonzero anomalous surface-term component
while withholding the printed Ward formulas. No constant named-output
predicate replaces this distinction.

## Acceptance Criteria

- Every substantive claim and inference has an original-paper anchor.
- All six routes terminate in substantive checked Lean theorems.
- Every source-map atom and route has exhaustive semantic coverage.
- Every paper-supplied calculation, bridge, criterion, approximation, and
  note-added scope is a premise-free source input; derived results apply
  those contracts to the exact semantic premises listed in the source map.
- Route certificates establish predecessor availability only: coverage
  extracts no physical conclusion from a certificate, and the raw all-routes
  theorem reconstructs all six routes from source inputs.
- Adler's massless calculation and anomaly-identification criterion first
  establish the complete shared `CurrentAnomalyRouteApplicableAt`
  proposition.
- Adler's massless route substantively realizes the shared
  quantum-current-anomaly component.
- The established shared result reconstructs the obstruction bridge, anomaly
  criterion, and complete route from its direct selected outputs.
- The selected classical-current model is grounded before, and does not imply,
  the quantum-current-anomaly route.
- The named massless model is the context-owned `selectedModel`; changing its
  regime, current, or any route-used relation fails exact selected semantics.
- The complete massless route yields
  `NonvacuousQuantumCurrentAnomalyAt`, and the generic finite model proves all
  eight retained model components directly active in that proposition.
- The ordinary structural explanation follows from the complete massless
  route, while the source-sensitive explanation additionally exposes Adler's
  typed triangle-to-massless-current derivation.
- The PCAC setup retains equation (A11), the modified calculation retains
  equation (A22), and the final decay result retains both selected formulas
  over distinct formal and physical divergence values, a nonzero anomaly,
  and their proved inequality.
- The independently sourced PCAC divergence-mismatch result has no decay
  calculation or controlled-approximation dependency. Concrete countermodels
  reject conflated divergence values and zero-anomaly lookalikes.
- Eleven independently inhabited fidelity boundaries retain the printed Ward
  formulas, nonzero anomaly, two-photon multiplicity, classical/quantum
  conservation distinction, vector Ward identity, real-photon spin
  restriction, and heavy-fermion decoupling.
- `equation_twenty_two_blocks_expected_equation_twenty_one` derives the
  failed triangle Ward identity from a nonzero retained surface term, and
  `triangle_anomaly_retains_selected_triangle_ward_formula` keeps the
  equations-(21)-(22), (30), and (32) package in the established anomaly.
- `named_triangle_loop_calculation_does_not_supply_equations_twenty_two_and_thirty_two`
  blocks a triangle-calculation name from substituting for the printed Ward
  formulas.
- A generic countermodel proves that a complete established anomaly and its
  ordinary explanation do not recover a missing paper-local derivation.
- Witten and Seiberg-Witten retain separate downstream finite-subgroup
  calculations.
- Source, policy, build, formal-logic, and axiom audits pass.
