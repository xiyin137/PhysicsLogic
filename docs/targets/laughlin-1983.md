# Laughlin 1983 Target

## Primary Source

R. B. Laughlin, *Anomalous Quantum Hall Effect: An Incompressible Quantum
Fluid with Fractionally Charged Excitations*, Physical Review Letters 50
(1983), 1395-1398.

The archived original APS Letter is:

- `references/paradigm/condensed-matter/laughlin-1983/laughlin-1983.pdf`

No author TeX is available for this 1983 paper. The stable journal PDF is used
for both semantic parsing and pagination.

## Formal Scope

`PhysicsLogic/Papers/Laughlin1983.lean` must capture:

1. the lowest-Landau-level polynomial restriction, fermionic antisymmetry,
   pair-product ansatz, and angular-momentum homogeneity select an odd
   monomial pair factor and the corresponding Jastrow trial state;
2. the selected state has filling denominator `m` and is a variational
   ground-state candidate, not an asserted exact general solution;
3. small-system diagonalization and liquid-versus-charge-density-wave energy
   comparison are distinct support routes;
4. the squared wavefunction is mapped to a classical one-component-plasma
   Boltzmann weight with coupling `2m`, retaining p. 1396 equations (7)-(8)
   as `|psi_m|^2 = exp(-beta Phi)`, `beta = 1/m`, and
   `Phi = -sum_{j<k} 2m^2 log |z_j-z_k| + (m/2) sum_j |z_j|^2` on the
   nonempty-particle, noncoincident configuration domain;
5. the plasma fluid calculation and an explicit interpretation bridge yield
   a uniform electronic fluid, without making mathematical correspondence
   alone imply incompressibility;
6. adiabatic insertion of one flux quantum produces the quasihole
   deformation and a phantom plasma charge;
7. complete screening yields quasihole charge magnitude `e/m`;
8. rigid one-orbital displacement plus filling `1/m` independently yields
   the same charge by state counting;
9. both charge routes realize one well-defined shared charge sector for the
   selected quasihole;
10. the approximate projected quasielelectron construction separately yields
    a fractionally charged sector while retaining controlled-approximation
    status;
11. elementary symmetric-polynomial creation operators generate the
    antisymmetric state space when combined with factorization through the
    ground state;
12. finite excitation creation energy and the identification of compression
    with excitation injection establish incompressibility and a gapped
    long-wavelength compression mode;
13. preservation of charge magnitude under impurity localization,
    localization itself, and the gauge-invariance charge-conductance
    relation yield the fractional Hall plateau within the localized-band
    regime;
14. the quasielelectron state remains approximate, the exact crystallization
    point remains undetermined, and sufficiently strong disorder can destroy
    the effect.

## Shared Foundation

The paper independently realizes
`Framework/Charge.ChargeAssignmentContext`. The quasihole is an admissible
paper-local excitation, the paper-local charge-magnitude function realizes
the relational assignment exactly, and admissibility establishes a retained
exact-map assignment result. Each fractional-charge calculation consumes that
result's selected-sector occupancy and proves occupancy of the same
well-defined charge sector. A separate paper-local `ChargeInterpretation`
identifies the selected quantum Hall framework and represented excitation, and
a checked `excitation_charge_model_inputs_establish_theory_model_grounding`
theorem delegates to the generic conditional constructor from exact selection
and excitation admissibility, without assuming functional realization or
either fractional-charge calculation. It connects
the numerical charge-magnitude function to theory-level and physical claims
only when the model entails an admissible charge. Only the shared combination
theorem joins those independent results. The established endpoint constructs
functional realization, occupancy, and uniqueness directly. Separate adapter
theorems certify the named `excitationChargeModel` and exhaustively
realize and transfer all seven shared technical assignment claims. Every
`excitationChargeContext excitation regime` owns that excitation, that
physical regime, and Laughlin's complete charge-magnitude map. This keeps the
exact quasihole routes separate from the explicitly approximate
quasielectron route while using the same relational semantics.

The generic charge adapter now also projects that raw exact-map route to
`admissible_excitation_realizes_structural_functional_charge_assignment_explanation`.
`laughlin_fractional_charge_source_makes_shared_charge_route_applicable`
retains either plasma screening or orbital state counting as a typed source
relation, and
`laughlin_fractional_charge_source_realizes_source_structural_functional_charge_assignment_explanation`
adds that provenance without consuming the established assignment. This is
the general carrier-to-charge explanation; the more specific
fractional-Hall `q = e/m` explanation remains the separate layer below.

Together with Haldane 1983 and Arovas-Schrieffer-Wilczek 1984, the paper also realizes
`Framework/FractionalHallQuasiholeCharge.lean`. The shared route retains the
Hall fluid at filling `1/m`, the flux-insertion quasihole, the established
functional charge assignment, a proper fractional filling, positive electron
charge magnitude, and the exact result `q = (1/m)e`. Laughlin's complete
screening and orbital state-counting calculations remain independent
paper-local routes; each yields `m q = e` and separately realizes the shared
charge-identification theorem. The adapter constructs one exact retained
model, proves that it retains all selected values and relations, and requires
that certificate in both routes. Its output-led established result directly
retains the selected setup, assignment, exact value, selected sector, and
`0 < q < e`, then reconstructs the complete route. All thirteen shared claims
transfer through grounding built from the selected Hall setup, proper filling,
and positive reference charge, independently of the assignment and charge
calculation. Both the screening route and the state-counting route expose
`NonvacuousFractionalHallQuasiholeChargeAt`: the actual fluid, localized
quasihole, inhabited charge relation, exact value and sector, and bounds hold
at one selected model.
Both routes also expose
`DirectStructuralFractionalHallChargeExplanationAt`. The shared typed
constraint is satisfied by Laughlin's exact selected Hall setup, functional
assignment, and the corresponding screening or state-counting identification;
it necessitates the distinct localized occupied `q = (1/m)e` phenomenon with
strict subelectron bounds. The shared projection does not identify screening
with counting or absorb either calculation into the paradigm layer.

The source-sensitive charge projection keeps those two calculations
logically distinct. `laughlinFractionalHallChargeDerivationObtains` assigns
one token to the p. 1397 phantom-charge plasma mapping plus complete
screening, and another to flux insertion plus rigid one-orbital state
counting. `screening_inputs_make_shared_fractional_charge_route_applicable`
and `state_counting_inputs_make_shared_fractional_charge_route_applicable`
construct the common route from their respective raw inputs. The two source
explanation theorems consume neither a terminal `FractionalChargeSectorAt`,
an established shared charge, nor the ordinary structural explanation.
Consequently the common value `q = e/m` does not erase which of Laughlin's
two arguments established it.

`laughlinFunctionalFractionalChargeHandoffDerivationObtains` now makes their
base-charge-to-fractional-charge joins independently typed. Its screening
branch retains the literal equations-(7)-(8) Boltzmann/plasma formulas,
phantom insertion, complete screening, action on every orbital, and
`m q = e`. Its counting branch retains adiabatic flux insertion, the
one-orbital shift, the selected filling, and the same charge equation without
requiring the plasma analogy or complete screening.
`plasma_phantom_screening_realizes_source_sensitive_fractional_hall_charge`
and
`single_orbital_flux_counting_realizes_source_sensitive_fractional_hall_charge`
each match the exact selected nested charge model to the Hall model and
separately retain both source-sensitive child explanations plus their own
joining derivation. Policy explicitly rejects plasma or screening premises in
the counting theorem, and independent clients recover the distinct original
physical inputs directly.

The finite-system support route also realizes
`Philosophy/Evidence.RobustEvidenceContext.RobustlySupports`: diagonalization and
plasma-energy comparison are represented as distinct evidence routes.
Robust support is deliberately not promoted to exact truth.

The paper-local source graph is propositionally compositional. Finite-system
support is independent evidence for the selected candidate rather than a
logical consequence of the construction route. The plasma route extracts the
certified Jastrow identity; state counting extracts the certified filling
statement; the approximate quasielectron route extracts the certified filling,
Boltzmann plasma mapping, and reusable complete-screening output; the
operator-algebra route extracts the certified Jastrow identity; screening
extracts the certified Boltzmann plasma mapping; and the final transport route
extracts the certified uniform-fluid and two bulk-charge outputs. The plasma route stops at a
uniform electronic fluid. Incompressibility remains a later deduction from
finite excitation energy and compression-as-injection.

Together with Haldane 1983, the paper realizes
`Framework/GappedIncompressibleFluid.lean`. Laughlin's uniform-fluid result
supplies the selected fluid setup, while finite excitation energy and the
compression calculation establish the gap and its physical interpretation.
The adapter constructs `sharedGappedFluidModel` from the exact paper-local
validity, fluid-state, gap, incompressibility, and dissipation predicates, and
the context-owned ground-state description, fluid, and bulk regime. The named
model is the context's unique `selectedModel`, and
`gapped_fluid_model_retains_paper_semantics` is proved before establishing
route applicability. Replacing any of those three indices fails exact
semantics. The shared result retains the setup, spectral output,
incompressibility, and suppressed low-energy dissipation, with explicit
theory/model/world grounding. That grounding explicitly consumes the retention
certificate and the uniform-fluid setup; it does not consume the compression
calculation, gap, or interpreted outputs.
A separate finite framework witness realizes the complete selected gap and
interpretation route, while direct activity theorems make every retained index
and relation destroy the direct
`NonvacuousGappedIncompressibleFluidAt` proposition. The named Laughlin
projection keeps the valid fluid setup, calculated gap, incompressibility,
and suppressed dissipation together at the selected model without absorbing
fractional charge or Hall response.

The stronger source-sensitive projection records why that result obtains.
`LaughlinGappedFluidDerivation.finiteExcitationEnergyCompressionAndLongWavelengthInterpretation`
is realized only from the selected electronic fluid,
compression-as-excitation-injection, finite quasihole creation energy, and
`IncompressibilityTransportCalculation`. The theorem
`finite_excitation_compression_route_realizes_source_structural_gapped_fluid_explanation`
constructs the complete shared route from those same raw inputs and consumes
neither the established gapped-fluid result nor the ordinary explanation.
This matches journal p. 1397: finite creation energy and compression supply a
finite long-wavelength mode before incompressibility and zero-temperature
loss suppression are concluded.

No shared plasma analogy, broad fractional-quantum-Hall, Hall-plateau,
hierarchy, or topological-order framework is extracted.

## Logical Cautions

- The pair-product ansatz is an input to the wavefunction selection route.
- High finite-system overlap does not prove exactness for arbitrary particle
  number.
- A classical plasma representation does not by itself imply a physical
  quantum fluid; the interpretation bridge is explicit.
- The plasma source atom retains a nonempty particle family, positive inverse temperature,
  `beta = 1/m`, the Boltzmann norm-square relation, and the logarithmic
  equation-(8) potential rather than treating "one-component plasma" as a
  sufficient name. A finite countermodel keeps the named mapping and the
  displayed weight/potential equalities while failing `beta = 1/m`.
- Uniform fluid behavior and incompressibility are separate deductions.
- The quasihole construction is more controlled than the paper's approximate
  quasielelectron representation.
- Fractional charge does not identify an excitation by itself.
- Incompressibility alone does not establish the Hall plateau; localization
  and the gauge relation are additional premises.
- The conductance conclusion is restricted to a localized-state band and
  fails under sufficiently strong disorder.

## Acceptance Criteria

- `admissible_excitation_exhibits_nonvacuous_shared_charge_assignment`
  exposes an actual occupied charge sector for the selected excitation
  without absorbing either screening or state-counting into the shared route.

- Every source-mapped route ends in a substantive Lean theorem.
- Every route has an exhaustive semantic realization theorem.
- Every dependent route extracts its inherited physical input from a
  predecessor certificate instead of restating it as a fresh theorem
  parameter.
- The finite-system support route remains independent, while plasma,
  screening, counting, approximate-quasielectron, operator-algebra, and
  transport routes retain only their exact logical predecessor graph.
- The Jastrow state and charge/conductance results occur as value-level
  equalities, not claim labels.
- Imported diagonalization, plasma, screening, state-counting, algebra, and
  Hall calculations are explicit theorem hypotheses.
- The two fractional-charge routes remain independent before their agreement
  theorem.
- Both routes independently realize the narrower shared
  `FractionalHallQuasiholeCharge` result, including the exact `q = (1/m)e`
  value and strict fractional-magnitude bounds.
- Both routes expose the direct
  `NonvacuousFractionalHallQuasiholeChargeAt` endpoint at the named model.
- Both routes independently expose the typed structural explanation of the
  localized occupied fractional-charge sector.
- The screening and orbital-counting routes expose distinct source-sensitive
  explanations from their raw p. 1397 inputs; neither uses a terminal charge
  sector, shared endpoint, ordinary explanation, or Hall-plateau conclusion.
- Both routes consume the named exact-model retention certificate; the
  grounding theorem consumes neither route nor fractional-charge conclusion.
- `grounded_laughlin_fractional_charge_transfers_every_shared_claim`
  transfers all thirteen retained quasihole-charge claims through explicit
  grounding.
- Shared charge and evidence semantics are consumed in checked deductions.
- The gapped-fluid adapter establishes an output-led endpoint, reconstructs
  the complete technical route when needed, and proves theory/model/world
  grounding from the selected uniform-fluid setup alone.
- The gapped-fluid route projects to
  `NonvacuousGappedIncompressibleFluidAt`, so the selected fluid setup, gap,
  incompressibility, and suppressed dissipation hold directly at one model
  rather than only behind implication-valued clauses.
- A named certificate transfers every shared gapped-fluid claim without
  absorbing fractional charge, Hall response, or localization.
- The source-sensitive gapped-fluid theorem starts from the four raw
  p. 1397 inputs, preserves calculated-gap provenance, and does not use an
  established, nonvacuous, or ordinary-explanation shortcut.
- Countermodels reject exactness-from-support, quantum-fluid-from-mapping,
  and Hall-plateau-from-incompressibility shortcuts.
- The finite witnesses retain two independent evidence routes, trial energy,
  ground-energy lower bound, and eigenstate residual; Boltzmann and screening
  residuals with a separate compression gap and response; and localized
  excitation count, fractional charge, and Hall-response deviation. None of
  these distinctions is represented by a bare truth value.
- The equation-(6) and equations-(7)-(8) countermodels retain, respectively,
  a multi-particle positive-exponent Jastrow domain and a positive-particle,
  positive-inverse-temperature, positive-exponent plasma domain while refuting the
  displayed formulas; their setup predicates are nonvacuous.
- Source, policy, build, formal-logic, and axiom audits pass.

## Non-Goals

- proving lowest-Landau-level analysis or many-body spectral results;
- evaluating the finite-particle diagonalizations;
- proving OCP screening or its phase diagram;
- proving the symmetric-polynomial spanning theorem;
- deriving quasiparticle statistics or later topological-order formulations;
- reconstructing the modern hierarchy of fractional Hall states;
- asserting that the 1983 variational state is exact for generic
  interactions.
