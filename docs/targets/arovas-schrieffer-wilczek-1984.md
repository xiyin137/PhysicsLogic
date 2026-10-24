# Arovas-Schrieffer-Wilczek 1984 Target

## Primary Source

Daniel Arovas, J. R. Schrieffer, and Frank Wilczek, *Fractional Statistics
and the Quantum Hall Effect*, Physical Review Letters 53 (1984), 722-723.

The archived original APS Letter is:

- `references/paradigm/condensed-matter/arovas-schrieffer-wilczek-1984/arovas-schrieffer-wilczek-1984.pdf`

No author TeX is known to be available. The stable two-page journal PDF is
used for semantic parsing and pagination.

## Formal Scope

`PhysicsLogic/Papers/ArovasSchriefferWilczek1984.lean` must capture:

1. the Laughlin state and equations (2)-(3) define paper-local quasihole and
   quasiparticle wavefunctions at filling `nu = 1/m`;
2. slow closed transport of the quasihole coordinate invokes the adiabatic
   theorem and produces an additional phase distinct from the dynamical
   phase and independent of traversal duration;
3. the state-inner-product phase derivative and the one-electron density
   calculation evaluate the large-loop phase, with localized finite-size
   corrections explicitly controlled;
4. matching that phase to the electromagnetic loop phase identifies the
   quasihole charge magnitude as `nu e`;
5. the separately deferred analogous calculation identifies the
   quasiparticle charge as the opposite value;
6. comparing a second quasihole well outside and well inside the loop changes
   the enclosed electron number by `-nu` and yields encircling phase
   `2 pi nu`;
7. the encircling-to-exchange bridge gives exchange phase `pi nu`, recovering
   Fermi statistics at unit filling and fractional statistics at
   nonintegral filling;
8. with a third quasiparticle nearby, path dependence makes a bare
   pair-permutation classification insufficient;
9. equations (13)-(14): a nondynamical statistical vector potential whose
   `e*/(hbar c)` circulation is `2 pi nu`, whose planar components retain
   `Phi0 z-hat x (r-r_b) / (2 pi |r-r_b|^2)` away from the quasihole
   singularity, and whose fermionic convention replaces `Phi0` by
   `Phi0 (1 - 1/nu)`, reexpressing the phase using conventional particle
   statistics and a more complicated effective Lagrangian;
10. a physical flux tube of arbitrary magnitude accumulates charge
    `nu e Phi/Phi0` without requiring a rational flux ratio;
11. the quasihole state remains variational rather than the actual adiabatic
    state, robustness is an expectation, and exactness is available only
    under the paper's model-Hamiltonian reading.

## Shared Foundation

The paper independently realizes four active shared components.

`Framework/AdiabaticCyclePhase` retains only the parameter-dependent family,
closed slow cycle, transported sector, additional phase, distinction from
the dynamical phase, and traversal-duration independence. Berry 1984 is the
independent second realization. The stronger curvature and
representation-redundancy requirements of `Framework/AdiabaticHolonomy` are
not imposed on this paper. The paper adapter separately grounds the exact
fourteen-component cycle-phase model in quasihole adiabatic transport and the
selected Hall quasihole. The shared context owns all five selected objects and
nine relation families; a definitional theorem proves they are exactly
paper-local, and direct mutations of any component violate selected semantics.
Its theory bridge
retains Hamiltonian dependence and transportability; its world bridge retains
the represented quasihole, normalized state, and slow transport. Neither
bridge assumes the established shared phase. The named
`quasihole_cycle_phase_model_inputs_establish_theory_model_grounding` theorem
takes `AdiabaticTransportSetup` and those two interpretation propositions
explicitly. The named
`quasihole_adiabatic_setup_realizes_shared_selected_cycle_phase_setup`
theorem maps represented, normalized, slow closed-loop transport to the exact
shared setup. Grounding consumes no adiabatic calculation, phase output, route
applicability, or established phase. Exact selection without setup cannot
ground, while a checked converse grounds the selected setup with false phase
outputs. Charge and statistics interpretations remain separate paper-local
routes.

The established quasihole cycle route must additionally expose
`adiabatic_transport_exhibits_nonvacuous_shared_cycle_phase`, anchored to
p. 722 and eqs. (4)-(7). It must delegate to the shared projection and retain
the paper's actual qualification: slow closed quasihole transport yields an
additional phase distinct from the dynamical phase and independent of
traversal duration, without importing the later charge or statistics
interpretations.

The same p. 722 route must expose
`adiabatic_transport_realizes_structural_cycle_phase_explanation`. Its typed
constraint retains the quasihole Hamiltonian family, parameter space,
transport loop, one-quasihole sector, and loop phase and is satisfied only by
the complete selected adiabatic route. The distinct phase phenomenon retains
the additional phase, dynamical distinction, and duration independence. The
projection does not import the downstream electromagnetic charge matching or
two-quasihole exchange interpretation.

The p. 722 calculation also earns the distinct source token
`ArovasAdiabaticCycleDerivation.normalizedQuasiholeTransportAndStateInnerProductPhase`.
The raw relation `ArovasAdiabaticCycleDerivationObtains` requires exactly the
represented normalized `AdiabaticTransportSetup` and the
`AdiabaticTheoremCalculation` based on the state inner product.
`quasihole_adiabatic_inputs_make_shared_cycle_phase_route_applicable`
constructs the common route directly, and
`quasihole_adiabatic_inputs_realize_source_structural_cycle_phase_explanation`
combines it with that raw source relation. Neither theorem consumes an
established cycle-phase endpoint or any later density, charge, two-quasihole
exchange, or statistical-potential result. The common endpoint therefore does
not reconstruct this Hall-quasihole provenance.

`Framework/Charge` represents quasihole and quasiparticle charge assignments
as relational sectors realized by the paper-local charge function. A separate
`ChargeInterpretation` identifies the fractional-statistics framework and
represented Hall excitation, and
`excitation_charge_model_inputs_establish_theory_model_grounding` delegates
to the generic conditional constructor from exact selection and excitation
admissibility, without consuming phase matching, opposite-charge calculation,
functional realization, or an established assignment. It connects the model charge to its theory-level and
physical claims. The named `excitationChargeModel` is certified before either
route. The adapter exhaustively realizes and transfers all seven shared
technical assignment claims. Its output-led endpoint directly constructs
functional realization, occupancy, and uniqueness. The phase matching and opposite-charge
calculations consume the technical assignments in checked theorems. The
context is parameterized by the chosen excitation and Hall regime and owns
the complete charge map, so the quasihole and opposite-charge quasiparticle
are distinct exact selections. This does not erase the paper's qualification
that the trial state is variational and its robustness claim is an
expectation.

The generic charge layer now also exposes an ordinary structural explanation
directly from excitation admissibility and exact graph realization.
`arovas_fractional_charge_source_makes_shared_charge_route_applicable` and
`normalized_density_phase_matching_realizes_source_structural_functional_charge_assignment_explanation`
then retain the normalized-density Berry-phase/electromagnetic-loop derivation
as typed provenance for that generic assignment. This projection is distinct
from the narrower fractional-Hall charge explanation below and does not
consume its established endpoint.

`Framework/FractionalHallQuasiholeCharge` is independently realized here,
in Laughlin 1983, and in Haldane 1983. The adapter retains the selected Laughlin fluid, localized
one-quasihole state, exact charge assignment, proper fractional filling, and
positive electron-charge magnitude. It constructs an exact retained
model and proves semantic retention before the paper-local adiabatic-cycle,
density, and electromagnetic phase-matching calculations establish the route.
The output-led shared result directly retains the selected setup, functional
assignment, exact value `q = nu e`, occupied sector, and `0 < q < e`, then
reconstructs the implication-valued route. All thirteen claims transfer
through grounding that uses the selected setup, proper filling, and positive
reference charge without assuming the assignment or charge calculation. The adiabatic phase-matching route
also exposes the direct
`NonvacuousFractionalHallQuasiholeChargeAt` endpoint at its selected model.
The same route exposes
`DirectStructuralFractionalHallChargeExplanationAt`: its selected Hall setup,
functional assignment, and density/electromagnetic phase match satisfy the
typed charge constraint and necessitate the distinct localized occupied
`q = nu e` phenomenon with strict subelectron bounds. This structural
projection neither identifies phase matching with screening or counting nor
imports the later exchange-statistics result.
The shared layer does not absorb the adiabatic, density, or electromagnetic
mechanisms.

The charge route has its own source token, separate from both the earlier
generic cycle-phase token and the later two-quasihole statistics token.
`arovasFractionalHallChargeDerivationObtains` requires the represented
one-quasihole state, adiabatic setup and state-inner-product calculation,
density-phase calculation, electromagnetic charge match, admissibility, and
charge conventions. The route constructor derives the needed established
cycle phase from those raw adiabatic inputs. The source-sensitive explanation
therefore uses neither a prepackaged established cycle phase nor any exchange
phase, statistics classification, statistical potential, or arbitrary-flux
result.

`arovasFunctionalFractionalChargeHandoffDerivationObtains` now separately
records the join from this exact base charge assignment to fractional Hall
charge. It retains the normalized one-hole state, the adiabatic phase's
separation from dynamical phase, traversal-duration independence, the actual
state-inner-product derivative, an inhabited uniform-plus-localized density
calculation with its large-loop correction condition, electromagnetic phase
matching, and the exact `q = nu e` equation.
`normalized_berry_density_and_electromagnetic_matching_realize_source_sensitive_fractional_hall_charge`
matches the exact nested charge model to the selected Hall model and retains
both source-sensitive child explanations together with that source-local
handoff. Governance explicitly rejects using two-hole exchange or the
statistical potential in this one-hole charge argument; those remain later
independent calculations.

`Framework/PlanarExchangeStatistics` is independently realized here and in
Wilczek 1982. It retains only identical planar excitations, distinct full
winding and exchange paths, the fact that two exchanges trace the full
winding, both calculated phases, their composition, and a separate
fractional-statistics interpretation.

The paper adapter grounds that exact exchange model in the paper-local theory
role `hallQuasiholeExchangeStatistics` and the world role
`selectedTwoQuasiholeConfiguration`. Its theory bridge retains the named exact
sixteen-component model and separated quasiholes. Its world bridge retains
the two-quasihole wavefunction, inside/outside loop configuration, identical
planar pair, both paths, and their winding relation. Neither bridge assumes
the established adiabatic-cycle result, phase comparison, statistics
classification, exchange route, or established exchange result.

`two_quasihole_setup_realizes_shared_selected_exchange_setup` maps the
identical planar pair, full-winding path, exchange path, and two-exchange
composition into the shared pre-output setup. Both route assembly and
grounding reuse this adapter. The shared established endpoint is output-led;
its phase and classification contracts are reconstructed from direct outputs.

The completed two-quasihole route also realizes
`DirectStructuralPlanarExchangeStatisticsExplanationAt`. Its typed
constraint retains the selected Hall system, quasihole pair, encircling and
exchange paths, both phases, and regime. The exact setup, both phase
calculations, composition, and separate statistics-classification bridge are
all required. Its distinct phenomenon retains the pair, exchange phase, and
regime; a declared fractional classification without the exchange-phase
calculation does not satisfy the explanatory constraint.

The source-sensitive adapter retains a distinct Arovas-Schrieffer-Wilczek
derivation token. Its raw relation requires the established p. 722 adiabatic
predecessor, the separated two-quasihole configuration, the p. 723
inside/outside comparison and equation-(12) encircling phase, the exchange
half-phase, and nonintegral-filling classification. It excludes Hall charge,
the nondynamical statistical-vector-potential reformulation, and the
arbitrary-flux extension.
`adiabatic_encircling_inputs_make_shared_planar_exchange_route_applicable`
constructs the common route, and
`adiabatic_encircling_inputs_realize_source_structural_planar_exchange_statistics_explanation`
executes it directly while retaining that source token. A shared countermodel
proves that the common exchange endpoint and ordinary explanation do not
recover this adiabatic provenance.

No shared anyon ontology, vector-potential representation, Chern-Simons,
plasma-screening, or topological-order framework is extracted. Wilczek's
physical flux potential and this paper's nondynamical statistical potential
remain paper-local because they play different physical roles.

The p. 723 potential route now owns
`StatisticalPotentialFormulaReadout.SourceFormulaAt`. Its
`EquationThirteenAt` retains the selected quasihole charge,
`hbar`, speed of light, circulation, encircling phase, and
`2 pi nu` equality. Its `EquationFourteenAt` uses planar
coordinate readouts to retain the two components of
`Phi0 z-hat x (r-r_b) / (2 pi |r-r_b|^2)` only away from the
source singularity; a checked theorem verifies that this vector is
transverse to the radial displacement. The separate
`FermionicFluxReplacementAt` keeps the paper's
`Phi0 (1 - 1/nu)` replacement instead of silently selecting only
the bosonic convention. `SelectedStatisticalPotentialFormulaAt`
binds the readout to the selected statistical potential, second quasihole,
quasihole charge sector, flux quantum, filling, and encircling phase before
the conventional-statistics reformulation is exported.

## Logical Cautions

- An adiabatic cycle phase does not identify electric charge without the
  electromagnetic phase-matching calculation.
- Quasihole charge and quasiparticle charge are separate routes; the latter
  is stated after a deferred analogous analysis.
- The encircling phase becomes an exchange phase only through the explicit
  factor-of-two interpretation.
- Fractional statistics does not reduce to an ordinary pair-permutation
  label when a third quasiparticle changes the path-dependent phase.
- The statistical vector potential is a reformulation with no independent
  dynamics, not a new microscopic force asserted by the paper.
- The arbitrary-flux result is presented as a suggested extension of the
  preceding argument.
- The variational wavefunction caveat is retained and is not converted into
  a proof of robustness under arbitrary many-body corrections.

## Acceptance Criteria

- `admissible_excitation_exhibits_nonvacuous_shared_charge_assignment`
  exposes an inhabited selected-excitation charge route while the adiabatic
  phase and opposite-charge calculations remain paper-local.

- Every source-mapped route ends in a substantive Lean theorem.
- Every route has exhaustive semantic realization.
- The source map fixes the exact eight-route predecessor graph, its transitive
  dependency closure, and the selected exported conclusions rather than
  treating page order as logical inheritance.
- Local adiabatic data, quasihole and quasiparticle admissibility,
  two-quasihole configuration, nonintegral filling, and local flux-tube data
  are source-mapped premise-free inputs; they are not hidden theorem
  parameters inside derived setup steps.
- Implication-shaped calculations, the statistics-classification bridge, and
  the third-particle assessment are independent hypotheses; result steps apply
  them to selected local or inherited setups.
- The nearby third quasihole is a separate source-mapped physical setup, not
  an untracked theorem parameter, and the path-scope result consumes it
  together with the conditional assessment.
- The statistical-potential setup consumes the inherited quasihole-charge
  sector, exchange phase, and fractional-statistics result.
- The statistical-potential route retains equations (13)-(14), their
  nonzero-domain conditions, the fermionic flux replacement, a transverse
  component consequence, and a countermodel rejecting a name-only potential.
- Charge and phase results occur as value-level equalities and sector
  occupancy propositions, not labels.
- Every premise-aware step reconstructs its result from the exact checked
  `ClaimsHold` map named by the source-map rule; downstream routes cannot mine
  predecessor certificates or restate inherited results as fresh hypotheses.
- `all_routes_are_semantically_realizable` constructs the complete route
  family from raw paper inputs, while
  `route_semantic_realization_is_exhaustive` remains its compatibility alias.
- The cycle-phase calculation, quasihole transport theory, and selected Hall
  quasihole are distinct, with checked theory/model/world transfer.
- The cycle-phase route exposes a named direct nonvacuity certificate delegated
  to `NonvacuousAdiabaticCyclePhaseAt` and anchored to the p. 722 adiabatic
  calculation.
- The same p. 722 route exposes the typed structural explanation independently
  of Berry's spectral route, without importing charge or exchange statistics.
- The normalized-quasihole state-inner-product derivation has its own source
  token and direct source-sensitive explanation; the common cycle-phase
  endpoint cannot reconstruct it.
- The output-led established result stores the inhabited setup and phase
  outputs; its implication-valued calculation route is reconstructed.
- `grounded_quasihole_cycle_phase_transfers_every_shared_claim` transfers
  every retained closed-cycle phase claim.
- `grounded_arovas_fractional_charge_transfers_every_shared_claim` transfers
  all thirteen retained localized-quasihole charge claims after explicit
  theory/model/world grounding.
- The phase-matching route exposes
  `NonvacuousFractionalHallQuasiholeChargeAt` at the named selected model.
- The same route exposes the typed structural explanation of the localized
  occupied fractional-charge sector without importing exchange statistics.
- The density/Berry/electromagnetic route exposes a distinct source-sensitive
  charge explanation from raw p. 722-723 inputs, without consuming an
  established cycle phase, shared charge endpoint, or later exchange result.
- The planar exchange calculation, Hall-quasihole exchange theory, and
  selected two-quasihole configuration are distinct, with checked
  theory/model/world transfer.
- The selected two-quasihole setup is required for grounding, while neither
  calculated phase, their composition, nor fractional classification is a
  grounding premise.
- The ASW adapter separately exposes
  `NonvacuousPlanarExchangeStatisticsAt` from the p. 723 two-quasihole
  encircling/exchange calculation.
- The same p. 723 route exposes the typed structural explanation independently
  of Wilczek's charge-flux route, without identifying their physical
  mechanisms.
- The p. 723 adiabatic encircling and exchange-half-phase route has a distinct
  source token; complete exchange statistics cannot reconstruct it.
- The shared sensitivity theorem proves that changing every selected system,
  pair, path, phase, regime, or retained relation family falsifies the direct
  nonvacuous exchange proposition itself, independently of exact whole-model
  equality.
- The ASW adapter restricts two-exchange composition to its selected exchange
  and transport paths and phase composition to its selected encircling and
  exchange phases; the nearby-third-quasihole limitation remains paper-local.
- `grounded_two_quasihole_exchange_transfers_every_shared_claim` transfers
  every retained winding, exchange, composition, classification, and direct
  nonvacuity claim.
- Imported density, screening, phase, and opposite-charge calculations remain
  explicit theorem hypotheses.
- The statistical-potential countermodel instantiates the full
  `StatisticalPotentialFormulaReadout`: source and probe positions, `hbar`,
  speed of light, charge, both flux conventions, filling, phase, circulation,
  and both potential components are present. Merely naming a potential cannot
  establish `SourceFormulaAt`: the noncoincident witness separately refutes
  both equation (13) and equation (14).
- The APS source is checksum-audited.
- Source, policy, build, formal-logic, and axiom audits pass.

## Non-Goals

- proving the Laughlin wavefunction integrals or screening estimates;
- proving the adiabatic theorem;
- deriving hierarchy states or general fractional quantum Hall phases;
- introducing modern braid-group, modular-tensor-category, Chern-Simons, or
  topological-order foundations;
- proving robustness of the variational state for arbitrary interactions;
- identifying the statistical vector potential with an independently
  dynamical gauge field.
