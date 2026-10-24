# Charge Assignments and Sectors

`PhysicsLogic/Framework/Charge.lean` is the first shared technical-framework
component. It was extracted only after two independent primary-paper
formalizations required the same distinction between a physical carrier and
the charge sector assigned to it.

## Primary-paper demand

- Witten 1982, section 8: the true-invariant Cartan-pair tower
  `U^p |Omega>` has the discrete chiral-charge sequence
  `0, 2, ..., 2N-2`. The carrier is a tower level; the charge is its chiral
  charge.
- Seiberg and Witten 1994, sections 4 and 6: BPS states carry integer
  electromagnetic charges `(n_m,n_e)`, with the monopole and dyon occupying
  distinct sectors. The carrier is a physical BPS state; the charge is an
  electromagnetic charge vector.
- Maldacena 1997, section 2: a positive three-dimensional D3 stack carries
  integer self-dual five-form flux equal to its brane count. The carrier is
  the stack; the charge is its quantized flux.
- Laughlin 1983: admissible quasihole and qualified quasielectron excitations
  carry fractional electric-charge magnitudes fixed by paper-local
  calculations.
- Generalized Global Symmetries 2014: genuine Maxwell line operators carry
  explicit integer electric-magnetic charge pairs.
- Arovas, Schrieffer, and Wilczek 1984: localized Hall excitations carry the
  fractional charge magnitudes used in the adiabatic-statistics calculation.
- Haldane 1983: the selected hierarchy hole carries its paper-local
  fractional electric-charge magnitude.
- Polchinski 1995: an admissible D-brane source carries paper-local
  Ramond-Ramond charge data whose potential rank is fixed by its
  worldvolume dimension.

The source dossiers remain
`docs/targets/witten-index-1982.md`,
`docs/targets/seiberg-witten-1994.md`,
`docs/targets/maldacena-1997.md`,
`docs/targets/laughlin-1983.md`, and
`docs/targets/generalized-global-symmetries-2014.md`,
`docs/targets/arovas-schrieffer-wilczek-1984.md`,
`docs/targets/haldane-1983.md`, and
`docs/targets/polchinski-dbranes-1995.md`.

## Scope

The shared context contains only:

- the paper-selected charge map, carrier, and regime for one exact route;
- regime-scoped admissibility of a carrier;
- regime-scoped assignment of a charge to a carrier;
- propositions for existence and uniqueness of an assigned charge;
- a proof-free `ChargeModel` retaining the selected carrier, regime,
  candidate charge map, admissibility predicate, and assignment relation;
- `selectedModel`, retaining the context-owned map, carrier, regime,
  admissibility predicate, and charge relation without a proof field;
- `SelectedChargeSemanticsAt`, requiring equality with that unique
  context-owned model;
- `SelectedChargeAssignmentSetupAt`, requiring exact selected semantics and
  admissibility of the selected carrier before theory/world grounding;
- `FunctionalAssignmentRouteApplicableAt`, which additionally checks that the
  selected map realizes the retained relation and that the selected carrier
  is admissible;
- `NonvacuousFunctionalChargeAssignmentAt`, the direct model-level output:
  exact graph realization, occupancy of the map-selected sector, and
  existence and uniqueness of the selected charge;
- `EstablishedFunctionalChargeAssignmentAt`, the output-led endpoint given by
  exact selected semantics plus that direct nonvacuous assignment;
- `FunctionalAssignmentApplicableAt`, requiring both a functional realization
  of the relational charge data and admissibility of the selected carrier;
- distinct mathematical assignment-model, paper-local theory, and
  paper-local physical-world roles inherited from
  `Philosophy/TheoryModel.lean`;
- a paper-local `ChargeInterpretation` specifying model use, representation,
  theory-level charge, and physical charge semantics;
- numerical model entailment only for an admissible selected carrier, together
  with equality to the paper-local map value;
- `theory_model_inputs_establish_grounding`, which constructs all numerical
  and assignment-claim transfer bridges from the exact admissible selected
  setup and explicit conditional semantic inputs, without a
  functional-realization, occupancy, uniqueness, or established result;
- `TheoryModelGroundedFunctionalChargeAssignmentAt`, retaining the output-led
  assignment together with theory transfer and world-soundness bridges;
- distinct `MathematicalChargeQuantity` and `PhysicalChargeQuantity` roles,
  preventing a mathematical assignment from becoming physical possession by
  definitional equality;
- `toQuantityRepresentationContext`, anchored to one selected model and
  represented world, whose assignment relation is the retained charge graph
  and whose physical-value relation is the paper-local
  `physicalCarriesCharge` predicate;
- checked bridges from a grounded assignment to an assigned represented
  value, faithful quantity representation, and an established represented
  physical charge value;
- seven exhaustive `ChargeAssignmentClaim` cases, including the exact
  selected-semantics certificate;
- same-sector and distinct-sector relations;
- checked consequences of uniqueness, including exact equivalences between
  same sectors and equal occupied charges, and between distinct sectors and
  unequal occupied charges;
- proof-free `FunctionalChargeAssignmentConstraint`,
  `FunctionalChargeAssignmentDerivationConstraint`, and
  `FunctionalChargeAssignmentPhenomenon` records, separating the selected
  model, typed paper derivation, and situated carrier-regime-charge
  phenomenon;
- `DirectStructuralFunctionalChargeAssignmentExplanationAt`, whose constraint
  is satisfied only by the raw exact-map route and whose phenomenon is the
  direct nonvacuous selected assignment;
- `DirectSourceStructuralFunctionalChargeAssignmentExplanationAt`, which
  additionally retains a realized typed paper-local derivation relation
  without treating provenance as part of the completed assignment endpoint.

## Structural explanation and provenance

The ordinary explanation theorem
`applicable_route_realizes_structural_functional_charge_assignment_explanation`
starts from `FunctionalAssignmentRouteApplicableAt`, not from an already
established assignment. Its necessitating constraint is the exact selected
model together with graph realization and selected-carrier admissibility; its
distinct phenomenon is the situated selected carrier, regime, and map value
with direct functional realization, occupied sector, existence, and
uniqueness. The theorem therefore says that the retained route explains this
assignment shape, not that any numerical charge label explains itself.

The source-sensitive theorem
`source_derivation_and_applicable_route_realize_source_structural_functional_charge_assignment_explanation`
requires a typed derivation token and an independent proposition-valued
`derivationObtains` relation in addition to the same raw route. The resulting
explanation exposes that source relation, forgets to the ordinary
explanation, and entails the established assignment only afterward. A finite
countermodel keeps route applicability, the established assignment, and the
ordinary explanation true while making the source relation false. Thus a
shared charge endpoint cannot invent paper provenance.

Five current clients expose this stronger adapter across three domains:
Witten 1982 retains Cartan-pair powers and the `SU(N)` charge sequence;
Laughlin 1983 retains either plasma screening or orbital state counting;
Arovas-Schrieffer-Wilczek 1984 retains normalized-density Berry phase and
electromagnetic loop matching; Maldacena 1997 retains the charged D3 solution
and quantized five-form flux; and Polchinski 1995 retains boundary-state,
annulus, and minimal-Dirac-pairing inputs. Seiberg-Witten 1994, Haldane 1983,
and Generalized Global Symmetries 2014 remain valid charge-assignment and
grounding clients, but this milestone does not claim source-sensitive charge
explanations for them.

It deliberately does not assert that every admissible carrier has a charge,
that charge assignments are unique, or that equal charges identify physical
objects. Unequal assigned charges also do not establish sector distinction
unless the assignments are unique. The countermodels in the Lean module
certify these non-implications.

The shared theorem
`applicable_functional_assignment_establishes_unique_sector_occupancy`
derives existence and uniqueness of one occupied sector from applicability.
It does not determine which charge labels that sector. Each paper still uses
its own calculation to identify `2p`, `(n_m,n_e)`, or the D3 rank. A
countermodel shows that applicability cannot establish an arbitrarily
requested charge value, while another shows that one locally well-defined
carrier does not make the entire relational context globally functional.
The technical exact-map theorem does not construct physical grounding. Each
paper delegates to `theory_model_inputs_establish_grounding` under its own
`ChargeInterpretation`; only the shared combination theorem later joins that
output-independent grounding to an established assignment. Exact model
selection alone is insufficient: the grounding setup also requires the
selected carrier's paper-local admissibility. Admissibility is likewise a
condition of numerical model entailment, so a total mathematical map may
return a value outside the physical carrier domain without thereby making a
charge claim. The grounded result shows that the map-selected charge follows
at theory and world levels once the technical route supplies admissibility.
Countermodels separate the two directions: a complete exact-map assignment
may lack grounding, while exact admissible setup and complete conditional
grounding can hold for a relational context that has neither a global
functional-assignment route nor the direct output. Other countermodels reject
a wrong map and show that bare physical charge truth does not reconstruct the
route. A further countermodel retains an exact inhabited mathematical charge
assignment and its represented value while making physical possession false;
the resulting representation is therefore not faithful. This blocks the
library from identifying a successful mathematical charge calculation with a
physical charge fact.

Laughlin 1983, Witten 1982, and Polchinski 1995 expose named adapters to the
faithful-representation conclusion. They exercise the same bridge for a
fractional Hall excitation, a supersymmetric Yang-Mills chiral tower level,
and a D-brane Ramond-Ramond source. The generic result does not add an
operational measurement claim, intrinsic carrier identity, charge
completeness, or a common physical origin for those charges.

Every active client now selects the paper-local charge map, carrier, and
regime in its context, constructs the context's named `selectedModel`, and
proves its exact selected-semantics certificate and paper-local admissibility
before grounding is available: `chiralChargeModel`, `bpsChargeModel`,
`fiveFormChargeModel`, `excitationChargeModel`, `lineChargeModel`,
`holeChargeModel`, and `rrChargeModel` in their respective paper namespaces.
Contexts are parameterized when one paper uses several carriers or regimes;
Haldane's context instead owns its single selected hierarchy hole and parent
regime directly. The fractional Hall quasihole component composes the same API
through its nested `selectedChargeModel`; the established nested assignment
therefore certifies equality with the charge context's exact model rather than
bypassing it. Its composition audit separately mutates the nested selected
map, carrier, and regime and proves that each change invalidates the outer
fractional-charge model's exact semantics.

Each of the eight established paper endpoints now constructs functional
realization, selected-sector occupancy, and charge uniqueness directly from
its own admissibility premise; none closes the endpoint by invoking the
generic route-to-result theorem. The route remains available as a derived
view of the direct output.

The finite sensitivity audit is now both extensional and physical. Its
index-sensitive model has one admissible carrier-regime pair and a charge
relation equal to the graph of a nonconstant map. It realizes an actual
occupied sector. Changing the carrier or regime removes admissibility,
changing the map breaks graph realization, changing admissibility removes the
selected carrier, and changing the relation destroys functionality. Thus all
three selected data fields and both relation families alter the direct
nonvacuous output, in addition to invalidating exact model equality.

Each of the eight paper clients derives a named
`NonvacuousFunctionalChargeAssignmentAt` theorem from its already established
paper-local assignment. These adapters do not calculate `2p`,
`(n_m,n_e)`, D3 flux, RR normalization, or fractional electric charge; those
outputs remain in the corresponding paper routes.
