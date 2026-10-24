# Generalized Global Symmetries 2014

## Source

- Davide Gaiotto, Anton Kapustin, Nathan Seiberg, and Brian Willett,
  *Generalized Global Symmetries*.
- arXiv:1412.5148v1, submitted December 16, 2014.
- Original TeX: `https://arxiv.org/e-print/1412.5148v1`.
- Stable v1 PDF: `https://arxiv.org/pdf/1412.5148v1`.

## Local Archive

- `references/generalized-global-symmetries-2014/generalized-global-symmetries-2014-v1.tar.gz`:
  original v1 source bundle, SHA-256
  `646a841e49815668329b08a7dc8d2eff20b71f025ce3ea84dc1c9d74fb32ca8f`.
- `references/generalized-global-symmetries-2014/source-v1/generalized_global_symmetries.tex`:
  unpacked author TeX.
- `references/generalized-global-symmetries-2014/generalized-global-symmetries-2014-v1.pdf`:
  77-page v1 PDF, SHA-256
  `978925b551617d76b62d23c6a8c9c344853e39bba5d5aec0646b72cda6b316b1`.

## Why This Benchmark

This paper tests whether PhysicsLogic can formalize a new physical concept
rather than merely label examples of it. The defining properties of a
higher-form symmetry must participate in deductions:

- codimension-`q+1` topological defects obey a group fusion law;
- positive form degree supplies a continuous deformation exchanging the
  time-ordered defects, and only then does equality of ordered products force
  the faithfully represented symmetry group to be Abelian;
- linking controls the action on `q`-dimensional charged operators;
- a Ward identity and nontrivial charge force a compact-spacetime amplitude
  to vanish;
- Maxwell equations and the Bianchi identity close two distinct currents;
- background coupling exposes a mixed electric-magnetic anomaly;
- Coulomb loop laws diagnose spontaneous one-form symmetry breaking;
- the current-photon matrix element identifies the photon as a Goldstone
  mode;
- the generalized Coleman-Mermin-Wagner argument separates continuous and
  discrete dimension thresholds and uses infrared suppression to forbid
  breaking of a charged higher-form order parameter.

`SourceMap.lean` now records six routes, forty claims, and forty sourced
steps. Twenty-eight setup, calculation, bridge, and criterion contracts are
premise-free source hypotheses. The twelve dependent
steps reopen their exact `ClaimsHold` maps before applying a paper-local
composition theorem; route certificates establish predecessor availability
but are not used to extract semantic witnesses.

## Scope

### Higher-Form Kinematics

1. represent a `q`-form symmetry by topological defects supported in
   codimension `q+1`;
2. require their fusion to reproduce the group multiplication;
3. require faithful defect labels;
4. represent charged operators as `q`-dimensional objects;
5. retain the linking-sphere action of equations (3.3)-(3.4);
   require its phases to obey the identity and multiplication laws of a group
   representation;
6. require an explicit continuous deformation witness for each positive-form
   defect pair before using equality of the two ordered products to derive
   that all symmetry labels commute;
7. derive the support dimension and linking action together for every linked
   charged operator.

### Selection Rule

1. choose a charged loop wrapping a homologically nontrivial cycle in compact
   spacetime;
2. retain the one-form Ward identity as the exact output of the functional
   integral change of variables;
3. require that the loop's symmetry phase is nontrivial;
4. prove algebraically that its expectation value vanishes.

### Pure Maxwell One-Form Symmetries

1. represent the electric current as `j_e = (2/g^2) *F`;
2. represent the magnetic current as `j_m = F/(2 pi)`;
3. use the equation of motion `d*F=0` and Bianchi identity `dF=0`;
4. retain linearity of the exterior derivative as an imported mathematical
   result;
5. prove that both currents are closed;
6. assign the currents respectively to the electric and magnetic sectors;
7. use the current-to-symmetry principle to conclude that both continuous
   one-form global symmetries exist.

### Mixed Anomaly

1. couple a generic magnetic background two-form field and separately select
   the generic background used to witness the anomaly;
2. retain the field equation `d j_e=J=dB_m` and nonzero generic curvature;
3. define conservation as the equation `d j_e=0` and derive its failure by
   checked equality reasoning;
4. retain the paper's statement that the proposed improved current is not a
   globally well-defined two-form;
5. use the anomaly criterion to derive a mixed electric-magnetic 't Hooft
   anomaly and the impossibility of gauging both symmetries.

### Spontaneous Breaking

1. represent line-operator charge as an explicit electric/magnetic integer
   pair;
2. identify the unit Wilson loop as a genuine one-dimensional electric line
   with holonomy `exp(i integral A)`;
3. identify the unit 't Hooft loop as a genuine one-dimensional magnetic line
   inserting one `2 pi` flux quantum;
4. use the line-charge principle to derive that the Wilson and 't Hooft loops
   are charged under the electric and magnetic one-form symmetries;
5. realize their explicit electric-magnetic charge pairs through the shared
   relational charge framework, proving well-defined charge and occupancy of
   the unit electric and unit magnetic sectors;
6. retain their explicit four-dimensional Coulomb behavior:
   `V(r)=kappa/r`, renormalized expectation `exp(-V(r))`, and a large-distance
   limit equal to the nonzero value `1`;
7. use the genuine-loop law criterion to derive spontaneous breaking of both
   one-form symmetries;
8. retain the componentwise current-photon matrix elements
   `(zeta_mu p_nu-zeta_nu p_mu) exp(i p.x)` of equation (5.1) and the
   masslessness of the represented photon;
9. conclude that the same massless photon is a Goldstone mode for both
   broken symmetries and realize both conclusions through the shared
   spectrum-scoped broken-symmetry framework, first constructing named
   electric and magnetic applicability routes and then directly exhibiting
   each broken phase with its in-spectrum photon in the established result;
10. ground each spectral calculation separately in the electric or magnetic
    two-form current selected for that sector and in the represented physical
    photon spectrum, using the loop diagnosis for the broken-phase setup but
    not current assignment or photon membership as a grounding premise;
11. certify for each sector that the proof-free model retains the paper's
    exact symmetry, phase-state, action, massless-photon, and
    spectrum-membership relations.
12. certify all six shared spectrum claims and their theory/world transfer for
    both electric and magnetic sectors.
13. construct distinct context-owned electric and magnetic selected models;
    neither candidate calculation may choose its sector from its own fields,
    while the common photon remains a calculation-produced Goldstone witness.
14. exhibit, in each sector, two distinct symmetry-related vacuum
    representatives in the Coulomb phase together with the concrete massless
    photon in the physical spectrum.

### Generalized Coleman-Mermin-Wagner No-Order Route

1. retain the two source-stated dimension thresholds: a continuous `q`-form
   symmetry is unbroken for `d-q < 3`, while a discrete `q`-form symmetry is
   unbroken for `d-q < 2`;
2. select an order parameter genuinely charged under the represented
   higher-form symmetry;
3. retain the low-dimensional infrared potential as an imported asymptotic
   calculation and require `V(r) -> infinity` at large separation;
4. retain the source's renormalized loop relation
   `expectation(r) = exp(-V(r))` for positive separation;
5. prove in Lean that the divergent potential forces the charged expectation
   to tend to zero;
6. apply the independent physical bridge from a suppressed charged order
   parameter, within the dimension scope, to an unbroken symmetry;
7. keep other ordering channels logically independent, matching the
   Coleman-Mermin-Wagner scope limitation.
8. realize the narrow shared `Framework.InfraredOrderSuppression` component
   with the actual large-separation filter, renormalized loop expectation,
   chargedness, suppression calculation, and physical no-breaking bridge,
   while leaving form degree, Coulomb potential, and the exponential law
   paper-local.
9. retain a source-sensitive structural-explanation token containing the
   dimension scope, chargedness, divergent Coulomb potential, exponential
   expectation law, and Ward/selection bridge; the shared unbroken endpoint
   does not reconstruct that derivation.

## Logical Cautions

- The formalization does not define a higher-form symmetry as an enum label.
  Topological support, fusion, faithfulness, charged support, and linking are
  separate semantic relations.
- Abelianity is derived from defect exchange and faithful labels. It is not
  stored as part of the definition.
- Equality of ordered defect products does not itself supply the continuous
  deformation that the paper uses to exchange the `t+epsilon` and
  `t-epsilon` operators. The deformation witness remains a separate
  proposition in the positive-form exchange atom.
- Current closure is derived from the displayed current formulas, field
  equations, and linearity. It is not supplied as a structure proof field.
- In a magnetic background, electric-current conservation is the literal
  equation `d j_e=0`; the obstruction follows from
  `d j_e=J=dB_m != 0`, not from an opaque conservation predicate.
- The Ward identity, Maxwell equations, current-to-symmetry principle,
  anomaly criterion, loop-law criterion, and Goldstone principle are explicit
  theorem hypotheses. Source citations do not make them Lean axioms.
- The Ward identity is conditional on the compact charged-loop setup. A
  compile-checked countermodel shows that compactness and nontrivial charge
  without the Ward identity do not force the expectation value to vanish.
- The linking-action phases form a group representation; they are not
  unrelated labels assigned independently to each symmetry element.
- A mixed anomaly is distinct from either symmetry's existence. It is derived
  only after background coupling obstructs the other current, a selected
  background is explicitly known to be generic, and no well-defined
  improvement is available.
- This mixed-background route remains paper-local. It does not populate the
  exact shared current-anomaly context, and one paper does not earn a generic
  active mixed-anomaly paradigm.
- Spontaneous breaking is distinct from the existence of a symmetry. The
  explicit Coulomb potential, loop expectation, and nonzero large-loop limit
  are used as the paper's order-parameter diagnostic.
- The generalized Coleman-Mermin-Wagner branch is distinct from the
  four-dimensional Coulomb breaking branch. It requires the correct
  continuous/discrete threshold, an actually charged order parameter,
  divergent infrared potential, and the exponential expectation law before
  concluding an unbroken symmetry. A low dimension does not manufacture
  infrared divergence, and infrared divergence without the expectation law
  does not suppress an unrelated observable.
- Vanishing of the selected charged order parameter does not exclude another
  ordering channel or an unrelated phase transition.
- Wilson and 't Hooft loops are not bare distinguished values. Their line
  dimension, genuineness, electric/magnetic charge, Wilson holonomy, and
  magnetic-flux insertion are represented before their symmetry charges are
  derived.
- The anomaly and spontaneous-breaking routes inherit the certified Maxwell
  symmetry and current assignments through their declared route dependency.
  Their coverage proofs reopen those inherited claims from the exact premise
  map; they do not extract witnesses from the route certificate or accept
  duplicate copies as theorem parameters.
- The Goldstone conclusion applies to a represented zero-mass photon; the
  word `photon` alone is not used to supply masslessness. Its coupling to each
  current has the antisymmetric polarization-momentum tensor structure and
  plane-wave factor of equation (5.1).
- This target does not claim exhaustive coverage of all 77 pages. It covers
  the paper's foundational definition and its linked selection-rule,
  Maxwell-anomaly, and Goldstone routes. Later targets can add discrete
  gauging, `S`/`T` operations, SPT phases, and domain-wall anomaly matching.

## Non-Goals

- formalizing differential forms, integration, homology, or linking numbers
  from mathematical foundations;
- deriving Maxwell's equations from an action;
- proving the Noether theorem for higher-form currents;
- evaluating Wilson or 't Hooft loop expectation values;
- constructing gauge connections, holonomy, or magnetic-flux integrals from
  differential geometry;
- deriving the background-field anomaly polynomial;
- proving the generalized Goldstone theorem;
- covering every non-Abelian, discrete-gauge, six-dimensional, SPT, or
  domain-wall example in the paper.

The exact logical outputs needed from these calculations and principles occur
as explicit hypotheses in the checked Lean theorems.

## Acceptance Criteria

- `genuine_line_exhibits_nonvacuous_shared_charge_assignment` exposes an
  inhabited charge route for a selected genuine line without assuming
  one-form symmetry breaking or its long-distance law.

- all six routes terminate in substantive Lean theorems;
- every source-map atom has a paper-local semantic interpretation;
- every source contract is premise-free and every dependent route step
  consumes exactly its declared semantic inputs;
- the generic magnetic background needed for the anomaly witness is a
  source-map atom rather than a hidden theorem argument;
- positive-form Abelianity consumes an existential continuous-deformation
  witness for each defect pair, and a finite countermodel blocks commuting
  ordered products from supplying that witness;
- the unit Wilson and 't Hooft lines have explicit electromagnetic charge and
  operator data, and those charges are used to derive their order-parameter
  roles;
- both unit lines realize the shared `ChargeAssignmentContext` through the
  exact loop-charge map; genuineness establishes a retained assignment result,
  while a separate Maxwell `ChargeInterpretation` and
  `line_charge_model_inputs_establish_theory_model_grounding` establish
  conditional theory/model/world meaning from the line's one-dimensional
  support and genuineness, without functional realization, route
  applicability, or an established assignment. Their output-led established
  assignments construct well-defined charges and
  declared-sector occupancy follow only after combination with the technical
  route; the adapter also exhaustively
  realizes and transfers all seven shared technical assignment claims from
  the named exact `lineChargeModel`. Each `lineChargeContext loop` owns the
  selected genuine line, the complete electric-magnetic charge map, and the
  unit regime, so the Wilson and 't Hooft models cannot select one another;
- the loop-law inference requires genuine line operators;
- the generalized Coleman-Mermin-Wagner route has explicit
  continuous-`d-q<3` and discrete-`d-q<2` scopes, proves suppression from
  the divergent potential and `exp(-V)` law, and uses a separate unbroken
  bridge; checked countermodels block low dimension from supplying
  divergence, divergence from supplying suppression without the loop law,
  and absence of the selected order from excluding other order;
- the final Goldstone conclusion includes photon masslessness;
- the electric and magnetic photon conclusions each realize
  `EstablishedGoldstoneSpectrumAt` in a declared physical photon spectrum;
- each output-led photon conclusion directly retains the selected broken
  one-form phase and the concrete massless photon in the physical spectrum;
  its `GoldstoneSpectrumRouteApplicableAt` and current-matrix-element bridge
  are reconstructible from that output;
- each sector has a checked
  `broken_symmetry_spectrum_model_retains_paper_selected_data` theorem for its
  complete nine-component semantics: selected one-form sector, Coulomb phase,
  photon spectrum, and all six shared relation families;
- each sector has a checked theory/model/world grounding, with the selected
  current as theory use and the physical photon spectrum as represented world;
  the loop-order-parameter diagnosis supplies the broken-phase setup, while
  current assignment, photon membership, and the current-photon calculation
  remain premises of the independent technical route;
- paired exhaustive and grounded-transfer certificates cover every shared
  spectrum claim in both sectors;
- `pure_maxwell_photon_spectra_exhibit_nonvacuous_broken_phases_and_modes`
  exhibits distinct vacuum representatives and the in-spectrum massless
  photon separately for the electric and magnetic one-form symmetries;
- `pure_maxwell_inputs_realize_structural_goldstone_spectrum_explanation`
  realizes the typed structural explanation for either selected one-form
  sector while retaining loop-law phase classification, mixed anomalies,
  compactification, and matter-induced explicit breaking locally;
- `pure_maxwell_inputs_realize_source_structural_goldstone_spectrum_explanation`
  additionally retains the selected higher-form current matrix-element
  derivation as source provenance;
- the shared grounding transfers no gauge-field mass, mode conversion, or
  finite-frequency claim;
- the Coulomb and current-photon inputs are equations, not enum or opaque
  relation labels;
- both descendant Maxwell routes consume a certified current-construction
  route rather than repeating its outputs as independent hypotheses;
- no conclusion is stored as a proof field;
- the active lane contains no `sorry`, `admit`, or custom `axiom`;
- the major theorems have only Lean foundational axioms in `#print axioms`.
