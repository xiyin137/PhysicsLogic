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
- positive form degree lets parallel defects pass each other, forcing the
  faithfully represented symmetry group to be Abelian;
- linking controls the action on `q`-dimensional charged operators;
- a Ward identity and nontrivial charge force a compact-spacetime amplitude
  to vanish;
- Maxwell equations and the Bianchi identity close two distinct currents;
- background coupling exposes a mixed electric-magnetic anomaly;
- Coulomb loop laws diagnose spontaneous one-form symmetry breaking;
- the current-photon matrix element identifies the photon as a Goldstone
  mode.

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
6. use the topological exchange of positive-form defects to derive that all
   symmetry labels commute;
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

1. couple a generic magnetic background two-form field;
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
5. retain their explicit four-dimensional Coulomb behavior:
   `V(r)=kappa/r`, renormalized expectation `exp(-V(r))`, and a large-distance
   limit equal to the nonzero value `1`;
6. use the genuine-loop law criterion to derive spontaneous breaking of both
   one-form symmetries;
7. retain the componentwise current-photon matrix elements
   `(zeta_mu p_nu-zeta_nu p_mu) exp(i p.x)` of equation (5.1) and the
   masslessness of the represented photon;
8. conclude that the same massless photon is a Goldstone mode for both
   broken symmetries.

## Logical Cautions

- The formalization does not define a higher-form symmetry as an enum label.
  Topological support, fusion, faithfulness, charged support, and linking are
  separate semantic relations.
- Abelianity is derived from defect exchange and faithful labels. It is not
  stored as part of the definition.
- Current closure is derived from the displayed current formulas, field
  equations, and linearity. It is not supplied as a structure proof field.
- In a magnetic background, electric-current conservation is the literal
  equation `d j_e=0`; the obstruction follows from
  `d j_e=J=dB_m != 0`, not from an opaque conservation predicate.
- The Ward identity, Maxwell equations, current-to-symmetry principle,
  anomaly criterion, loop-law criterion, and Goldstone principle are explicit
  theorem hypotheses. Source citations do not make them Lean axioms.
- The linking-action phases form a group representation; they are not
  unrelated labels assigned independently to each symmetry element.
- A mixed anomaly is distinct from either symmetry's existence. It is derived
  only after background coupling obstructs the other current and no
  well-defined improvement is available.
- Spontaneous breaking is distinct from the existence of a symmetry. The
  explicit Coulomb potential, loop expectation, and nonzero large-loop limit
  are used as the paper's order-parameter diagnostic.
- Wilson and 't Hooft loops are not bare distinguished values. Their line
  dimension, genuineness, electric/magnetic charge, Wilson holonomy, and
  magnetic-flux insertion are represented before their symmetry charges are
  derived.
- The anomaly and spontaneous-breaking routes inherit the certified Maxwell
  symmetry and current assignments from the current-construction route. They
  do not accept duplicate copies of those propositions as theorem parameters.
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

- all five routes terminate in substantive Lean theorems;
- every source-map atom has a paper-local semantic interpretation;
- every route step is premise-sensitive and compile checked;
- the unit Wilson and 't Hooft lines have explicit electromagnetic charge and
  operator data, and those charges are used to derive their order-parameter
  roles;
- the loop-law inference requires genuine line operators;
- the final Goldstone conclusion includes photon masslessness;
- the Coulomb and current-photon inputs are equations, not enum or opaque
  relation labels;
- both descendant Maxwell routes consume a certified current-construction
  route rather than repeating its outputs as independent hypotheses;
- no conclusion is stored as a proof field;
- the active lane contains no `sorry`, `admit`, or custom `axiom`;
- the major theorems have only Lean foundational axioms in `#print axioms`.
