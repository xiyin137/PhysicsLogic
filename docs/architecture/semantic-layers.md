# Semantic Layers for PhysicsLogic

## Purpose

PhysicsLogic should distinguish three kinds of semantic commitment:

1. philosophy and paradigm;
2. technical physics framework;
3. mathematical realization.

Paper provenance and argument order form a separate, orthogonal application
layer. They record where claims occur and how a paper uses them, but they do
not replace any of the three semantic layers.

The dependency direction is:

```text
interpretive foundations
        ↓
technical physical framework
        ↓
mathematical realization obligations
```

A paper formalization selects or states the required commitments at each
layer and proves its conclusions from them.

This is a semantic dependency, not a claim that philosophical principles
mathematically prove a physical theory, or that a mathematical model by itself
fixes its physical interpretation.

## Layer 1: Interpretive Foundations

This layer formalizes the commitments that determine what counts as a physical
description and which forms of inference are legitimate.

Candidate concepts include:

- identity or equivalence of physical theories and descriptions;
- observability and operational meaning;
- locality, causality, and separability commitments;
- symmetry as physical action versus descriptive redundancy;
- exact, effective, emergent, dual, and approximate descriptions;
- criteria for transporting conclusions between regimes;
- the role of idealization, limiting procedures, and universality;
- explanatory principles such as anomaly matching, adiabatic continuity,
  decoupling, and the dual-superconductor interpretation;
- epistemic distinctions among derivation, conjecture, controlled
  approximation, imported calculation, expectation, and interpretation.

These concepts must be represented by typed data, Prop-valued relations, and
theorems. A philosophical label or prose field is not sufficient.

For example, a duality should not be merely a tag. Its interpretive layer may
state which two descriptions are claimed to describe the same physical
system, in which regimes, and which observables or state spaces are identified.

## Layer 2: Technical Physical Framework

This is the present center of gravity of the active PhysicsLogic library.

It contains paper-local physical objects and principles such as:

- theories, systems, states, vacua, particles, defects, and regimes;
- observables, charges, symmetries, anomalies, and order parameters;
- Hamiltonians, actions, amplitudes, indices, effective descriptions, and RG
  flows;
- supersymmetry breaking, confinement, condensation, locality, unitarity,
  decoupling, and duality;
- deformations, approximations, limiting procedures, and matching rules.

The technical layer depends on interpretive commitments whenever a physical
inference is not fixed by mathematical structure alone. Examples include:

- identifying two local descriptions as descriptions of one theory;
- treating a nonzero index as evidence about infinite-volume dynamics;
- interpreting a magnetic condensate as confinement of electric charge;
- regarding a boundary generating functional as the same observable
  information as a bulk partition function.

Physical vocabulary remains paper-local until two independent papers require
the same semantic concept and inference pattern.

## Layer 3: Mathematical Realization

This layer supplies mathematical structures and exact calculation outputs
used by the technical framework:

- groups, representations, manifolds, bundles, operators, and spectra;
- differential equations, integrals, asymptotic expansions, and limits;
- homotopy, degree, flux, index, entropy, and positivity calculations;
- algebraic identities, matrix calculations, inequalities, and counting.

PhysicsLogic does not need to prove all of this mathematics locally. A
technical calculation may remain an explicit named proposition or theorem
parameter. What must be formalized is its exact logical output and the
physical quantity to which that output is attached.

A mathematical equality does not automatically establish physical
interpretation. Separate bridge propositions must connect mathematical data
to physical objects. Equality of charge vectors, for example, is not by
itself identity of particle sectors.

## Orthogonal Paper Layer

Each paper reconstruction composes the semantic layers and records:

- primary-source anchors;
- paper order;
- alternative and dependent logical routes;
- exact theorem hypotheses;
- epistemic qualifiers;
- checked conclusions.

`SourceMap.lean` remains auxiliary provenance. The primary paper file defines
the semantic objects, predicates, bridge principles, and substantive
theorems. `Coverage.lean` proves that every source route is realized by those
semantics.

## Lean Interface Discipline

The layers should communicate through explicit propositions rather than
proof-carrying registries.

Typical interfaces have shapes such as:

```lean
def SamePhysicalTheory
    (paradigm : ParadigmVocabulary)
    (left right : paradigm.Description) : Prop

def ValidInRegime
    (framework : TechnicalVocabulary)
    (description : framework.Description)
    (regime : framework.Regime) : Prop

def RepresentsPhysicalQuantity
    (framework : TechnicalVocabulary)
    (mathematicalObject : MathematicalObject)
    (quantity : framework.Quantity) : Prop

def CalculationOutput
    (framework : TechnicalVocabulary)
    (input : framework.CalculationInput) : Prop
```

Vocabulary structures may contain types, data, functions, and Prop-valued
predicates. They must not contain proof fields that simply assert unresolved
physics or desired conclusions.

Bridge principles remain named `Prop` definitions and explicit theorem
parameters. Downstream theorems must consume them visibly.

## Examples

### Witten Index

- interpretive layer: admissible deformation, boundary-condition transport,
  and the distinction between a finite-volume theorem and an
  infinite-volume expectation;
- technical layer: supersymmetric regimes, index realization, positive-energy
  cancellation, zero-energy states, and supersymmetry breaking;
- mathematical layer: zero-mode spectrum, invariant-state counting, sector
  sums, and integer index calculations.

### Seiberg-Witten Theory

- interpretive layer: local descriptions of one theory, mutual nonlocality,
  and the dual-superconductor inference;
- technical layer: BPS particle sectors, electric-magnetic charges, local
  magnetic variables, monopole condensation, mass gap, and confinement;
- mathematical layer: period integrals, elliptic curves, monodromy matrices,
  Dirac pairing, Higgs winding, and flux calculations.

### Holography

- interpretive layer: the proposal that boundary and bulk descriptions encode
  the same quantum theory;
- technical layer: boundary sources, bulk fields, Hilbert-space
  identification, saddle regimes, and operator/field correspondence;
- mathematical layer: bulk equations, on-shell actions, scalar spectra,
  mass-dimension equations, and functional derivatives.

## Development Plan

1. Keep the active paper-first files compiling; do not migrate them wholesale.
2. Place demonstrated cross-paper technical reuse under
   `PhysicsLogic/Framework/`; the first accepted component is the
   charge-assignment and charge-sector interface independently realized by
   Witten 1982 and the active Seiberg-Witten 1994 benchmark.
   The policy audit requires every module placed there to remain imported by
   the framework root and to retain at least two inspectable independent
   paper-local realizations. Its exact import manifest also prevents a module
   from claiming a philosophy or paradigm dependency that its semantics do
   not use.
3. Use the active papers and the balanced benchmark slate in
   `balanced-paper-benchmarks.md` to identify repeated interpretive bridge
   concepts. Archived paper formalizations may provide comparison cases but
   do not define the active architecture.
   The completed first-pass comparison and its rejected abstractions are
   recorded in `technical-framework-reuse-audit.md`.
4. Add a shared interpretive definition only after two independent papers
   need the same semantics and inference rule.
5. Keep technical vocabularies paper-local until the same reuse threshold is
   met.
6. Treat mathematical libraries as realizations of explicit technical
   interfaces, not as the definition of the physical concepts themselves.
7. Add policy checks requiring every cross-layer bridge used by a route to be
   an explicit named proposition and theorem parameter.
8. Use layer annotations only for auditing. A layer tag without semantic
   definitions and checked deductions is not a formalization.

## Architectural Caution

The layers are not a universal foundational hierarchy fixed in advance.
Papers often force revisions upward: a technical duality can change the
appropriate notion of theory identity, and a mathematical obstruction can
invalidate an interpretive principle. Development should therefore permit
feedback while preserving explicit Lean dependencies.

The philosophy and paradigm layer is not derived from paper benchmarks alone.
It requires a broad philosophy-of-physics source program, competing formal
definitions, implication and countermodel tests, and validation across
multiple technical domains. Papers remain applications and stress tests.

The comprehensive development plan is in
`docs/architecture/philosophy-paradigm-roadmap.md`.
