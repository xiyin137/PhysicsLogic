# PhysicsLogic Agent Guidelines

## Mission

PhysicsLogic parses the logic of theoretical-physics papers into Lean.

The current goal is not to prove the papers' technical mathematics or rebuild
their foundations. It is to formalize their underlying logic as:

- paper-local Lean data for physical objects and regimes;
- proposition-valued definitions for claims and physical principles;
- explicit theorem hypotheses for imported results, approximations,
  calculations, and unresolved physics;
- checked Lean theorems deriving the paper's conclusions;
- auxiliary source maps recording provenance and paper order.

## Paper-First Development

- Download the original primary paper into `references/` before formalization
  begins. A review, later clarification, lecture note, or metadata record is not
  a substitute.
- Read the primary paper before encoding its argument.
- Begin with a paper-local semantic vocabulary and the target theorem
  signatures.
- Add a source map for provenance, but do not confuse it with the
  formalization.
- Extract reusable library infrastructure only after two independent papers
  need the same concept or inference pattern.
- Keep earlier repository architectures as historical reference. Do not port
  them wholesale into the active library.

## Formalization Rules

- A successful build, source ledger, or mutation suite does not establish
  that a definition faithfully expresses physics. Record human semantic
  review as pending unless an actual review has occurred.
- Every meaning-bearing declaration needs semantic scrutiny, including
  structure fields and inherited restrictions, inductive alternatives,
  selected instances and coercions, and theorem hypotheses. Reuse frequency
  does not exempt a paper-local or supposedly peripheral commitment.
- For new or revised semantic content, expose a compact specification or a
  kernel-checked readable characterization. The readable side must use
  explicit mathematical objects and previously reviewed concepts, not new
  opaque predicates or validity assumptions hiding the desired conclusion.
- Keep the new semantic vocabulary and all interpretation choices inspectable
  separately from long proofs, provenance machinery, and diagnostic models.
  File separation is useful only when it reduces the meaning a reviewer
  must inspect; it is not evidence of fidelity by itself.
- Prioritize complete, human-reviewable argument slices over further breadth.
  Dependency reports identify review scope; they do not establish physical
  correctness or a minimal set of independent semantic choices.
- An enum of atoms, a claim graph, structured metadata, or prose scaffolding is
  not a formalization of the paper's logic.
- Every main deductive route must terminate in a substantive Lean theorem.
- Every named source route must have a semantic realization theorem proving
  all declared outputs under the paper-local interpretation.
- Every public main conclusion must occur in both independently hand-written
  dependency and epistemic ledgers, and every actual route must have exactly
  one independently reviewed predecessor entry.
- Countermodel matrices must use inhabited typed boundaries and prove an
  actual retained physical proposition together with rejection of a stronger
  proposition; empty indices, naming-only boundaries, and predicates that
  unfold to constant `True` or `False` do not suffice.
- Represent external physics and mathematics as named `Prop` definitions and
  explicit theorem parameters. Do not hide them behind a citation wrapper.
- Data structures may contain physical data and Prop-valued predicates, but not
  proof fields that simply supply unresolved claims or desired conclusions.
- Do not store a desired conclusion as a structure field and then project it as
  a theorem.
- Do not use `PhysicsAssumption`, `SourceClaim`, proof-carrying registries, or
  equivalent wrappers in the active paper-first lane.
- Prose and source maps may record citation and source-location information,
  but semantic content must be represented by Lean definitions and theorems.
- Give both claims and substantive inference steps primary-source anchors.
- Preserve the author's epistemic qualifiers. In particular, distinguish
  derivations, controlled approximations, deferred calculations, expectations,
  open obligations, and interpretations.
- When a paper contains independent calculations or a later interpretive
  extension, represent them as separate paper-local routes and state their
  dependencies.
- Mathematical calculations may remain unproved locally, but their exact
  logical output must occur as a theorem hypothesis used by downstream checked
  deductions.
- Prefer author TeX when available, but also retain a stable PDF for source
  pagination. If TeX is unavailable, archive a legitimate publisher-,
  author-, or university-hosted copy of the original paper.
- Keep the active architecture small. Metadata and audit machinery require a
  demonstrated paper-parsing need.

## Active Layout

- `PhysicsLogic/Logic/`: currently the auxiliary source-map syntax and audit
  machinery, including generic claim and route realization propositions. Keep
  physical vocabularies paper-local until a second paper demonstrates reuse.
- `PhysicsLogic/Framework/`: active shared technical semantics extracted only
  after repeated independent paper use. Framework modules may import
  philosophy and paradigm modules, but never papers, source maps, or
  deprecated modules. Every framework must define a proposition-valued
  `Nonvacuous...` contract exposing genuine selected physical content; a
  matching name, valid empty setup, or implication with an unrealized premise
  is not sufficient. At least two independent primary-paper clients must
  actually use the contract. A framework-to-framework import must be registered in
  `FRAMEWORK_COMPOSITION_USE_SPECS`, expose a child semantic context, model, or
  typed compatibility bridge, and use the child's actual proposition-valued
  `Nonvacuous...` physical result in a checked deduction or refinement body.
- `PhysicsLogic/Papers/*.lean`: primary proposition-valued paper
  formalizations.
- `PhysicsLogic/Papers/*/SourceMap.lean`: auxiliary provenance graphs.
- `PhysicsLogic/Papers/*/Coverage.lean`: exhaustive, compile-checked
  interpretations of source-map atoms and semantic realization theorems for
  every route.
- `docs/targets/`: source scope and acceptance criteria for active papers.

The shared route abstraction exists because the Witten 1982, Bell 1964, and
Maldacena 1997 benchmarks independently require multiple logical routes.
Maldacena's paper also demonstrates the need to classify an explicit
conjecture separately from an author expectation or deferred calculation. Do
not generalize their paper-local physical vocabularies or route kinds without a
further independent need.

Legacy domain modules remain available under `deprecated/` as source material.
They are outside the active Lean package tree and must not be imported
wholesale. Any reused concept must be reconstructed under the paper-first
rules after an independent repeated need is demonstrated.

## Completion Checks

Run:

```bash
python3 scripts/check_all.py
```

The standard external-consumer stage also builds a separate temporary Lake
package from `tests/consumer`, checks the exact dependency lock, and audits
actual public-API proof reuse without importing paper modules or production
countermodel witnesses. Keep its source fixture free of build artifacts.

Every standard run rejects duplicate Python governance-policy and source-portfolio
JSON keys and includes a shared-traversal exhaustive production-axiom
inventory that independently discovers every elaborated production declaration,
including generated theorems, proof-valued definitions, and unused axioms,
and cross-checks source-authored
`theorem` and `lemma` declarations with or without attributes.
The first inventory traversal must establish that all non-auxiliary
production declarations depend only on Lean's foundational axioms. Any
compiler-assisted `native_decide` proof is allowed only inside a named theorem
of an exact paper `SourceMap.lean` or `Coverage.lean` module; source-map and
semantic-coverage sites are audited separately and must never leak into a
framework, foundation, main paper, or fidelity declaration.
Every permitted compiler axiom must have an actual source-authored theorem
owner in the same approved auxiliary module.
Use `--legacy-axiom-trace` only when the much slower verbose
declaration-by-declaration output is needed. Regenerate changed paper editions with
`python3 scripts/sync_html_papers.py --write`; the standard check enforces
freshly built, elaborated route records in every HTML edition and the catalog.
The independent fidelity audit compares route identifiers, kinds, ordered
predecessors, steps, and outputs, not only their counts. Synchronization owns
the checked-route appendix and recognized generated route cards; preserve
custom scientific exposition and diagrams. The standard check also enforces
complete, source-ordered identifier lists within explicitly scoped HTML ledgers.
Correct counts or identifiers mentioned elsewhere do not satisfy a complete
list. Preserve historical and selected lists as separately scoped explanations;
do not relabel them as current inventories. Synchronization must refuse to erase
custom notes, anchors, or markup inside regenerated content. The standard check enforces
complete edition coverage, at least two direct downstream clients for every
philosophy/paradigm module, elaborated proof that those clients actually use
the imported foundational semantics, independently classified primary papers
from multiple physics families for every domain-neutral foundational concept,
at least three actual source-grounded families for every philosophy module
and explicitly reviewed general paradigms,
explicitly justified scope for physically specialized single-family
paradigms, kernel-checked independent fidelity
proofs, and downstream public-API reuse across balanced physics subfields.

The active lane must contain no `sorry`, `admit`, custom `axiom`, or
proof-carrying source-assumption wrapper.

Source-policy and proof-trust scans discover the root aggregator and all Lean
files under `PhysicsLogic/` recursively, independently of the paper registries.
Paper helpers, including nested helpers, receive the same semantic source-policy
checks as main papers. Only exact paper `SourceMap.lean`, `Coverage.lean`, and
`Fidelity.lean` paths have auxiliary semantic roles; fidelity remains outside
the compiler-trust allowance. Keep temporary-tree regression tests coupled to
the actual policy and trust entry points.

Import-layer checks use the pinned Lean header parser and follow transitive
production dependencies. Public/meta imports, quoted names, and helper
indirection do not bypass the philosophy/paradigm/framework/paper boundaries.
Root verification aggregators and paper provenance/coverage/fidelity modules
must not become dependencies of semantic physics modules. Parsing reads
headers without loading their imports or executing their command bodies.
Project imports must use canonical names present in the discovered source
tree; filesystem-style quoted names and case aliases are rejected.

Inspect `#print axioms` for each major paper theorem. The expected dependency
set is Lean's foundational principles only; paper assumptions should be visible
as theorem parameters, not global axioms.
