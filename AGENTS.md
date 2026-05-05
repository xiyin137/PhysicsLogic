# PhysicsLogic Agent Guidelines

This is the canonical contributor and agent instruction file for this repo.
Older `agent.md` and `.claude/claude.md` files are historical supplements and
should defer to this file plus `docs/indexes/architecture-spec.md` and
`docs/indexes/universe-policy.md`.  The treatment of free-text Lean note fields
is governed by `docs/indexes/notes-policy.md`.

## Physics-First Principle
- Prioritize physically meaningful content and interfaces over maximal mathematical foundations.
- Use the minimum formal machinery needed to represent the physics claim clearly and correctly.

## Modeling Rules
- Encode unresolved physics statements as explicit claim fields (`Prop`-typed), not `Bool` checklists.
- Do not add arbitrary predicate surfaces such as `T -> Prop` unless the
  predicate is derived from typed witness data, displayed equations, law-bearing
  structures, or a source/support boundary with a clear replacement target.
- Keep object semantics correct:
  - states/operators are not scalar numbers;
  - actions are functionals (and may be complex-valued in QFT path integrals).
- Prefer symmetry- and invariance-aware interfaces (gauge, diffeomorphism/reparameterization, Lorentz, Euclidean translation + rotation).
- Avoid trivial or definitional constants (for example, no “critical dimension” definitions that only restate a fixed value).
- Do not put formal physics semantics only in `notes : String`; use typed
  fields, explicit `Prop` laws, support ids, or anchors, and keep notes as
  commentary.

## Paper Reconstruction Standard
- `PhysicsLogic/Papers/` files are benchmarks for reconstructing the logic of
  theoretical physics papers from Lean declarations alone.
- A paper file is satisfactory only when a reader can recover the paper's
  argument from theorem signatures, typed argument-chain records, dependency
  ledgers, support/source boundaries, and explicit gap records. Docstrings,
  comments, prose summaries, and note fields may orient the reader, but they do
  not count as reconstruction evidence.
- Paper reconstruction has two separate axes: argument shape and paper content.
  Every active paper reader record must classify content boundaries explicitly:
  locally derived Lean content, supplied parameters, source boundaries, physics
  assumptions, external mathematics, and argument-shape-only composition must
  not be conflated.
- Current PhysicsLogic should be framed honestly as typed paper-argument
  scaffolding plus selected proof-bearing islands, not as a proof-complete
  library of paper computations.  A green audit, zero Lean `axiom`
  declarations, or zero `sorry` bodies is a structural-health signal only.
  `PhysicsAssumption`, `MathSupportAssumption`, `SourceClaim`, and
  `SourceClaimFor` inputs are axiom-equivalent paper/source boundaries until a
  local or imported theorem replaces them.
- Do not claim that a paper's computation is encoded unless the relevant
  `contentBoundaries` entries are classified as `derivedInLean` and the Lean
  declarations actually perform the computation.  The immediate roadmap is:
  first keep the scope honest, then build one or two content-bearing exemplar
  papers that others can imitate.
- `PhysicsLogic/Papers/WittenConstraints.lean` is the main stress test: it is
  not complete until Witten's index calculation for four-dimensional `N = 1`
  SYM can be reconstructed from the Lean interface itself.  Deriving the final
  no-breaking conclusion from a supplied `gaugeRank` or sector-count boundary
  is an argument-shape encoding, not completion of Witten's computation.
- Reusable physics structures discovered while formalizing a paper belong in
  domain modules; paper files should keep paper-specific argument maps, source
  ledgers, and reconstruction harness data.

## Line-Read Rewrite Mandate
- The active rewrite campaign covers every tracked repository file and every
  untracked repo instruction/audit file that agents use.
- Do not mark a file reviewed unless every line of that file has been read.
  Grep hits, summaries, theorem counts, and partial excerpts do not count.
- Do not mark a file rewritten unless its replacement, deletion, or retained
  content has been checked against the line-read pass.
- Maintain an exact running counter in `agents_chat.md` for unique lines read
  end-to-end and line changes rewritten. State the counting convention there.

## String Book Integration
- Use reading notes as an index, but consult the source (`.tex` / PDF / notebooks) for details before encoding claims.
- Import appendix material that is physics-relevant for both string theory and QFT modules.
- Keep documentation in each affected folder up to date as interfaces are hardened.
