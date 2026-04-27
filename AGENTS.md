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
- Keep object semantics correct:
  - states/operators are not scalar numbers;
  - actions are functionals (and may be complex-valued in QFT path integrals).
- Prefer symmetry- and invariance-aware interfaces (gauge, diffeomorphism/reparameterization, Lorentz, Euclidean translation + rotation).
- Avoid trivial or definitional constants (for example, no “critical dimension” definitions that only restate a fixed value).
- Do not put formal physics semantics only in `notes : String`; use typed
  fields, explicit `Prop` laws, support ids, or anchors, and keep notes as
  commentary.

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
