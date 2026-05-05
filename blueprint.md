# PhysicsLogic Next-Stage Blueprint

**Status:** active development blueprint
**Date:** 2026-05-03
**Authority:** this file defers to `AGENTS.md`, `agents_chat.md`,
`docs/indexes/architecture-spec.md`, `docs/indexes/papers.md`, and
`docs/indexes/next-stage-plan.md`.

For the current end-to-end completion roadmap, use
`docs/indexes/completion-plan.md`.

This blueprint replaces the older thin-wrapper and theorem-density redesign
notes.  It is not an archive of every discussion.  Historical review files are
useful context only when they agree with the current governing docs.

## Mission

PhysicsLogic is a Lean library for parsing and reconstructing the typed shape of
theoretical-physics paper arguments.  Its product is not metadata, theorem
count, or a generic formalization stack.  Its current product is a set of typed
physics interfaces that let a reader recover the essential objects, hypotheses,
derivation boundaries, and argument flow of a paper from Lean declarations,
while seeing exactly which content is derived and which content is supplied.

This is a scope correction.  The current artifact is not a proof-bearing library
that encodes every active paper's computation.  It is typed scaffolding plus
selected proof-bearing islands.  A benchmark is content-bearing only where its
`contentBoundaries` classify the relevant computation as `derivedInLean` and
the Lean declarations actually perform that computation.

The library should make the paper logic visible:

- what the physical objects are;
- what equations, actions, spectra, symmetries, and equivalences are used;
- which steps are derived locally;
- which steps are imported support or source/literature input;
- which gaps block a faithful reconstruction.

The first obligation is epistemic honesty: a source boundary, paper assumption,
or typed structure field must remain visible as unproved content even when the
surrounding derivation theorem composes cleanly.

## Non-Goals

PhysicsLogic is not a replacement for Mathlib, constructive QFT, differential
geometry, tensor calculus, or operator-algebra projects.  When deep mathematics
is out of scope, the boundary must be explicit and typed.  It must not be
hidden in prose, erased wrappers, Boolean checklists, `True` placeholders, or
public theorem exports that only unfold definitions.

PhysicsLogic also does not aim to make `Papers/` tiny.  Size is subordinate to
reconstructibility.  A paper benchmark may be long if the length is carrying
paper-specific argument maps, ledgers, source anchors, or theorem interfaces
that cannot sensibly live in a reusable domain module.

## Product Standard

A declaration belongs when it serves one of these paper-parsing roles:

- vocabulary: typed carriers for states, operators, fields, gauges, moduli,
  spectra, manifolds, distributions, sectors, charges, or observables;
- grammar: typed operations, equations, functionals, pairings, actions,
  invariants, index maps, boundary actions, or quotient/equivalence data;
- sentences: theorem statements or law fields matching meaningful paper claims;
- argument structure: typed dependencies that expose how one claim feeds another;
- support boundaries: named source/literature/math support with replacement
  targets when a local proof is deferred;
- validation: concrete examples or tests showing the interface is load-bearing.

Proof-bearing paper content is a stricter category than useful scaffolding.  It
requires the library to compute or prove the paper step locally, or to cite an
imported theorem that does so.  A theorem that propagates a supplied
`PhysicsAssumption`, `SourceClaimFor`, structure field, or arbitrary parameter
is useful argument shape, not paper-content completion.

The following are rejected as product:

- vacuous wrapper structures;
- metadata-only schemas that do not constrain physics;
- arbitrary `T -> Prop` or `T -> Bool` checklist fields;
- `:= fun _ => True`, `: True`, or existential placeholders;
- theorem-shaped exports that only rename a hypothesis or unfold arithmetic on
  a definition;
- source-claim churn that replaces one label with another without improving the
  typed argument surface.

## Paper Benchmark Standard

`PhysicsLogic/Papers/` files are benchmark clients of the reusable library.  A
paper file is satisfactory as an argument-shape benchmark only when the source
paper's logical flow can be reconstructed from Lean declarations alone.
Docstrings, comments, notes, and summaries may orient a reader, but they do not
count as reconstruction evidence.  It is satisfactory as a content-bearing
benchmark only when the paper's relevant mathematical or physical computation is
also derived in Lean or imported from theorem-bearing support.

An active paper benchmark should expose, as appropriate:

- theorem signatures for derived paper claims;
- typed claim headers and paper-specific claim dependencies;
- argument-chain records for multi-step reasoning;
- nonempty support and faithfulness ledgers;
- source locators and anchors for imported paper inputs;
- bridge records for cross-framework moves;
- explicit gap records saying what theorem or interface would close the gap;
- a nonempty `contentBoundaries` ledger separating derived content from supplied
  parameters, source boundaries, physics assumptions, external mathematics, and
  argument-shape-only compositions.

Reusable definitions discovered during paper reconstruction belong in domain
modules such as `QFT/`, `ClassicalFieldTheory/`, `GeneralRelativity/`,
`MathSupport/`, `StringTheory/`, or `ParticlePhysics/`.  Paper files may keep
paper-specific ordering, source ledgers, and reader-reconstruction harnesses.

`WittenConstraints.lean` is the main stress test for this standard.  It should
eventually let a reader recover Witten's index calculation for four-dimensional
`N = 1` SYM from Lean code itself: the finite-volume regulator, boundary and
spin/gauge sectors, supersymmetric vacuum criterion, positive-energy pairing,
index computation, continuum bridge, and hidden assumptions must all be typed
or explicitly supported.  Until the SU(N) `T^3` count, infinite-dimensional
SUSY oscillator, and continuum/vacuum bridge are theorem-bearing, it remains a
partial argument-map benchmark, not a finished reconstruction.

## Architecture

The current architecture is:

1. `PhysicsLogic.Philosophy`: paradigm, framework, claim, argument, relation,
   bridge, and conflict vocabulary.
2. `PhysicsLogic.MathSupport`: imported or deferred mathematical interfaces.
3. Domain libraries: physics objects, equations, laws, and reusable theorem
   surfaces.
4. `PhysicsLogic.PaperLogic`: source, support, frontier, benchmark, and
   provenance-facing utilities over the philosophy spine.
5. `PhysicsLogic.Papers`: benchmark reconstructions and paper-specific harnesses.
6. `PhysicsLogicTest`: local smoke tests and regression checks.

The legacy name `PaperLogic` remains for compatibility.  New work should not
invent a parallel metadata spine.

## Source And Support Boundaries

The retired generic assumption-wrapper pattern is not the preferred interface.
Current source-facing support should use:

- direct hypotheses when the theorem caller supplies the premise;
- law-bearing fields when the statement is part of the object definition;
- `SourceClaim` or `SourceClaimFor` when a paper, book, or literature result
  supplies a specific proposition with a support id;
- `AssumptionEntry.classification` and replacement targets for imported
  mathematics or known proof debt;
- support ledgers and reader-reconstruction records in paper benchmarks.

Support boundaries are allowed when they name real missing content.  They are
not allowed to make a theorem look proved by merely re-exporting an input.

## Notes And Prose

Free text is commentary.  A note may explain why a support boundary exists or
how a source locator was chosen.  It must not be the only place where validity,
canonicality, derivability, source status, or hidden assumptions are recorded.

When touching a note-bearing structure, migrate load-bearing semantics into
typed fields, equations, support ids, anchors, theorem statements, or local audit
data before updating the prose.

## Next Workstreams

The comprehensive order of work is maintained in
`docs/indexes/completion-plan.md`.  In short:

1. **Audit and ledger gates.**  Keep semantic-pattern checks active for paper
   inventories, typed ledgers, theorem anchors, raw predicate fields, and
   decorative theorem parameters.
2. **Witten reconstruction hardening.**  Make `WittenConstraints` recover
   Witten's index argument from Lean declarations alone before changing its
   reconstruction status to passing.
3. **Content-bearing exemplar.**  Treat Bell/CHSH as the current exemplar and
   extend Bell or Weinberg-Witten until at least one paper benchmark is
   unambiguously content-bearing end to end.
4. **Weinberg-Witten and paper corpus.**  Complete the current branch and
   forward-limit bridge, then restore paper coverage only with sound ledgers.
5. **Canonical instances.**  Build the free Klein-Gordon/Wightman example,
   explicit Schwarzschild coordinate derivation, true SUSY harmonic oscillator,
   Maxwell/U(1), QCD/SM, and Wilsonian examples needed to validate interfaces.
6. **Predicate-cluster cleanup.**  Replace arbitrary predicates with typed
   witnesses, equations over displayed maps, setoids/preorders, finite carriers,
   or law-bearing records.
7. **Source-boundary cleanup.**  Replace generic support packages with
   `SourceClaimFor`, direct hypotheses, derived theorems, or typed gaps.
8. **Notes and unit migration.**  Keep notes commentary-only and prefer
   dimension-aware `Quantity dimension` interfaces in new unit-facing code.
9. **Audit synchronization.**  Keep generated audit CSVs fresh when Lean
   declarations change and keep docs synchronized with the audit script.

## Acceptance Gates

For a normal checkpoint:

```bash
lake build PhysicsLogic
lake build PhysicsLogicTest
scripts/audit_physicslogic.sh --skip-build
git diff --check
```

When Lean declarations change, regenerate the generated audit CSVs first:

```bash
scripts/audit_definition_soundness.sh > docs/audits/definition_soundness.csv
scripts/audit_declaration_classification.sh > docs/audits/declaration_classification.csv
```

No paper benchmark should be promoted by docs alone.  Promotion requires Lean
declarations that expose the paper logic and local verification that the
benchmark still builds.  Promotion to content-bearing status additionally
requires the relevant `contentBoundaries` entries to be `derivedInLean`, not
supplied parameters, source boundaries, physics assumptions, or external
mathematics.

## Failure Modes

The common failure modes to watch for are:

- a paper file that reads like a bibliography but does not expose the argument;
- a derivation theorem that composes supplied fields while the docs imply that
  the paper's computation was proved;
- a domain module that stores physics as labels rather than typed maps/laws;
- a support boundary that has no proposition or replacement target;
- a public theorem whose proof is only definitional arithmetic;
- a StringTheory or QFT source package that names what was "used" rather than
  the actual statement supplied;
- an example that validates only a zero/trivial case while claiming canonical
  coverage.

The remedy is always the same: move the load-bearing content into Lean
declarations that a reader can inspect, build, and use.
