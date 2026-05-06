# PhysicsLogic

PhysicsLogic builds a paradigm-aware Lean 4 architecture for typed scaffolding
around theoretical-physics paper arguments.  Its current deliverable is honest
paper-argument shape, explicit source/content boundaries, and selected
proof-bearing islands, not a proof-complete encoding of every benchmark
paper's computation.

The goal is physics-faithful representation with honest proof boundaries:
- make assumptions visible,
- make framework dependencies explicit,
- make theorem statements sound at the abstraction level of physics reasoning,
- prove local mathematical consequences when the surrounding infrastructure is
  already available.

PhysicsLogic is not yet a proof-complete foundation for physics. Deep analytic,
geometric, operator-algebraic, and constructive-QFT theorems should be imported
from Mathlib or specialist formalization projects when available; routine
mathematical consequences should not be disguised as physics postulates.

Current honesty snapshot:
- The repository has no Lean `axiom` declarations, but it intentionally carries
  paper/source inputs through `PhysicsAssumption`, `MathSupportAssumption`,
  `SourceClaim`, and `SourceClaimFor`.  Those tokens are axiom-equivalent until
  replaced by local or imported theorem content.
- A zero-`sorry` build is not a claim that every paper computation has been
  proved.  Several retired paper experiments were removed as scope or soundness
  debt, and many active paper files expose argument shape while accepting key
  paper content as typed boundaries.
- Bell/CHSH is the strongest current content-bearing paper benchmark.
  Weinberg-Witten has real reusable S-matrix theorem content but still has open
  boundaries.  Kolmogorov now has theorem-bearing dimensional exponent
  computations and four-fifths coefficient extraction from an explicit
  Karman-Howarth radial flux balance, mean-dissipation normalization, and
  inertial-limit residual ledger while its statistical similarity laws,
  flux-balance derivation, residual-vanishing assumptions, and high-Reynolds
  limiting hypotheses remain source boundaries.  Witten,
  AMPS, Coleman2D, Vafa-Witten, and c-theorem should be read as typed
  argument-shape benchmarks unless their `contentBoundaries` say otherwise.

Built on [Mathlib](https://github.com/leanprover-community/mathlib4).  
Lean toolchain: `leanprover/lean4:v4.29.0-rc1`.

## Mission And Scope

PhysicsLogic is for parsing and reconstructing the shape of physics logic:
- which paradigm commitments determine what counts as a state, observable,
  measurement, equivalence, explanation, or physical question,
- how broad technical concepts such as universality, phases of matter,
  renormalization, effective description, and thermalization are defined after
  those commitments are fixed,
- which hypotheses are required inside a framework,
- how frameworks relate or conflict.

`Papers/` are benchmark clients of the library. They are not the organizing
principle of the reusable library, but they are the standard that tests whether
the reusable interfaces recover paper argument shape and whether any claimed
paper content is actually derived rather than supplied.

PhysicsLogic is not:
- a replacement for rigorous analysis/topology/operator-algebra formalization,
- a numerical/simulation codebase.

## Core Design: Typed Boundaries

The intended import/definition order is:

1. paradigm context,
2. technical framework,
3. detailed claims,
4. mathematical derivations or imported support when needed.

This order is represented by `PhysicsLogic/Philosophy/`.

Non-derived inputs are tracked through typed boundaries, not through erased
proof-token ceremony:

- `PhysicsLogic/Assumptions.lean` defines stable support/source identifiers,
  `SourceClaim`, `SourceClaimFor`, source-claim alignment, and assumption
  classifications.
- `PhysicsLogic/PaperLogic/Support.lean` supplies support ids, source locators,
  support origins, and ledgers for paper-facing claims.
- `ASSUMPTIONS.md` is a generated catalog of remaining named support/debt
  boundaries. It is a report, not the architecture.

Rules:
- never use Lean `axiom` declarations;
- never use "no Lean axioms" as shorthand for "no assumptions": source and
  support tokens remain explicit paper inputs until discharged by theorem
  content;
- keep source/literature support ids stable after introduction;
- use direct hypotheses, law-bearing fields, `SourceClaimFor`, or explicit
  support ledgers for imported content;
- classify mathematical debt separately from irreducible physics input;
- do not turn a support boundary into a theorem by merely re-exporting the
  supplied proof.

## Physics-First Modeling Conventions

- organize declarations by physics semantics and dependency structure, not source-book chapter order,
- model actions as functionals on configuration spaces; for generic QFT/path-integral layers allow complex-valued actions unless an explicit Euclidean/classical-real restriction is intended,
- model operators/states/functionals with operator/state/functional interfaces (not scalar stand-ins),
- use semantic unit aliases from `PhysicsLogic/Units/Basic.lean` (`MassScale`, `LengthScale`, `ActionScale`, `DimensionlessCoupling`, etc.),
- natural-unit interfaces (`c = ħ = 1`) are supported via `naturalUnitSystem`; keep explicit-unit interfaces when needed,
- avoid hard-coded approximate decimal literals in non-Papers core modules.

## Repository Layout

Top-level library entry points:
- `PhysicsLogic/Core.lean`: strict non-Papers aggregator.
- `PhysicsLogic/Papers.lean`: all paper formalizations.
- `PhysicsLogic.lean`: unified local health target importing the philosophy,
  math-support, core, particle-physics, examples, papers, and string-theory
  entry points.

Core physics modules:
- `PhysicsLogic/Philosophy/` (paradigm-first architecture spine)
- `PhysicsLogic/MathSupport/` (imported or deferred mathematical support)
- `PhysicsLogic/SpaceTime/`
- `PhysicsLogic/Symmetries/`
- `PhysicsLogic/ClassicalMechanics/`
- `PhysicsLogic/ClassicalFieldTheory/` including gauge bundles, flat connections, holonomies, and boundary conditions
- `PhysicsLogic/FluidMechanics/`
- `PhysicsLogic/GeneralRelativity/`
- `PhysicsLogic/Quantum/`
- `PhysicsLogic/QuantumInformation/`
- `PhysicsLogic/QFT/`
  - `PhysicsLogic/QFT/GaugeTheory/` for Yang-Mills, global forms, torus sectors, instantons, theta vacua, and vector-like positivity contexts
  - `PhysicsLogic/QFT/Supersymmetry/` for graded state spaces, supercharges, Witten-index data, pairing support, compactification, and 4d `N = 1` SYM
  - `PhysicsLogic/QFT/Renormalization.lean` for regularized measures, bare Lagrangian presentations, coupling/operator renormalization
- `PhysicsLogic/StringTheory/`

Paper-oriented modules:
- `PhysicsLogic/PaperLogic/` (legacy-named source/benchmark/provenance metadata)
- `PhysicsLogic/Papers/` (Bell, AMPS, Coleman2D, VafaWitten, cTheorem, Kolmogorov, WeinbergWitten, WittenConstraints)
- local ignored `deprecated/` archive (GlimmJaffe, Phi4_2D, Charge4eTSC testbeds)

## Setup

1. Install Lean toolchain manager (`elan`).
2. Clone this repository.
3. Download Mathlib cache:

```bash
lake exe cache get
```

4. Build the unified local health target:

```bash
lake build PhysicsLogic
```

## Build Targets

Strict non-Papers build:

```bash
lake build PhysicsLogic.Core
```

All papers:

```bash
lake build PhysicsLogic.Papers
```

Unified full build:

```bash
lake build PhysicsLogic
```

Local Lean smoke tests:

```bash
lake build PhysicsLogicTest
```

Specific module examples:

```bash
lake build PhysicsLogic.QFT.Wightman
lake build PhysicsLogic.Papers.AMPS
```

Important:
- use explicit targets such as `PhysicsLogic`, `PhysicsLogic.Core`, or
  `PhysicsLogicTest` rather than bare `lake build`,
- do not run `lake clean` (can invalidate downloaded caches and slow recovery).

## Contributor Guidelines

Start with `CONTRIBUTING.md`, `AGENTS.md`, and `agents_chat.md`; those files
carry the current rewrite contract.

For the current completion roadmap, use
`docs/indexes/completion-plan.md`.  The older stage plan in
`docs/indexes/next-stage-plan.md` remains useful for detailed workstream
history, but the completion plan is the compact end-to-end checklist.

When adding or changing Lean content:
- keep only declarations that serve paper-parsing vocabulary, grammar,
  sentences, argument structure, or gap honesty,
- prefer typed fields and explicit hypotheses over hidden assumptions,
- use direct hypotheses, law-bearing fields, `SourceClaimFor`, source ledgers,
  or classified support boundaries for imported premises,
- keep signatures informative and non-vacuous,
- avoid wrappers, label-only source-claim ceremony, numerical-literal physics
  constants, and public theorems that merely compute arithmetic on definitions.

When adding a new support or source boundary:
1. Prefer a direct theorem hypothesis or a law field if the premise belongs to
   the surrounding object.
2. Use `SourceClaim`/`SourceClaimFor` when a paper, textbook, or literature
   source supplies a specific proposition.
3. Add or reuse a stable support id and source locator where applicable.
4. Record mathematical debt with a replacement target when a future local or
   imported proof is expected.
5. Build the affected targets locally before pushing.

When touching any Lean code:
- do not introduce `axiom`,
- do not introduce raw string literal assumption IDs,
- use `sorry` only for an explicit typed gap, with a theorem docstring naming
  what mathematics or paper argument would close the proof.

## Notes On Papers

`PhysicsLogic/Papers` is intentionally looser than `Core`:
- paper modules may contain incomplete benchmark translations while arguments are being mapped,
- a satisfactory paper benchmark must let the reader reconstruct the source
  paper's argument shape from Lean declarations alone: theorem signatures,
  typed argument chains, dependency-aware argument ledgers, claim dependencies,
  support ids, theorem inventories, faithfulness ledgers, and content-boundary
  classifications,
- a content-bearing paper benchmark must go further: the relevant computation
  must be performed by Lean declarations and classified as `derivedInLean`,
- docstrings, comments, notes, and prose summaries may orient a reader, but they
  do not count as reconstruction evidence,
- temporary benchmark debt must be explicit as support/source-review debt and must not leak into reusable library definitions,
- `Core` remains the strict target for architecture-level soundness.
