# PhysicsLogic

PhysicsLogic builds a paradigm-aware Lean 4 architecture for representing the
logical structure of theoretical physics.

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

Built on [Mathlib](https://github.com/leanprover-community/mathlib4).  
Lean toolchain: `leanprover/lean4:v4.29.0-rc1`.

## Mission And Scope

PhysicsLogic is for parsing physics logic:
- which paradigm commitments determine what counts as a state, observable,
  measurement, equivalence, explanation, or physical question,
- how broad technical concepts such as universality, phases of matter,
  renormalization, effective description, and thermalization are defined after
  those commitments are fixed,
- which hypotheses are required inside a framework,
- how frameworks relate or conflict.

`Papers/` are benchmark clients of the library. They are not the organizing
principle of the library.

PhysicsLogic is not:
- a replacement for rigorous analysis/topology/operator-algebra formalization,
- a numerical/simulation codebase.

## Core Design: Tracked Physical Assumptions

The intended import/definition order is:

1. paradigm context,
2. technical framework,
3. detailed claims,
4. mathematical derivations or imported support when needed.

This order is represented by `PhysicsLogic/Philosophy/`.

All non-derived physical premises are tracked through:
- `PhysicsLogic/Assumptions.lean`
- `PhysicsAssumption` (traceability wrapper)
- `AssumptionId.*` (stable string IDs)
- `assumptionRegistry` (master human-readable registry)
- `ASSUMPTIONS.md` (generated project-wide catalog)

Assumption-token theorem style:

```lean
(h_phys : PhysicsAssumption AssumptionId.someFact P) : P := by
  exact h_phys.proof
```

Rules:
- never use Lean `axiom` declarations,
- never pass raw string literals as `PhysicsAssumption` IDs,
- always use `AssumptionId.*`,
- keep IDs stable after introduction.
- classify mathematical debt separately from irreducible physics input.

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

When adding or changing Lean content:
- keep only declarations that serve paper-parsing vocabulary, grammar,
  sentences, argument structure, or gap honesty,
- prefer typed fields and explicit hypotheses over hidden assumptions,
- use `PhysicsAssumption AssumptionId.*` only for explicit physical premises
  that are not derived here,
- keep signatures informative and non-vacuous,
- avoid wrappers, source-claim ceremony, numerical-literal physics constants,
  and public theorems that merely compute arithmetic on definitions.

When adding a new physical assumption:
1. Add a new stable ID in `AssumptionId` (`PhysicsLogic/Assumptions.lean`).
2. Add a concise description in `assumptionRegistry`.
3. Use that ID at theorem/definition call sites.
4. Build the affected targets locally before pushing.

When touching any Lean code:
- do not introduce `axiom`,
- do not introduce raw string literal assumption IDs,
- use `sorry` only for an explicit typed gap, with a theorem docstring naming
  what mathematics or paper argument would close the proof.

## Notes On Papers

`PhysicsLogic/Papers` is intentionally looser than `Core`:
- paper modules may contain incomplete benchmark translations while arguments are being mapped,
- temporary benchmark debt must be explicit as support/source-review debt and must not leak into reusable library definitions,
- `Core` remains the strict target for architecture-level soundness.
