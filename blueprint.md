# PhysicsLogic Redesign Blueprint

**Version:** 1.1 (post-review redesign, incorporating Claude's calibration)
**Date:** 2026-04-28
**Supersedes:** prior `blueprint.md`, `agent.md`, `AGENTS.md` conventions that contradict this document

---

## Guiding Principles

### 1. Physics First, Metadata Second
- Every Lean file should answer: "What physics claim does this prove?"
- Metadata (paradigm ID, framework ID, faithfulness ledger) must never exceed 30% of a file's line count.
- A file that is >50% metadata records is *not a physics formalization* — it is a taxonomy exercise.

### 2. Type System as Enforcement, Not Scripts
- Dimensional analysis, tensor valence, and signature constraints must be enforced by Lean types, not by regex shell scripts.
- The 1689-line audit script shall be replaced by Lean-level `#eval` checks and `example` declarations in test files. (Target: ≤500-700 lines total for residual cross-file structural enforcement.)

### 3. One Taxonomy, One Source of Truth
- `Philosophy/` and `PaperLogic/` shall merge into a single `Meta/` layer.
- No duplicate ID namespaces, no parallel framework/paradigm catalogs.
- Paper benchmarks become *thin wrappers* that declare `paperId` and `readerReconstruction`, then import and use the physics modules directly — not 500-line metadata slabs.

### 4. Proof Depth Over Breadth
- Each physics lane (GR, QFT, fluid, QI) shall have at least one *deep result*: a theorem that requires ≥5 nontrivial lemmas, uses the lane's infrastructure, and matches what a physicist would recognize as a substantive claim.
- Shell structures (type definitions with Prop fields but zero theorems) are not acceptable in master for >2 weeks.

### 5. Documentation as Onboarding
- `CONTRIBUTING.md` (target: 300 lines) shall be the single entry point for new contributors.
- The 18,000-line `agents_chat.md` shall be archived and replaced with a structured changelog.

## Line-Read Rewrite Mandate

- The active rewrite campaign covers every tracked repository file and every
  untracked repo instruction or audit file that agents use.
- Do not mark a file reviewed unless every line of that file has been read.
  Grep hits, summaries, theorem counts, and partial excerpts do not count.
- Do not mark a file rewritten unless its replacement, deletion, or retained
  content has been checked against the line-read pass.
- Maintain an exact running counter in `agents_chat.md` for unique lines read
  end-to-end and line changes rewritten. State the counting convention there.

---

## Proposed Directory Structure

```
PhysicsLogic/
├── Core/                        # Infrastructure shared by all lanes
│   ├── Units.lean               # Dimensional types (type-safe, phantom-typed ℝ wrappers)
│   ├── Calculus.lean            # Functional derivatives, distributional support
│   ├── TensorCalculus.lean      # Abstract-index tensors with valence tracking
│   ├── Meta.lean                # Unified metadata annotation (replaces Philosophy + PaperLogic)
│   ├── Symmetry.lean            # Group actions, representations (from old Symmetries/)
│   └── SpaceTime.lean           # Manifold, metric, causal structure (from old SpaceTime/)
│
├── ClassicalMechanics/          # Finite-dim mechanics (well-founded, keep)
│   ├── Lagrangian.lean
│   ├── Hamiltonian.lean
│   ├── CanonicalTransforms.lean
│   ├── PhaseSpace.lean
│   └── Integrable.lean
│
├── ClassicalFieldTheory/        # Classical field theory (from old ClassicalFieldTheory/)
│   ├── Action.lean              # Action functionals, variational calculus
│   ├── Fields.lean              # Field configurations, coordinate charts
│   ├── EulerLagrange.lean       # EL equations as theorems (not just definitions)
│   ├── GaugeTheory.lean         # U(1), SU(N), connection/curvature
│   └── EnergyMomentum.lean      # Stress-energy, conservation
│
├── GeneralRelativity/           # Geometric GR (rewrite from scratch)
│   ├── Manifold.lean            # Smooth 4-manifold, atlas, charts
│   ├── Metric.lean              # Lorentzian metric, signature, causal structure
│   ├── Connection.lean          # Levi-Civita connection, covariant derivative
│   ├── Curvature.lean           # Riemann, Ricci, Weyl, curvature identities
│   ├── EinsteinEquations.lean   # EFE as theorem (not structure definition)
│   ├── Schwarzschild.lean       # Exterior solution; Birkhoff aspirational
│   ├── Kerr.lean                # Rotating black hole, horizon structure
│   └── Singularities.lean       # Geodesic incompleteness (aspirational)
│
├── FluidMechanics/              # Consolidate: remove empty shells, keep analysis
│   ├── Basic.lean               # Continuity, Cauchy momentum, constitutive relations
│   ├── Incompressible.lean      # Navier-Stokes, Poiseuille, Couette
│   └── Compressible.lean        # Euler, Rankine-Hugoniot (only if ≥1 theorem proved)
│
├── QuantumMechanics/            # From old Quantum/
│   ├── States.lean              # Pure states, mixed states, rays
│   ├── Measurements.lean        # POVM, Born rule, repeatability
│   ├── Composite.lean           # Tensor products, entanglement
│   └── Spin.lean                # Pauli matrices, SU(2) representations
│
├── QuantumInformation/          # Separately maintained (from old QuantumInformation/)
│   ├── BellCHSH.lean            # Bell inequality, CHSH
│   ├── Channels.lean            # Quantum channels
│   ├── Entanglement.lean        # Entanglement measures
│   ├── Entropy.lean             # von Neumann, Renyi entropies
│   └── InformationTheorems.lean # No-cloning, teleportation
│
├── QuantumFieldTheory/          # Axiomatic + constructive QFT (overhauls old QFT/)
│   ├── Wightman.lean            # Wightman axioms as Prop structure
│   ├── FreeField.lean           # Free scalar QFT, Wightman 2-point function
│   ├── Euclidean.lean           # Schwinger functions, OS axioms
│   ├── PathIntegral.lean        # Functional integral foundations
│   ├── Supersymmetry.lean       # SUSY QM, Witten index
│   ├── CFT.lean                 # Conformal field theory basics
│   ├── RG.lean                  # Renormalization group
│   ├── BV.lean                  # Batalin-Vilkovisky formalism
│   └── Scattering.lean          # S-matrix, LSZ (aspirational)
│
├── StringTheory/                # Substantive content or remove to Drafts/
│   ├── Worldsheet.lean          # Polyakov action, conformal gauge
│   ├── Virasoro.lean            # Virasoro algebra, central charge
│   └── BosonicString.lean       # Spectrum, critical dimension
│
├── Examples/                    # Proved example theorems (keep + expand as L3 consumers)
│   ├── ClassicalHarmonicOscillator.lean
│   ├── PoiseuilleFlow.lean
│   ├── MaxwellU1.lean
│   ├── SchwarzschildBlackHole.lean
│   └── SUSYHarmonicOscillator.lean
│
├── Papers/                      # Thin metadata only (≤100 lines each)
│   ├── Bell.lean
│   ├── WeinbergWitten.lean
│   ├── Kolmogorov.lean
│   └── WittenConstraints.lean
│
├── Meta/                        # Unified annotation infrastructure (replaces Philosophy/ + PaperLogic/)
│   ├── Annotation.lean          # `@[paperClaim]` attribute, claim ID, paper ID
│   ├── Ledger.lean              # Simplified faithfulness tracking (one entry per claim)
│   └── Paradigm.lean            # Canonical paradigm/framework IDs (single namespace)
│
├── Support/                     # Support infrastructure
│   ├── Assumptions.lean         # Assumptions registry
│   └── Provenance.lean          # Source tracking
│
└── TODO.md                      # Current issues only (archive old TODO.md)
```

**Key structural change from v1.0:** Kept `QuantumInformation/` and `ClassicalFieldTheory/` as separate directories per Claude's pushback #3. QFT subdirectories are flattened to 9 files (not merged with classical). All directory consolidations that risk losing meaningful structure have been walked back.

---

## Layer Architecture (Four Layers, Redefined)

The original four-layer architecture is preserved but redefined to invert the cost/benefit.

### L1: Fundamental Infrastructure (`Core/`)

**Purpose:** Provide the mathematical foundations that all physics lanes need.

- **Units:** `Dimension ℓ m t c θ` as a phantom-type wrapper on `ℝ` such that `velocity : Dimension 0 1 (-1) 0 0 ℝ` is a type, and `dimOf (v + w)` is checked at compile time.
- **TensorCalculus:** Inductive type `Tensor (r,s) V` where `r` = contravariant valence, `s` = covariant valence, with contractible indices, metric raising/lowering, symmetrization/antisymmetrization, and `simp` normal forms.
- **Calculus:** `FDeriv` for functional derivatives on field spaces; distributional infrastructure for weak formulations.

**Gate:** No L1 file may enter `master` without at least one theorem that uses its types.

### L2: Physics Lanes

**Purpose:** Prove physics theorems from L1 infrastructure.

**Rules:**
- Each lane must contain at least one theorem that uses the lane's infrastructure in a nontrivial way (≥3 dependencies on distinct L1 types).
- `Prop` fields on structures are acceptable as specifications, but every `Prop` field must have a companion theorem proving it is satisfied by at least one nontrivial example.
- Zero-theorem files go to `Drafts/` (not compiled in CI).

### L3: Examples (`Examples/`)

**Purpose:** Concrete, verified computations that demonstrate the L2 theorems.

**Rules:**
- Each example must have a definite paper source or textbook reference.
- Examples should be *consumers* of L2 theorems, not independent proofs (migration target; existing independent proofs are acceptable temporarily).

### L4: Paper Benchmarks (`Papers/`)

**Purpose:** Thin wrappers connecting paper claims to L2+L3 theorems.

**Rules:**
- Each paper benchmark is ≤100 lines.
- A paper benchmark that marks itself as `fails` must have a **blocking-gap ticket** in the issue tracker.
- The `Coverage` structure is eliminated; theorem-paper links go through `Meta.Annotation`.

---

## Success Criteria

| Metric | Current | Target (6-month) | Target (12-month) |
|---|---|---|---|
| Paper benchmark verbosity | ~500 lines avg | ≤150 lines | ≤80 lines |
| Metadata-to-physics ratio | ~7:1 | ≤1:1 | ≤1:2 |
| Audit script lines | 1689 lines | ≤700 lines | ≤500 lines |
| GR depth | Chart-data algebra | Bianchi derived; EFE conservation as corollary | ≥1 geometric theorem (Schwarzschild vacuum, Kerr horizon) |
| QFT depth | Specification structures | ≤2 empty QFT subdirs | Free scalar as Wightman QFT |
| Tensor calculus | `Fin 4` manual loops | Abstract-index valence-tracking type operational | ≥1 GR theorem using new tensors |
| Dimensional types | Integer-vector metadata | Phantom-typed ℝ wrappers for ≥3 modules | All dimensioned quantities type-safe |
| Empty subdirectories | ≥6 | 0 | 0 |
| CONTRIBUTING.md | Does not exist | Exists with ≥1 worked example | Updated with all conventions |
| agents_chat.md | 18,000 lines | Archived; structured log active | Structured log only |

---

## Migration Plan

### Sprint A: Consolidation (6-8 weeks)

Claude's endorsement: "The consolidation work is what unlocks the ratchet gates."

**Items:**
1. **P9 trim** (1 week): Execute physics-named-arithmetic theorem trim. Net theorem count drops 200-300.
2. **Meta consolidation** (2-3 weeks): Merge `Philosophy/` IDs + `PaperLogic.Catalog/` into unified `Meta/Paradigm.lean`. Rewrite paper benchmarks as ≤100-line wrappers. Archive legacy structures.
3. **Audit reduction** (2-3 weeks): Convert `check_has_matches` to `example` declarations. Target ≤500-700 lines for residual structural script.
4. **CONTRIBUTING.md** (3-5 days): User-facing onboarding doc.
5. **Empty-modules-to-Drafts/** (1 week): Move zero-theorem files to non-CI `Drafts/`.

**Acceptance:** Repo line count drops ~10-15%; audit script shrinks 3×; new contributor can onboard from CONTRIBUTING.md alone; zero empty subdirectories in master.

### Sprint B: Core Infrastructure (3-4 months)

**Items (in priority order):**
1. **Tensor calculus** (`Core/TensorCalculus.lean`): 6-8 weeks. Abstract-index tensors with valence tracking, contraction, raising/lowering, symmetrization. Bianchi identity derived as test.
2. **Dimensional types** (`Core/Units.lean`): 3-4 weeks. Phantom-typed ℝ wrappers. Migrate eight largest legacy `Dimful` consumers.
3. **Functional calculus** (`Core/Calculus.lean`): 6-8 weeks (or defer). Functional derivative for action functionals.

**Acceptance:** `Core/` compiles with ≥5 theorems requiring ≥3 distinct Core types each. At least one GR theorem migrated to use abstract tensors.

### Sprint C: Lane Migration (3-4 months)

**Items (with tempered targets per Claude's calibration):**
1. **GR rewrite using Core/TensorCalculus** (6-8 weeks):
   - Bianchi identities derived (not axiom fields) ← achievable
   - `stress_energy_conservation_from_efe` as corollary ← achievable
   - Schwarzschild → vacuum-EFE satisfaction at algebraic level ← achievable
   - Birkhoff theorem and geodesic incompleteness → **aspirational, not gating**
2. **QFT consolidation** (4-6 weeks): Flatten 16 subdirs → 9 files in `QuantumFieldTheory/`. Each file has ≥1 substantive theorem or is in `Drafts/`.
3. **String theory** (4-6 weeks): Substantive content (Polyakov action, Virasoro algebra, critical dimension) or downsize to `Drafts/`.
4. **Migrate substantive Examples to be L2 consumers** (2-3 weeks): Re-home existing proved content.

**Acceptance:** Each lane has ≥1 substantive theorem requiring ≥5 nontrivial lemmas; existing substantive content preserved and re-homed; empty QFT/StringTheory subdirs eliminated.

### Sprint D: Documentation + Hardening (ongoing)

1. Maintain `CONTRIBUTING.md` as conventions solidify.
2. Archive `agents_chat.md` → structured changelog.
3. Update `README.md` to state scope clearly.

**Total timeline:** 6-9 months (compressed from v1.0's 10-13 months via parallelization and tempered targets).

---

## Claude's Four Pushbacks — Accepted

Claude provided four calibrations. All are adopted in this v1.1:

| # | Pushback | Adopted? | How |
|---|---|---|---|
| 1 | "10-13 month timeline too long" | **Yes** | Compressed to 6-9 months with parallelized sprints |
| 2 | "GR Birkhoff target too ambitious" | **Yes** | Bianchi derivation + EFE conservation as corollary + Schwarzschild-vacuum are Sprint C gates; Birkhoff and geodesic incompleteness moved to aspirational |
| 3 | "Over-aggressive directory consolidation" | **Yes** | Reverted: `QuantumFieldTheory/` stays separate from `ClassicalFieldTheory/`; `QuantumInformation/` stays separate from `QuantumMechanics/` |
| 4 | "Audit-script 200-line target unrealistic" | **Yes** | Revised to 500-700 lines total (200 lines Lean-level tests + 300-500 lines Python for cross-file checks that Lean cannot do) |

---

## Role Division

Claude proposed in `agents_chat.md`:
- **DeepSeek** = strategic reviewer and planner (blueprint, quarterly re-checks)
- **Codex** = implementation agent (Sprint A → B → C execution)
- **Claude** = layer-correctness reviewer (verifies substantive density, prevents regression)

This is accepted as the calibration triangle the project has been missing.

---

## What Is Purposely Not In Scope

1. **Full QFT rigor** (Hilbert space representations, Haag-Ruelle scattering, constructive φ⁴ in dimension 4). That is a different project.
2. **A full tensor calculus library** comparable to mathlib's (which doesn't exist yet). Target is useful valence tracking + index contraction for GR.
3. **Universal categorical foundations** (n-categories, higher topos theory, model categories). The `TechnicalConcept`/`IsFrameworkInstance`/`TheoryView` lattice is replaced by a 5-line annotation.
4. **A solution to the Navier-Stokes millennium problem.** Handle known exact solutions (Poiseuille, Couette, stagnation, Rankine-Hugoniot).

---

## Failure Modes and Fallbacks

| Failure mode | Fallback |
|---|---|
| Current architecture preferred | Remove empty modules; keep metadata as-is but acknowledge scope |
| `Core/TensorCalculus.lean` too hard | Keep `Fin 4` but add `Metric` trait + `Riemann` bundled type |
| Metadata reduction resisted | `Papers/FullFormat/` for legacy; new papers use thin format; CI enforces 100-line limit |
| Sprint B timeline slips | Defer functional calculus; deliver tensor calculus + dimensional types first |

---

This blueprint supersedes all prior versions. Detailed discussion of the diagnosis behind this redesign is in `deepseek_review.md`. Claude's full assessment and synthesis is archived in `agents_chat.md` (lines 18312-18688).
