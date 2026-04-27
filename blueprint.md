# PhysicsLogic Active Development Blueprint

Date: 2026-04-26
Branch baseline: `main`
Historical archive: `docs/indexes/blueprint-archive-2026-04-26.md`

This file is the active execution blueprint.  The previous 10k-line blueprint
has been archived because many lower sections were valuable design history but
stale as implementation instructions.  The archive remains the record of prior
audits, phase notes, and implementation logs; this file is the control surface
for current work.

The stable companion specs remain binding:

- `AGENTS.md`
- `docs/indexes/architecture-spec.md`
- `docs/indexes/universe-policy.md`
- `docs/indexes/notes-policy.md`
- `docs/indexes/agents-chat-resolution.md`
- `docs/indexes/mission-readiness-audit.md`
- `docs/indexes/next-stage-plan.md`

## Mission

PhysicsLogic is a Lean 4 library for representing theoretical physics with
logical accuracy.  The product is Lean content: definitions, structures,
theorems, examples, support records, source claims, assumption boundaries,
faithfulness ledgers, tests, and local audit gates.  Prose is guidance only.

The library should answer:

- which assumptions a framework needs;
- which conclusions are genuine theorems;
- which steps are imported mathematical or physical support;
- how paradigms, technical frameworks, object semantics, and paper benchmarks
  relate without collapsing into paper-specific shortcuts.

`Papers/` is a benchmark and stress-test layer.  Reusable concepts belong in
domain modules: `QFT`, `SpaceTime`, `Quantum`, `ClassicalFieldTheory`,
`GeneralRelativity`, `StringTheory`, `MathSupport`, `Philosophy`, and related
library lanes.  `PaperLogic` is source/provenance and benchmark metadata, not
the foundation of the physics ontology.

## Non-Negotiable Invariants

These rules override older plans:

1. No `sorry`, `axiom`, `Classical.choose`, `fun _ => True`, `:= True`, or
   theorem-shaped assumption pass-throughs.
2. No `Bool` checklists for unresolved physics claims.
3. No singleton labels or fake scalar stand-ins for states, operators, actions,
   gauges, regulators, boundary conditions, spectra, or spacetime/manifold
   objects.
4. No reusable physics definitions under `PhysicsLogic/Papers`.
5. No semantic commitments hidden only in `notes : String`; notes are
   commentary after typed fields exist.
6. Source-facing or literature-backed inputs use `SourceClaim`,
   `MathSupportAssumption`, `PhysicsAssumption`, support ids, theorem names,
   or explicit fields.  Anonymous `field : Prop` is acceptable only for generic
   formal carriers such as `statement`, `premise`, and `conclusion`.
7. Key derivations should be theorem-shaped whenever feasible.  If a derivation
   is not available, the gap must be typed and visible.
8. If a design encodes the wrong physics object, rewrite it.  Low-risk patches
   are not acceptable substitutes for sound object semantics.
9. Canonical examples must eventually force each lane to do real work outside
   paper files.
10. Local validation is required; CI is not required.

## Current Baseline

The following are already implemented and should not be undone:

- `PhysicsAssumption` is proof-carrying, so assumption ids survive elaboration.
- The repo-wide theorem-shaped assumption-discharge migration has been
  completed once; pass-throughs should be `def *_via_assumption`.
- Source-facing mixed-flux AdS3 inputs use `SourceClaim` and
  `SourceClaimAlignment`.
- QFT framework status is typed by `PhysicsLogic.QFT.Frameworks`, distinguishing
  UV-complete/local QFTs, perturbative derivative EFTs, Wilsonian descendants,
  and QCD-like UV-complete sectors.
- Renormalization and regularized path-integral interfaces encode bare actions,
  terms, measures, schemes, couplings, and operator insertions through typed
  fields rather than notes.
- Graded action/path-integral data for fermionic variables use the even
  subalgebra boundary; fermionic Berezinians are not just complex numbers.
- `SpaceTime.Tori` defines `Torus n := Fin n -> UnitAddCircle` and `T3` as a
  Mathlib-backed compact topological additive group carrier.
- `QFT.GaugeTheory.FlatConnectionsOnTori` defines commuting tuples modulo
  simultaneous conjugation as a quotient.
- `QFT.Supersymmetry.PairedSpectrum` uses explicit real energies, positive
  real beta values, and `Real.exp (-beta * E)` weights, with theorems for
  zero-mode contribution and positive-energy cancellation.
- WittenConstraints no longer uses the old singleton compactification enums;
  T3 geometry, boundary condition, spin structure, gauge twist, finite-volume
  regulator, and preserved supercharge selection are typed.
- `IndexObstructionData` requires the three named Witten obstruction gap
  tokens: T3 regulator preserves SUSY, regulated-spectrum analytic control,
  and the continuum/vacuum bridge from an integer beta-independent index.
  Unbroken supersymmetry is not baked into the input.
- Finite paired-spectrum SUSY quantum mechanics and integrated one-mode
  Wightman examples provide positive validation, while explicitly not claiming
  to be the canonical infinite-dimensional oscillator or free KG theory.
- `scripts/audit_physicslogic.sh` exists and enforces the active local gates,
  including no fake finite-spectrum `betaWeight` abstraction and no old WC
  singleton compactification enums.

Recent validation before this blueprint update:

```text
lake build PhysicsLogic
lake build PhysicsLogicTest
scripts/audit_physicslogic.sh
scripts/audit_physicslogic.sh --skip-build
```

These passed locally, with existing unused-variable warnings in older
CFT/lattice/bootstrap-related files.

## Agents-Chat Issue Ledger

The active `agents_chat.md` criticism is treated as design input.  The issues
below are binding until closed in Lean or explicitly converted into typed open
debt.

| Issue | Required Lean response | Current status |
|---|---|---|
| WittenConstraints was mostly an argument map. | Move Witten-index, N=1 SYM, T3 regulator, flat-sector counting, and index-obstruction content into reusable domain modules; keep the paper as a client. | Partially closed.  Full N=1 SYM on T3 theorem route remains open. |
| Finite paired-spectrum beta weights were simplified. | Use real energies and `Real.exp (-beta * E)`; prove cancellation. | Closed for finite paired spectra. |
| T3 was a label. | Use `Torus 3` with Mathlib topology/group/compactness. | Closed at topological additive-group level.  Smooth/manifold refinements remain open. |
| Flat-connection moduli were missing. | Define raw commuting-tuples modulo conjugation, but do not assert false SU(N) cardinality. | Closed for raw quotient.  Quantized Witten vacuum-sector count remains open. |
| WC compactification used singleton enums. | Replace with typed geometry, boundary, spin, twist, regulator, and supercharge data. | Closed. |
| Boundary-condition universes were structurally wrong. | Separate unrelated carrier universes. | Closed. |
| SUSY unbroken conclusion was baked into data. | Require explicit Witten gap tokens for regulator preservation, regulated-spectrum control, and continuum/vacuum passage. | Closed at theorem-signature level; full SU(N) on T3 derivation remains open. |
| Weinberg-Witten stress branch lacks faithfulness ledger. | Ledger hypotheses, gaps, source location, misconceptions, and sibling status. | Immediate open implementation item. |
| Weinberg-Witten current branch remains assumption-heavy. | Derive it or ledger it honestly as partial/source-supported. | Open. |
| Paper theorem promotion can launder assumptions. | Add `FaithfulnessLedger` and require absorbed paper theorems to carry visible gaps. | Immediate open implementation item. |
| Reader reconstruction is not queryable. | Add typed reader-reconstruction status objects and audit checks. | Open. |
| Misconception catalog can become commentary. | Attach misconception anchors to ledgers and benchmark stacks. | Partially open. |
| Canonical instances are sparse. | Add concrete examples that produce theorem content outside `Papers`. | Partially open. |
| Notes can hide semantics. | Continue migration to typed fields and keep audit budgets non-increasing. | Active debt. |

## Faithful Absorption

When a classical paper result becomes a library theorem, the migration must
preserve the paper's logic.  A theorem faithfully absorbs a paper result only
if:

1. every paper hypothesis appears as a theorem parameter or as an explicit law
   of a theorem parameter;
2. the conclusion is exactly the paper's conclusion;
3. every informal step, physical-intuition step, off-paper theorem, or
   mathematical gap is represented by a typed gap object;
4. every relevant misconception correction remains attached through typed
   misconception anchors;
5. provenance records the paper id and section/equation location;
6. later gap closures are sibling theorems, not rewrites of the absorbed
   theorem's exact statement.

Forbidden absorption patterns:

- proving a stronger theorem and calling it the paper theorem;
- hiding paper hypotheses inside constructors and presenting the result as
  unconditional;
- discharging paper gaps by unreviewed Mathlib facts with no same-statement
  check;
- deleting misconception records because they look like pedagogy;
- turning regulated/effective statements into unqualified continuum claims;
- presenting source wrappers as theorem content.

## Faithfulness Ledger Target

Add the ledger infrastructure in Lean, preferably in
`PhysicsLogic/PaperLogic/FaithfulnessLedger.lean`, and import it through
`PhysicsLogic/PaperLogic.lean`.

The intended first object model is:

```lean
namespace PhysicsLogic.PaperLogic

inductive PaperGapCapture where
  | assumption : AssumptionId
  | sourceClaim : SupportId
  | theoremBoundary : Lean.Name

structure PaperHypothesis where
  description : String
  leanParameter : Lean.Name
  paperLocation : String
  support : Option SupportId := none

structure PaperGap where
  description : String
  capturedAs : PaperGapCapture
  paperLocation : String
  closedBy : Option Lean.Name := none

inductive SiblingKind where
  | gapClosure
  | strengthening
  | generalization
  | corollary

structure LibrarySibling where
  theorem : Lean.Name
  kind : SiblingKind
  closesGap : Option PaperGapCapture := none
  strengthens : Option String := none

structure FaithfulnessLedger where
  libraryTheorem : Lean.Name
  source : PaperId
  paperLocation : String
  paperHypotheses : List PaperHypothesis
  paperGaps : List PaperGap
  associatedMisconceptions : List Lean.Name
  siblings : List LibrarySibling

end PhysicsLogic.PaperLogic
```

Implementation constraints:

- Prefer existing `PaperId`, `AssumptionId`, `SupportId`, `SourceClaim`, and
  misconception anchors.  If a direct misconception id import creates a cycle,
  store fully qualified `Lean.Name` anchors and test that they exist.
- Do not add `notes : String`.
- Do not add bare `Prop` fields unless they are theorem-level predicates over
  typed data and accepted by the audit script.
- Add query predicates/theorems: `HasGapCapture`, `HasHypothesis`,
  `HasMisconception`, `HasSibling`, and `SiblingClosesListedGap`.
- Add tests that query real ledgers rather than only checking imports.

## Reader Reconstruction Target

Every mature paper benchmark must expose a Lean-queryable reader test.  A
paper passes only when someone who does not already know the paper can recover
the logical route from Lean objects:

- source record and locator;
- paradigm/framework stack;
- detailed claims and arguments;
- absorbed theorem signature;
- faithfulness ledger;
- misconception anchors;
- explicit support/gap objects.

Minimum Lean shape:

```lean
namespace PhysicsLogic.PaperLogic

inductive ReaderReconstructionStatus where
  | passes
  | partiallyReconstructible
  | fails

structure ReaderReconstructionTest where
  paper : PaperId
  benchmark : Lean.Name
  status : ReaderReconstructionStatus
  blockingGaps : List Lean.Name
  requiredLedgers : List Lean.Name

end PhysicsLogic.PaperLogic
```

Initial classifications:

- Bell: likely `passes` once the typed object lands.
- Weinberg-Witten: `partiallyReconstructible`; stress branch has theorem
  content, current branch and analytic forward-limit support remain open.
- WittenConstraints: `partiallyReconstructible`; the structural rewrite has
  landed, but the full N=1 SYM/T3 theorem route is not yet present.
- AMPS, Coleman2D, cTheorem, Kolmogorov, VafaWitten: start as
  `partiallyReconstructible` or `fails` until individually reviewed.

## Witten 1982 Implementation Contract

The target is a faithful Lean representation of Witten's index argument, not
an isolated theorem with right side `N`.

Reusable domain objects must include:

- four-dimensional pure N=1 SYM framework data with gauge data, global form or
  center data, sector/theta data where relevant, fermion parity, supercharge
  action, Hamiltonian/regulator bridge, and support ids;
- a T3 SUSY-preserving regulator with typed torus geometry, spin structure,
  gauge twist, boundary condition, finite-volume regulator, and selected
  preserved supercharge;
- a regulated supersymmetric quantum-mechanics view with trace-class and
  discrete-spectrum support;
- a paired-spectrum or spectral-pairing theorem proving positive-energy
  cancellation and zero-mode index contribution;
- a distinct theorem-boundary object for the semiclassical/flat-sector vacuum
  count;
- a continuum bridge from regulated integer beta-independent index to the
  continuum index;
- a nonzero-index-to-vacuum bridge, not a conclusion field baked into input.

Do not assert:

```lean
Fintype.card (FlatModuli (SpecialUnitary N) 3) = N
```

for the raw classical quotient unless that is actually the true statement for
the object being defined.  The Witten count must live on the correct quantized
vacuum-sector object, or at an explicit source/math-support boundary whose gap
is visible in the ledger.

Staged theorem route:

1. finite paired-spectrum theorem: trace equals zero-mode index;
2. regulated T3 theorem: regulated trace equals regulated zero-sector count
   under explicit spectral and regulator hypotheses;
3. semiclassical count theorem or support boundary: the relevant SU(N)
   quantized sector count is `N`;
4. continuum bridge theorem or support boundary;
5. Witten 1982 absorbed theorem with exact paper hypotheses and visible gaps;
6. sibling SU(N) corollary.

## Weinberg-Witten Implementation Contract

Weinberg-Witten remains a theorem-carrier benchmark.  Required work:

- ledger the existing stress branch with massless one-particle representation,
  helicity threshold, Lorentz-covariant local conserved stress tensor,
  forward-limit bridge, and analytic/support assumptions;
- keep algebraic rotation-phase consequences theorem-shaped;
- keep forward-limit, locality, and existence assumptions as typed gaps until
  derived;
- derive the current branch if feasible, or ledger it honestly as partial;
- connect the paper benchmark stack to the ledgers so proved and imported parts
  are visible.

## Canonical Instance Program

The library must keep shifting from interface-rich to theorem-bearing.  The
next concrete instances outside `Papers/` should be prioritized as:

1. Schwarzschild from explicit coordinates;
2. free Klein-Gordon/Wightman seed;
3. U(1) Maxwell on Minkowski;
4. infinite-dimensional SUSY harmonic oscillator;
5. Gaussian path integral;
6. simple RG/universality example.

Each canonical instance must have:

- typed framework/paradigm context when relevant;
- at least one theorem or computation the interface alone cannot produce;
- a smoke assertion in `PhysicsLogicTest.lean`;
- no paper-file imports.

## Immediate Implementation Order

Proceed in this order:

1. Add `FaithfulnessLedger` infrastructure and import it through `PaperLogic`.
2. Add tests for ledger query predicates in `PhysicsLogicTest.lean`.
3. Add initial ledgers:
   - Weinberg-Witten stress branch;
   - Witten finite paired-spectrum or index-obstruction component, clearly
     marked as a component of the Witten 1982 route, not the full SU(N) theorem.
4. Add `ReaderReconstructionTest` infrastructure and first benchmark statuses.
5. Extend `scripts/audit_physicslogic.sh` with checks that preserve:
   - no fake finite-spectrum `betaWeight`;
   - no old WC singleton compactification enums;
   - no theorem-shaped assumption pass-throughs;
   - no source-wrapper theorem masquerading as a derivation.
6. Continue the Witten 1982 route with N=1 SYM/T3 regulator and quantized
   vacuum-sector count boundaries.
7. Ledger and clarify the Weinberg-Witten current branch.
8. Add the next canonical instance outside `Papers/`.

## Local Gates

Before declaring this stage complete, run:

```bash
lake build PhysicsLogic
lake build PhysicsLogicTest
scripts/audit_physicslogic.sh --skip-build
scripts/audit_physicslogic.sh
git diff --check
```

Expected residual warning debt is currently old unused-variable warnings in
CFT/lattice/bootstrap-related files.  New code must not add blanket linter
suppression.

## Archive Policy

`docs/indexes/blueprint-archive-2026-04-26.md` preserves the prior full
blueprint.  Treat it as historical design context, not active instruction.

`agents_chat.md` may be archived only when its active criticisms have a Lean
object, theorem boundary, audit gate, or explicit open ledger item.  Archiving
is provenance, not dismissal.  A fresh `agents_chat.md` should remain available
as the communication line with Claude or other agents.
