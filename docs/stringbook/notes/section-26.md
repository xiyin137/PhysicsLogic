# Section 26: Matrix Theory

- Status: extraction complete; physics-interface hardening in progress
- Source page start: 636
- Source files: `references/stringbook/string notes.tex`, `references/stringbook/string notes.pdf`, `references/stringbook/stringrefs.bib`
- Draft Lean target: `PhysicsLogic/StringTheory/MatrixTheory.lean`

## Reading Summary
- Section 26 develops Matrix Theory in two connected tracks: BFSS matrix quantum
  mechanics as a candidate nonperturbative definition of M-theory (in the
  infinite-momentum/DLCQ framing), and matrix string theory from 2D
  `N=(8,8)` SYM.
- BFSS side:
  - D0 uplift to compactified pp-wave geometry with harmonic profile
    `f0(r)=1+c0 N/r^7` and near-horizon form `~ c0 N/r^7`.
  - Near-extremal black-hole thermodynamics gives explicit Hawking temperature
    and entropy scaling laws in canonical and microcanonical ensembles.
  - Asymptotic D0-bound-state kinematics map to supergraviton momenta, and the
    BFSS conjecture equates reduced M-theory amplitudes with large-`N` MQM
    reduced amplitudes.
- Matrix-string side:
  - Via S/T duality chain, type IIA compactified pp-wave is related to 2D
    `N=(8,8)` SYM with coupling relation `g_A = 1/(sqrt(2π) g_YM R)`.
  - IR fixed point is the symmetric-product orbifold
    `Sym^N(R^8)` with twisted sectors labeled by cycle partitions.
  - Leading irrelevant deformation is the DVV twist field (dimension `(3/2,3/2)`),
    preserving `(8,8)` supersymmetry.
  - Conformal perturbation theory reproduces leading string joining/splitting
    amplitude structure, including covering-map anomaly factor and
    `k_i^+ = N_i` identification; this motivates the full matrix-string
    large-`N` amplitude conjecture.

## Candidate Formalization Units
- `BFSSBosonicConfiguration`
- `matrixCommutator`
- `bfssBosonicCommutatorPotential`
- `diagonalD0Configuration`
- `diagonalD0Configuration_bfssPotential_zero`
- `twoD0NoncommutingConfiguration`
- `twoD0NoncommutingConfiguration_bfssPotential_eq_sixteen`

## Formalization Progress
- Retired the previous BFSS/DVV/matrix-string source-claim package records from
  `PhysicsLogic/StringTheory/MatrixTheory.lean` and from the active registry
  registry. They were source-interface scaffolding, not derivations.
- Current Lean content is the finite BFSS bosonic matrix substrate. It defines
  finite real coordinate matrices, the matrix commutator, the quartic
  commutator potential, separated diagonal D0 backgrounds, and a concrete
  two-D0 noncommuting configuration.
- The file now proves that all separated diagonal D0 backgrounds have zero
  quartic commutator potential, and that the concrete Pauli-like two-D0
  configuration has potential `16` derived from matrix multiplication.
- The BFSS thermodynamic relations, S-matrix conjecture, DVV twist field, and
  matrix-string amplitude-matching statements remain reading targets until they
  are rebuilt from typed worldsheet, D-brane, thermodynamic, or CFT substrate.

## Source/Support Boundaries
- No active Section-26 source/support ids remain in the registry after the
  source-package deletion. Future hard claims should re-enter either as
  theorem-bearing Lean derivations or as narrow typed gaps with replacement
  targets attached to the substrate needed to prove them.

## Subsections
- [x] 26.1 M-theory and the D0-brane quantum mechanics (p.636)
- [x] 26.2 Thermodynamics of the D0-brane quantum mechanics (p.637)
- [x] 26.3 The M-theory S-matrix: a conjecture (p.638)
- [x] 26.4 Matrix string theory (p.640)

## Subsubsections
- [x] 26.4.1 The symmetric product orbifold (p.641)
- [x] 26.4.2 The DVV twist field (p.643)
- [x] 26.4.3 String interaction from conformal perturbation theory (p.645)
- [x] 26.4.4 The matrix string theory conjecture (p.649)

## Extraction Checklist
- [x] Definitions and notation captured
- [x] Main claims and equations extracted
- [x] Dependency chain to prior sections identified
- [x] Candidate Lean declarations drafted
- [x] Source/support boundaries triaged for typed Lean migration
