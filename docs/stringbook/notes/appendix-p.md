# Appendix P: Boundary conformal field theory

- Status: initial extraction complete
- Source page start: 801
- Source files: `references/stringbook/string notes.tex`, `references/stringbook/string notes.pdf`, `references/stringbook/stringrefs.bib`
- Draft Lean target: `PhysicsLogic/QFT/CFT/TwoDimensional/BoundaryCFT.lean`

## Reading Summary
- Establishes conformal boundary conditions in 2D CFT via stress-tensor gluing on the boundary and equality of left/right central charges.
- Organizes boundary operators in strip Hilbert spaces `${\cal H}_{BB'}` with boundary Virasoro generators and fixed two-/three-point function kinematics on UHP/disc.
- Introduces boundary states `|B\rangle`, Ishibashi decomposition, and the bulk one-point / bulk-boundary coefficient relation `R_{i0}=D_{ij}U_B^j`.
- States the cylinder modular-crossing relation between closed-channel propagation of boundary states and open-channel thermal trace.
- Describes direct-sum boundary conditions and Chan-Paton enhancement `${\cal H}_{B^{\oplus n}B^{\oplus m}}\simeq {\cal H}_{BB}\otimes Mat(n,m)` with matrix-unit OPE composition.
- Works out free-boson Neumann/Dirichlet boundary states and normalizations, then free-fermion (Ising, diagonal GSO) Neumann/Dirichlet boundary states and sector content.

## Candidate Formalization Units
- `BoundaryConformalData`: stress-tensor gluing and central-charge matching.
- `BoundaryCorrelatorData`: boundary two-/three-point kinematic constraints and coefficient symmetries.
- `BoundaryStateData`: Ishibashi/gluing and `R_{i0}=D_{ij}U_B^j` interfaces.
- `BoundaryCylinderDualityData`: closed/open channel cylinder duality.
- `ChanPatonBoundaryData`: Chan-Paton enhancement and matrix-unit multiplication law.
- `FreeBosonBoundaryData`: free-boson N/D boundary conditions and state normalizations.
- `FreeFermionBoundaryData`: Ising free-fermion boundary equations, coefficients, and sector identifications.

## Retired Source/Support Boundaries
- The Appendix-P legacy source/support entries and `*_via_assumption` pass-through
  definitions have been removed. The previous detached boundary-condition
  predicates now live as typed fields on the corresponding law-bearing
  structures; future progress should add theorem statements or concrete
  examples rather than reintroducing package predicates.

## Current Formalization Mapping
- Implemented in `PhysicsLogic/QFT/CFT/TwoDimensional/BoundaryCFT.lean`:
  `BoundaryConformalData`,
  `BoundaryCorrelatorData`,
  `BoundaryStateData`,
  `BoundaryCylinderDualityData`,
  `ChanPatonBoundaryData`,
  `FreeBosonBoundaryData`,
  `FreeFermionBoundaryData`.

## Subsections
- [x] P.1 Conformal boundary conditions (p.801)
- [x] P.2 The boundary state (p.803)
- [x] P.3 Neumann and Dirichlet boundary conditions in the free boson CFT (p.804)
- [x] P.4 Neumann and Dirichlet boundary conditions in a free fermion CFT with diagonal GSO projection (p.807)

## Subsubsections
- (none listed in TOC)

## Extraction Checklist
- [x] Definitions and notation captured
- [x] Main claims and equations extracted
- [x] Dependency chain to prior sections identified
- [x] Candidate Lean declarations drafted
- [x] Source/support-discharge wrappers retired from active Lean code
