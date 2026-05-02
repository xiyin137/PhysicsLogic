# Appendix M: Super-Poincar\'e symmetry

- Status: initial extraction complete
- Source page start: 769
- Source files: `references/stringbook/string notes.tex`, `references/stringbook/string notes.pdf`, `references/stringbook/stringrefs.bib`
- Draft Lean target: `PhysicsLogic/Symmetries/SuperPoincare.lean`, `PhysicsLogic/Symmetries/Poincare.lean`

## Reading Summary
- Defines `d`-dimensional extended super-Poincare algebra with central charges, analyzes massless one-particle multiplets, and states state-count/spin-range constraints from supercharge Clifford generators.
- States central-charge BPS bound (`M >= |Z|`) and preserved-supercharge consequence for saturated states.
- Builds 4D `${\cal N}=1` superspace with supercharges/superderivatives, their algebra, and superspace-integral construction of manifestly supersymmetric actions.
- Gives chiral-superfield and vector-superfield constraints/expansions, Wess-Zumino gauge, gauge-covariant field-strength superfields, and superspace actions for Abelian/non-Abelian gauge theories.
- Describes Wilsonian `(non-)renormalization` structure in 4D `${\cal N}=1` gauge theories (holomorphy constraints, one-loop structure, NSVZ relation in canonical normalization).
- Summarizes 4D `${\cal N}=2` gauge-theory organization via `${\cal N}=1` superfields, prepotential constraints, and 3D supersymmetric Chern-Simons-matter constructions including `${\cal N}=3` quartic superpotential relation.

## Candidate Formalization Units
- `SuperPoincareAlgebraData`: anticommutator relation for supercharges, momentum, and central charge, carried as structure laws.
- `MasslessSupermultipletData`: massless multiplet state-count relation.
- `BpsStateData`: BPS bound and saturation-preserved-supercharge data.
- `N1SuperspaceData`: 4D `${\cal N}=1` superspace `Q/D` anticommutator laws.
- `N1ChiralConstraintData`: chiral/anti-chiral superfield constraint data.
- `N1VectorGaugeData`: vector-superfield gauge transformation and field-strength invariance data.
- `N1HolomorphicBetaData`, `NsvzBetaData`: 4D `${\cal N}=1` RG relation data.
- `N2PrepotentialData`: `${\cal N}=2` prepotential-determined `K`/`tau` data.
- `ThreeDN2SigmaDtermData`, `ThreeDN3QuarticSuperpotentialData`: 3D supersymmetric Chern-Simons-matter reduction data.

## Source/Support Boundaries
- Candidate source/support boundary: `symSuperPoincareAlgebra`.
- Candidate source/support boundary: `symSuperPoincareMasslessMultipletDimension`.
- Candidate source/support boundary: `symSuperPoincareBpsBound`.
- Candidate source/support boundary: `symSuperspaceN1Algebra4d`.
- Candidate source/support boundary: `symSuperspaceN1ChiralConstraint`.
- Candidate source/support boundary: `symSuperspaceN1VectorFieldStrengthGaugeInvariant`.
- Candidate source/support boundary: `qftSusyN1HolomorphicOneLoopBeta`.
- Candidate source/support boundary: `qftSusyN1NsvzBetaRelation`.
- Candidate source/support boundary: `qftSusyN2PrepotentialConstraints`.
- Candidate source/support boundary: `qftSusy3dN2SigmaDtermRelation`.
- Candidate source/support boundary: `qftSusy3dN3QuarticSuperpotential`.

## Current Formalization Mapping
- Implemented in `PhysicsLogic/Symmetries/SuperPoincare.lean`:
  `SuperPoincareAlgebraData`,
  `MasslessSupermultipletData`,
  `BpsStateData`,
  `N1SuperspaceData`,
  `N1ChiralConstraintData`,
  `N1VectorGaugeData`,
  `N1HolomorphicBetaData`,
  `NsvzBetaData`,
  `N2PrepotentialData`,
  `ThreeDN2SigmaDtermData`,
  `ThreeDN3QuarticSuperpotentialData`.

## Subsections
- [x] M.1 1-particle representations of supersymmetry (p.769)
- [x] M.2 4D ${\cal N}=1$ superspace (p.770)
- [x] M.3 (Non-)renormalization in 4D ${\cal N}=1$ gauge theories (p.774)
- [x] M.4 4D ${\cal N}=2$ gauge theories (p.776)
- [x] M.5 3D supersymmetric gauge theories (p.777)

## Subsubsections
- [x] M.2.1 Chiral superfield (p.771)
- [x] M.2.2 Vector superfield (p.772)

## Extraction Checklist
- [x] Definitions and notation captured
- [x] Main claims and equations extracted
- [x] Dependency chain to prior sections identified
- [x] Candidate Lean declarations drafted
- [x] Source/support boundaries triaged for typed Lean migration
