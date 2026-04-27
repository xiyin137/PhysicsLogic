# Frameworks Index

Reusable framework declarations should live in domain modules, not in paper
benchmarks.

Important framework entry points:
- `PhysicsLogic/Philosophy/`
- `PhysicsLogic/Quantum/`
- `PhysicsLogic/ClassicalFieldTheory/`
- `PhysicsLogic/GeneralRelativity/`
- `PhysicsLogic/QFT/Wightman/`
- `PhysicsLogic/QFT/Renormalization.lean`
- `PhysicsLogic/QFT/GaugeTheory/`
- `PhysicsLogic/QFT/Supersymmetry/`
- `PhysicsLogic/MathSupport/`

`PaperLogic/` is source/provenance metadata for these frameworks.

The generic load-bearing relation is
`PhysicsLogic.Philosophy.FrameworkRealization`, with predicate shorthand
`IsFrameworkInstance`.  A framework instance must supply a concrete object, an
interpretation map into a framework view, and a non-vacuous admissibility
predicate whose proof implies framework validity.  The current first client is
the affine U(1) Maxwell example.
