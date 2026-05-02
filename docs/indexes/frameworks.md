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

`PaperLogic/` is the source, provenance, and reconstruction harness layer for
paper benchmarks that use these frameworks.  It should never replace typed
framework structure with metadata-only records.

The generic load-bearing witness is
`PhysicsLogic.Philosophy.FrameworkRealization`.  A framework instance must
supply a concrete object, an interpretation map into a framework view, and a
non-vacuous admissibility predicate whose proof implies framework validity.  The
current first client is the affine U(1) Maxwell example.
