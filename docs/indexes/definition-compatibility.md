# Definition Compatibility Policy

PhysicsLogic provides self-contained typed definitions of physics-relevant
mathematical objects.  It may consult external mathematics repositories for
definition shape, but it must not depend on them.  The only external formal
dependency target is Mathlib.

The dedicated mathematics repositories, such as `../StringGeometry/` and
`../OSReconstruction/`, are theorem-proving references. PhysicsLogic may use
them to check that local definitions have the right mathematical shape, but the
core library must continue to build without those repositories.

## Compatibility Targets

| PhysicsLogic structure | Reference shape | Boundary |
| --- | --- | --- |
| `WightmanFunctionTheory`, `WightmanQFT` | OS reconstruction/Wightman formalizations | Self-contained axioms; deep theorems exposed as named support boundaries |
| `SchwingerFunctionalTheory`, `FunctionalOSAxioms` | OS reconstruction formalizations | Self-contained Euclidean axioms; reconstruction theorem kept as a named theorem boundary |
| `GrassmannAlgebra`, `EvenSubalgebra`, `OddSubalgebra` | Superalgebra/supermanifold formalizations | Self-contained homogeneous algebra interface |
| `Supermatrix`, `Berezinian` | Superdeterminant formalizations | Self-contained `Λ⁰`-valued definition; multiplicativity stated as law-bearing theorem data |
| `BerezinianWeightProjection` | Augmentation/body map of even Grassmann elements | Explicit projection before complex-valued measure weights |
| `GradedActionFunctional`, `GradedPathIntegralData` | Fermionic functional-integral formalizations | Actions, insertions, and integrands remain `Λ⁰`-valued until explicit projection |

## Migration Rule

Definitions in PhysicsLogic must have the correct mathematical type and
semantic structure.  Theorems about those definitions should be represented as
named law/data statements or explicit hypotheses while the rigorous proof lives
elsewhere; do not add a generic proof-token wrapper merely to discharge them.

When a theorem is expected to mature into a proof, record the target as a local
PhysicsLogic declaration through `replacementTarget : Option Lean.Name`.
External repository names belong in prose documentation and compatibility
notes, not in the formal dependency graph.

For Grassmann-valued constructions, use the target value type directly:

- Berezinians live in `EvenSubalgebra G`, not `ℂ`.
- Fermionic field-redefinition data stores a `Λ⁰` Berezinian.
- Fermionic or mixed boson/fermion actions use `GradedActionFunctional`.
- Path-integral insertions and weights use `GradedPathIntegralData.evenIntegrand`
  before any projected complex integration.
- A complex scalar weight is obtained only through `BerezinianWeightProjection`.

This keeps PhysicsLogic standalone while making later theorem-import bridges
mechanical rather than architectural rewrites.
