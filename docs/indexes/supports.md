# Supports Index

Support and assumption metadata lives in:
- `PhysicsLogic/Assumptions.lean`
- `PhysicsLogic/PaperLogic/Support.lean`
- `PhysicsLogic/MathSupport/`

Important current policy:
- `PhysicsAssumption` is a real proof-carrying token, not an erased abbrev.
- Mathematical debt is classified separately from irreducible physics premise.
- Mathlib-backed support should be preferred over local placeholder records.
