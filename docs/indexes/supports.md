# Supports Index

Support and assumption metadata lives in:
- `PhysicsLogic/Assumptions.lean`
- `PhysicsLogic/PaperLogic/Support.lean`
- `PhysicsLogic/MathSupport/`

Important current policy:
- `SourceClaim` and `SourceClaimFor` are the preferred source/literature input
  boundaries when a stable support id and proposition must travel together.
- Mathematical debt is classified separately from irreducible physics premises.
- Support boundaries should be direct hypotheses, law-bearing fields, typed
  source claims, or registry entries with replacement targets, not theorem
  pass-through wrappers.
- Mathlib-backed support should be preferred over local placeholder records.
