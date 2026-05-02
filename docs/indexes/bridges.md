# Bridges Index

Bridge schemas live in:
- `PhysicsLogic/PaperLogic/Bridge.lean`
- framework-specific bridge files such as string/QFT correspondence modules.

Bridge records should state:
- source and target frameworks,
- transported structures,
- validity conditions,
- information loss or non-equivalence,
- support tokens or imported theorem boundaries.

They should not be metadata-only adapters.  A bridge used by a paper benchmark
must expose the typed structures and laws that let a reader follow the argument
without relying on explanatory prose.
