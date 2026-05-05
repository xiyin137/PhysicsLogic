# Papers Index

`PhysicsLogic/Papers/` is a benchmark area, not the library spine.

Standard:
- A paper file is satisfactory only when the logic of the paper can be
  reconstructed from Lean declarations alone: theorem signatures, typed
  argument-chain records, dependency-aware argument ledgers, claim
  dependencies, support ids, theorem inventories, and faithfulness ledgers.
- Docstrings, summaries, notes, and prose metadata may orient a reader, but
  they do not count as reconstruction evidence.
- Every active benchmark must expose at least one reader-reconstruction record
  with nonempty `argumentChain`, `argumentLedger`, `theoremInventory`, and
  `requiredLedgers`.  Empty ledgers mean the file is only a theorem or
  metadata carrier, not a finished paper-logic interface.
- Reusable physics definitions discovered while reconstructing a paper belong
  in domain modules; `Papers/` may keep paper-specific argument maps and
  source/gap ledgers.

Active benchmarks:
- `Bell.lean`
- `AMPS.lean`
- `Coleman2D.lean`
- `VafaWitten.lean`
- `cTheorem.lean`
- `Kolmogorov.lean`
- `WeinbergWitten.lean`
- `WittenConstraints.lean`

Deprecated or archived paper experiments are ignored outside the active
library build.
