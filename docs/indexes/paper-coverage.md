# Paper Coverage Index

Date: 2026-05-03

Coverage is intentionally conservative.  A paper benchmark is mature only when
the Lean file captures the logical structure of the argument, not merely a list
of section claims.  Current paper records must expose nonempty
`argumentChain`, `argumentLedger`, `mainConclusionTheorem`,
`derivationTheorems`, `contentBoundaries`, `theoremInventory`, and
`requiredLedgers`.  Coverage status must distinguish proof-bearing content
from typed argument shape.

Current status:

| Paper file | Status | Main blocker before promotion |
| --- | --- | --- |
| `Bell.lean` | Strongest proof-bearing benchmark. | Keep the CHSH theorem surface reconstructible from Lean signatures, premises, and typed ledger entries. |
| `WittenConstraints.lean` | Argument-shape benchmark with explicit supplied-content boundaries. | Must reconstruct Witten's index calculation from Lean declarations: true SUSY oscillator/index data, SU(N) `T^3` sector count, regulator preservation, analytic control, and continuum/vacuum bridge. The current `gaugeRank` route is classified as supplied content. |
| `WeinbergWitten.lean` | Theorem-carrier benchmark with reusable S-matrix content split into QFT. | Current branch derivations, selected current/tensor modes, and forward-limit bridge use still need to be completed. |
| `AMPS.lean` | Theorem-carrier stress test for black-hole information logic. | Needs full misconception/source coverage review before being called source-faithful. |
| `Coleman2D.lean` | Builds without `sorry`; theorem-carrier benchmark with ledger. | Logical coverage remains narrower than a full source-paper reconstruction. |
| `cTheorem.lean` | Builds without `sorry`; theorem-carrier benchmark with ledger. | Logical coverage remains narrower than a full source-paper reconstruction. |
| `Kolmogorov.lean` | Paper-logic harness and theorem-carrier surface. | Needs source-faithful dependency review and stronger source-to-theorem coverage. |
| `VafaWitten.lean` | Useful gauge/SUSY stress test with ledger. | Needs fuller typed source argument map and positivity-to-parity bridge review. |

No row above should be read as "paper complete" unless the Lean declarations
alone expose the argument chain and nonempty ledgers required by `papers.md`.

Coverage debt:

- Removed Glimm-Jaffe, Phi4_2D, and Charge4eTSC-style paper experiments should
  not count as active coverage until restored with the current paper benchmark
  standard.
- New paper files should start with a reader reconstruction record and a typed
  ledger, even if the status is honestly failing.
