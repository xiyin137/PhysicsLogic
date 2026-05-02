# Paper Coverage Index

Coverage is intentionally conservative.  A paper benchmark is mature only when
the Lean file captures the logical structure of the argument, not merely a list
of section claims.

Current status:

| Paper file | Status | Main blocker before promotion |
| --- | --- | --- |
| `Bell.lean` | Strongest proof-bearing benchmark. | Continue keeping the CHSH theorem surface reconstructible from Lean signatures and premises. |
| `WittenConstraints.lean` | Partial argument-map benchmark. | Must reconstruct Witten's index calculation from Lean declarations: true SUSY oscillator/index data, SU(N) `T^3` sector count, and continuum/vacuum bridge. |
| `WeinbergWitten.lean` | Theorem-carrier benchmark with reusable S-matrix content split into QFT. | Current branch derivations and forward-limit bridge use still need to be completed. |
| `AMPS.lean` | Theorem-carrier stress test for black-hole information logic. | Needs full misconception/source coverage review before being called source-faithful. |
| `Coleman2D.lean` | Builds without `sorry`; theorem-carrier benchmark. | Logical coverage remains narrower than a full source-paper reconstruction. |
| `cTheorem.lean` | Builds without `sorry`; theorem-carrier benchmark. | Logical coverage remains narrower than a full source-paper reconstruction. |
| `Kolmogorov.lean` | Paper-logic harness and theorem-carrier surface. | Needs source-faithful dependency review. |
| `VafaWitten.lean` | Useful gauge/SUSY stress test. | Needs fuller typed source argument map. |

No row above should be read as "paper complete" unless the Lean declarations
alone expose the argument chain and nonempty ledgers required by `papers.md`.
