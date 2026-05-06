# Paper Coverage Index

Date: 2026-05-06

Coverage is intentionally conservative.  A paper benchmark is mature only when
the Lean file captures the logical structure of the argument and honestly says
whether the paper's computation is proved or supplied.  Current paper records
must expose nonempty
`argumentChain`, `argumentLedger`, `mainConclusionTheorem`,
`derivationTheorems`, `contentBoundaries`, `theoremInventory`, and
`requiredLedgers`.  Coverage status must distinguish proof-bearing content
from typed argument shape.

Current status:

Paper promotion now also depends on the source-aligned foundation plan in
`docs/indexes/foundational-source-design.md`.  A benchmark that needs
mechanics, fluids, entropy, ensembles, response, phase-transition, or RG
content should consume domain interfaces built from the local lecture notes,
or it must keep the relevant computation classified as supplied, external, or
shape-only.

| Paper file | Content status | Shape status | Main blocker before promotion |
| --- | --- | --- | --- |
| `Bell.lean` | Content-bearing for the finite CHSH benchmark. | Passing reader record. | Keep the CHSH theorem surface reconstructible from Lean signatures, premises, typed ledger entries, and `derivedInLean` content boundaries. |
| `WeinbergWitten.lean` | Partly content-bearing: vector/tensor rotation-mode bounds, `J^0`/`T^{00}` component-selector reductions, current energy-mode nonzero extraction from charge normalization, stress `T^{00}` nonzero extraction from on-shell momentum normalization, and both no-go consequences from typed forward-limit clients are derived; component client construction remains source-boundary content. | Partially reconstructible. | Derive the analytic/local-QFT construction of the current and stress component forward-limit clients, then promote beyond partial only after those client data are no longer supplied. |
| `WittenConstraints.lean` | Shape-only for Witten's no-breaking consequence; the raw `T^3` flat-holonomy quotient, an abelian quotient sanity theorem in the gauge module, and the quantized-sector source boundary are now exposed, but the SU(N) index computation is not derived. | Failing reader record with explicit supplied-content boundaries, including the flat-torus quantization boundary that must precede any `gaugeRank` count. | Must reconstruct Witten's index calculation from Lean declarations: true SUSY oscillator/index data, SU(N) `T^3` sector count/dual-Coxeter computation, regulator preservation, analytic control, and continuum/vacuum bridge. The current `gaugeRank` route remains supplied content. |
| `AMPS.lean` | Shape-only: Page theorem, EFT/no-drama, and information-theoretic premises are supplied setup fields or assumptions. | Partially reconstructible. | Needs theorem-bearing Page/information content or explicit long-term source-boundary status before any content-bearing claim. |
| `Coleman2D.lean` | Mostly shape-only, with a real library reduction over supplied Goldstone/IR hypotheses. | Partially reconstructible. | Needs theorem-bearing Goldstone/IR-fluctuation content for a full Coleman/Mermin-Wagner reconstruction. |
| `cTheorem.lean` | Shape-only for monotonicity content. | Partially reconstructible. | Needs theorem-bearing RG monotonicity or a stable external-mathematics boundary before promotion. |
| `Kolmogorov.lean` | Partly content-bearing: K41 dimensional exponent equations for second-order structure functions, third-order dimensional powers, and one-dimensional spectra are solved in Lean; the active derivation keeps the exponents free until those equations force `2/3` and `-5/3`, then derives the four-fifths coefficient from a shared `FluidMechanics` Karman-Howarth radial-balance/inertial-limit record plus mean-dissipation normalization and a paper-local residual-identification boundary. | Partially reconstructible. | Needs theorem-bearing statistical construction of the inertial-range similarity laws, derivation of the Karman-Howarth radial flux balance, residual-vanishing limits, mean-dissipation normalization, and high-Reynolds hypotheses before promotion; the shared fluid records are now visible dependencies, not yet derived content. |
| `VafaWitten.lean` | Shape-only for parity/positivity content. | Partially reconstructible. | Needs fuller typed source argument map and theorem-bearing positivity-to-parity bridge review. |

No row above should be read as "paper complete" unless the Lean declarations
alone expose both the argument chain and the relevant computation.  A benchmark
with good ledgers but non-derived content boundaries is useful scaffolding, not
a proof-bearing paper encoding.

Coverage debt:

- Removed Glimm-Jaffe, Phi4_2D, and Charge4eTSC-style paper experiments should
  not count as active coverage until restored with the current paper benchmark
  standard.
- New paper files should start with a reader reconstruction record and a typed
  ledger, even if the status is honestly failing.
