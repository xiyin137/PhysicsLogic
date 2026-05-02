# String Book Incorporation Roadmap

## Objective
- Translate the 850-page string book into incremental, auditable `PhysicsLogic` formal content.
- Keep extraction and formalization decoupled:
  - extraction/analysis artifacts live in `docs/stringbook/`
  - Lean formalization lands in `PhysicsLogic/StringTheory/` and existing modules as needed.
- Organize implementation by physics lanes (not by chapter order):
  - see `docs/stringbook/physics-organization.md`.

## Source Inputs
- `references/stringbook/string notes.tex`
- `references/stringbook/string notes.pdf`
- `references/stringbook/stringrefs.bib`
- Mathematica notebooks under:
  - `references/stringbook/Code repository/`
  - `references/stringbook/figures/`
- Appendix routing map:
  - `docs/stringbook/appendix-qft-crosswalk.md`

## Workflow Per Unit
1. Pick one unit from `reading-index.md` (one section or appendix).
2. Complete the corresponding note template in `docs/stringbook/notes/`.
3. Extract:
   - definition inventory
   - claim inventory (theorems/propositions/equations)
   - dependency chain to earlier units
   - candidate support/source boundaries and whether they need a stable support id.
4. Implement Lean artifacts:
   - minimal declarations in `PhysicsLogic/StringTheory/` (or existing topical modules)
   - explicit source/literature inputs via `SourceClaim` or `SourceClaimFor`
     when a proposition is imported from the book rather than derived locally
5. Run checks:
   - `lake build PhysicsLogic.StringTheory`
   - `lake build PhysicsLogic`
   - `lake build PhysicsLogicTest`
   - `scripts/audit_physicslogic.sh --skip-build` after a successful build
6. Record completion status + unresolved blockers in the unit note.

## Delivery Phases

### Phase 1: Foundations
- Sections 1-5
- Appendices B, D, E, F
- Goal: worldsheet basics, BRST/BV core vocabulary, perturbative amplitude backbone.
- QFT linkage focus:
  - B/C -> `QFT/PathIntegral`, `QFT/BV`
  - D/E/F -> `QFT/Wightman`, `QFT/CFT`

### Phase 2: Superstring Formalism
- Sections 6-10
- Appendices J, L, M, N
- Goal: superstring state spaces, GSO/BRST structure, supermoduli/PCO formal interfaces.
- QFT linkage focus:
  - J/K-style conformal algebra infrastructure -> `QFT/CFT/TwoDimensional`
  - L/M/N interfaces -> `Symmetries`, `QFT`, `GeneralRelativity`

### Phase 3: Branes and SFT
- Sections 11-16
- Appendices O, P
- Goal: D-brane/open-string/SFT structures and anomaly-aware assumptions.
- QFT linkage focus:
  - O -> anomaly handling in `QFT/PathIntegral`, `QFT/BV`
  - P -> boundary/operator data in `QFT/CFT`, `QFT/TQFT`

### Phase 4: Dualities and Geometry
- Sections 17-19
- Appendices H, I, K
- Goal: orientifolds, non-perturbative dualities, singularity transitions, geometric correspondences.
- QFT linkage focus:
  - H/I/K -> defects/orbifolds/RG into `QFT/CFT` and `QFT/RG`

### Phase 5: Holography and Integrability
- Sections 20-26
- Appendices Q, R, A, C, G
- Goal: AdS/CFT dictionary, integrable systems interfaces, matrix-model/holographic kinematics.
- QFT linkage focus:
  - Q/R/C/G -> `QFT/Euclidean`, `QFT/CFT`, and holographic kinematics interfaces

## Quality Gates
- No `axiom` declarations.
- No raw string-literal support IDs when a stable support id is required.
- No non-Papers vacuous placeholders (`∃ ..., True`, `: True`, `→ True`).
- Every appendix `A`-`R` must stay mapped to existing modules with aggregator
  reachability tracked in `docs/stringbook/appendix-import-status.md`.
- New source inputs must name the proposition they supply.  Use a direct theorem
  hypothesis, a law-bearing field, or `SourceClaimFor` with an aligned support
  id; do not add package wrappers that merely say a source was "used."
