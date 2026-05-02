# Appendix C: Path integral quantization of gauge theories

- Status: extraction complete; physics-interface hardening in progress
- Source page start: 672
- Source files: `references/stringbook/string notes.tex`, `references/stringbook/string notes.pdf`, `references/stringbook/stringrefs.bib`
- Draft Lean target: `PhysicsLogic/QFT/BV/*`, `PhysicsLogic/QFT/PathIntegral/*`

## Reading Summary
- Derives Faddeev-Popov gauge fixing by inserting a gauge-slice delta functional and determinant, with explicit gauge-group Haar-measure treatment.
- Clarifies the gauge-orbit volume factor and the normalization by `vol(G)` in gauge-invariant path integrals.
- Develops BV quantization for general gauge algebras, including open/on-shell closure and field-dependent structure functions.
- Expands the BV master equation order-by-order in ghost number and identifies the corresponding gauge invariance/Jacobi closure conditions.
- Shows BRST recovery as a special off-shell-closed case and discusses preservation of the quantum BV master equation under Wilsonian mode splitting.

## Candidate Formalization Units
- `GaugeOrbitQuotientPathIntegral`: path-integral quotient by gauge-group volume.
- `FaddeevPopovGaugeSliceData`: gauge condition, FP determinant, and Haar measure interfaces.
- `BVMasterEquationExpansionData`: typed hierarchy of closure/Jacobi constraints from BV master equation.
- `BVGaugeFixingFromFermionData`: derivation of gauge-fixed action from gauge-fixing fermion data.
- `WilsonianBVCoarseGraining`: stability of BV master consistency under integrating out high modes.

## Formalization Progress
- Implemented in `PhysicsLogic/QFT/BV/BatalinVilkovisky.lean`:
  `GaugeOrbitQuotientPathIntegral`, `FaddeevPopovGaugeSliceData`,
  `BVMasterEquationExpansionData`, `BVGaugeFixingFromFermionData`,
  `WilsonianBVCoarseGraining`.
- Physics-interface hardening in
  `PhysicsLogic/QFT/BV/BatalinVilkovisky.lean` now rejects Appendix-C
  source/support-discharge exports:
  - BV gauge-fixing independence is represented by
    `BVGaugeFixingHomotopy` plus the open
    `BVStokesGaugeIndependenceFrontier`, with exact gauge-fixed
    differences stated through the general `BVExact` predicate.
  - FP slice regularity is explicit in
    `RegularFaddeevPopovGaugeSliceData`, and constant nonzero Jacobian data
    proves regularity by `constantFaddeevPopovGaugeSlice_regular`.
  - Gauge-orbit quotient data carries a positive group volume and the
    explicit `vol(G) * normalization = 1` relation needed by the
    path-integral quotient.
  - BV master-equation hierarchy, BRST recovery, and Wilsonian BV preservation
    are fields on explicit data structures until concrete BV calculations
    derive them.

## Source/Support Boundaries
- Retired as source/support discharge targets:
  `bvGaugeIndependence`, `bvFaddeevPopovGaugeSliceRegular`,
  `bvMasterEquationClosureHierarchy`, `bvGaugeFixingFermionRecoversBrst`, and
  `bvWilsonianMasterEquationPreserved`.

## Subsections
- [x] C.1 The Faddeev-Popov ansatz (p.672)
- [x] C.2 Batalin-Vilkovisky quantization of gauge theory (p.673)

## Subsubsections
- (none listed in TOC)

## Extraction Checklist
- [x] Definitions and notation captured
- [x] Main claims and equations extracted
- [x] Dependency chain to prior sections identified
- [x] Candidate Lean declarations drafted
- [x] Source/support boundaries triaged for typed Lean migration
