# 2D CFT Lane (`PhysicsLogic/QFT/CFT/TwoDimensional`)

This folder contains physics-first interface modules for two-dimensional CFT.
Declarations encode reusable law-bearing CFT structures, formula substrate, and
theorem targets; source/provenance data remains subordinate to those interfaces.

## Modules
- `Virasoro.lean`: Virasoro algebra interfaces and basic highest-weight data.
- `OPE.lean`: operator-product expansion interfaces and consistency placeholders.
- `ConformalBlocks.lean`: BPZ/Virasoro-block interfaces and recursion package.
- `ModularInvariance.lean`: torus partition and modular-constraint interfaces.
- `Examples.lean`: reference examples (free boson, Ising, Liouville summaries).
- `DefectsOrbifolds.lean`: defect fusion, orbifold construction, and Narain data.
- `SigmaModels.lean`: NLSM Weyl-anomaly conditions, Buscher duality, and Liouville/coset interfaces.
- `ConformalManifolds.lean`: exactly-marginal conformal-manifold packages (including orbifold `C^2/Z_k` counting, Zamolodchikov metric normalization, `k=2` fixed-point distinction, and D1-D5/AdS3-CFT2 conformal-manifold and symmetric-orbifold loci).
- `CurrentAlgebras.lean`: AdS3 `SL(2,R)` WZW/spectral-flow/representation-window/mass-shell interfaces, plus `(NS,NS)` worldsheet matter-SCFT, affine-level-shift, spin-field/GSO constraints, supersymmetric `hatSL(2)_k` spectral-flow automorphism, NSNS superstring mass-shell/BPS packages, and mixed `(NS,NS)`/`(R,R)` deformation with explicit `mu`/`k` definition (`mu=g_B Q5/K5`, `k=K5`), long-string threshold/discretization transition, pulsating turning-point relation (`r0` maximal, `dot r=0`, `Delta(r0)`), pulsating integral-quantization unit, compositional Bohr-Sommerfeld package, compositional reconstruction package for the small-`mu` circular-pulsating spectrum from `mu`/`k` + Bohr-Sommerfeld units, pulsating-spectrum shift, pulsating-threshold pole relation (`n=k/4`, `Delta=k/2` in NSNS), RR-deformation SFT recursion, explicit `W^(1)⊗W^(1)` two-string-bracket structure, second-order RR-SFT compositional package tied to finite-`k` bracket vanishing, four-point mass-shift, RR-spectrum-from-second-order package, pulsating/mass-shift consistency package (matching semiclassical `Delta(mu)` with RR `delta m^2` relation), finite-`k` WZW four-point reduction, finite-`k` WZW OPE-constant packages, compositional RR-spectrum correction package assembling SFT/bracket/reduction/OPE units into the mass-shift law, and end-to-end semiclassical/quantum match packages via both general RR-compositional and second-order-RR-SFT-derived routes.
- `Superconformal.lean`: `(1,1)`, `(2,2)`, `N=1,2,4` superconformal algebra interfaces.
- `BoundaryCFT.lean`: boundary-state, Cardy-channel, and free-field BCFT interfaces.

## Notes
- Section-19 orbifold-conformal-manifold content is shared with
  `PhysicsLogic/StringTheory/GeometricSingularities.lean`. The old
  `PhysicsLogic/StringTheory/SingularityCFTBridge.lean` wrapper module has been
  deleted, so new cross-lane content should land as formulas, typed
  dictionaries, or theorems in the underlying string/CFT modules.
- This lane avoids chapter-order mirroring; modules are grouped by reusable CFT
  physics structures.
