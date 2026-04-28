# StringTheory Module

This folder contains non-Papers core interfaces extracted from the string-book
program, organized by physics lanes rather than chapter order. The intent is
architectural clarity, not full mathematical rigor.

## Files
- `Prologue.lean`: theorem-bearing Section-01 prologue substrate: asymptotic
  observable interfaces, a Weinberg-Witten compatibility target, and explicit
  large-`N` flux-string `1/(N+1)` amplitude suppression derivations.
- `QuantumGravityInterface.lean`: quantum-gravity motivation layer and large-N string viewpoint.
- `Worldsheet.lean`: worldsheet and effective-string interfaces.
- `EffectiveString.lean`: Section-02 effective-string substrate with NG/Polyakov
  action interfaces, folded rotating closed-string `E^2 = 4πTJ` derivation, and
  bosonic Weyl-criticality `D=26` theorem from `c_total = D - 26`.
- `Quantization.lean`: aggregator for bosonic and type-II quantization lanes.
- `BosonicQuantization.lean`: theorem-bearing Section-03 bosonic substrate:
  square-zero BRST closed/exact submodules, the BRST cohomology quotient setoid,
  exact-implies-closed, integer level matching from the Siegel-level mismatch,
  closed bosonic tachyon/massless mass-shell computations, and positive
  oscillator-level mass spacing.
- `SuperstringQuantization.lean`: theorem-bearing Section-06 RNS substrate: central-charge accounting for the `D=10` criterion, NS/R massless level arithmetic, picture-number shift, type-II GSO chirality, closed RNS level-zero mass criterion, and square-zero BRST cohomology algebra.
- `Backgrounds.lean`: theorem-bearing Section-03 background substrate:
  componentwise beta/EOM identification, flat finite-coordinate zero-beta
  consistency, and `c=1` lightlike mass-shell derivations.
- `SuperstringGeneralBackgrounds.lean`: Section-09 interfaces for general NSNS backgrounds, Calabi-Yau `(2,2)` sigma-model structure, Green-Schwarz `kappa`-symmetric formulations, and type-II superspace torsion/`H` constraints.
- `PerturbativeScattering.lean`: perturbative worldsheet/moduli, ghost anomaly, plumbing-fixture factorization, and tree/loop scattering interface packages.
- `SuperstringPerturbation.lean`: Section-07 interfaces for supermoduli gauge-fixing, SRS reparameterization invariance, odd-moduli/Berezinian integration, superstring plumbing-unitarity, and PCO/spurious-singularity/vertical-integration packages.
- `SuperstringExplicitComputations.lean`: Section-08 interfaces for explicit tree/loop superstring amplitudes (NSNS and RR), spin-structure/PCO prescriptions, higher-genus ghost correlator formulas, and higher-loop vacuum/coupling-function constraints.
- `ClosedStringFieldTheory.lean`: off-shell closed-string field space, Siegel-gauge 1PI structure, classical bracket EOM, and background-independence interfaces.
- `SuperstringFieldTheory.lean`: Section-10 interfaces for closed super-SFT NS/R field space, off-shell/1PI/BV structures, Ramond-picture control, RR kinetic matching, and super-SFT field-equation/pp-wave solution packages.
- `HeteroticStringTheory.lean`: Section-11 interfaces for heterotic worldsheet/GSO/spectrum structure, perturbative/effective couplings, non-BPS mass renormalization, background `(0,1)` sigma-model anomalies, Calabi-Yau gauge-bundle/Strominger conditions, and quantum-corrected FI/vacuum packages.
- `DBranes.lean`: Section-12 interfaces for bosonic/type-II/non-BPS D-brane boundary conditions and boundary states, open-string spectra, Chan-Paton gauge enhancement, intersecting ND sectors, and D-branes-at-angles stability/BPS conditions.
- `DBraneDynamicsBosonic.lean`: Section-13 interfaces for open+closed perturbation with boundaries, disc and cylinder amplitude structure, D-brane DBI effective dynamics, graviton/dilaton exchange matching, and `c=1` ZZ/FZZT long-string sectors.
- `DBraneDynamicsTypeII.lean`: Section-14 interfaces for open+closed type-II perturbation, disc/cylinder D-brane amplitudes, kappa-symmetric BPS effective actions, RR charge quantization, wrapped-brane supersymmetry, non-Abelian stacked-brane theory, and D0/BFSS dynamics.
- `OpenStringFieldTheory.lean`: Section-15 interfaces for classical/quantum open string field theory, cubic star-algebra dynamics, tachyon condensation and `KBc`/analytic solutions, marginal and rolling-tachyon deformations, Erler-Maccaferri background-independence constructions, and open+closed (super)SFT BV packages.
- `DInstantons.lean`: Section-16 interfaces for D-instanton transseries/moduli integration, `c=1` ZZ and type-IIB D(-1) sectors, open+closed-SFT zero-mode gauge treatment, normalization extraction, and multiple-instanton IKKT scaling packages.
- `TypeIOrientifolds.lean`: theorem-bearing Section-17 substrate for unoriented/type-I one-loop topology bookkeeping, the type-I RR projection, O9/D9 tadpole cancellation, the `SO(32)` Chan-Paton dimension consequence, O9/two-O8 charge conservation, and the non-BPS D0 D0-D9 flavor count induced by tadpole cancellation.
- `Dualities.lean`: Section-18 interfaces for non-perturbative dualities across heterotic/type-I, NS5 sectors, type-IIB S-duality and `(p,q)` states, black-brane dictionaries, D7/F-theory, M-theory and heterotic-M-theory maps, and massive-IIA/D8 structures.
- `GeometricSingularities.lean`: Section-19 interfaces for NS5/Taub-NUT orbifold duality, orbifold conformal manifolds and fractional branes, DSLST coset/Liouville structures, conifold transitions and worldsheet instantons, and M-theory orbifold/`G_2` singularity moduli packages.
- `SingularityCFTBridge.lean`: cross-lane interfaces tying Section-19 orbifold/DSLST/conifold inputs to established 2D-CFT packages (orbifold modularity, gauged-WZW/coset flow, cigar-Liouville mirror, NLSM Weyl-anomaly conditions).
- `Conventions.lean`: theorem-bearing Appendix-A convention formulas for string/gravity couplings, D-brane tensions, genus coupling shifts, and the M2/M5 tension dictionary.
- `Anomalies.lean`: theorem-bearing Appendix-O anomaly substrate: type-IIB 12-form coefficient cancellation, type-I/heterotic dimension-496 factorization, and the Green-Schwarz counter-variation formula.
- `Holography.lean`: AdS/CFT scalar, current, stress-tensor, Witten-diagram, and Mellin-amplitude interfaces.
- `AdSCFT.lean`: Section-20 AdS/CFT interfaces for decoupling limits, parameter map, Coulomb branch, operator/state map, spectra, giant gravitons, and thermodynamics.
- `MTheoryHolography.lean`: Section-21 interfaces for M2/M5 near-horizon duals, 3D `N=8` SYM/ABJM structure, and 6D `(0,2)` SCFT compactification packages.
- `AdS3CFT2.lean`: Section-22 interfaces for D1-D5/AdS3-CFT2 moduli and decoupling, AdS3 WZW/spectral-flow spectra, and mixed `(NS,NS)`/`(R,R)` flux deformation packages including explicit `mu`/`k` definition (`mu=g_B Q5/K5`, `k=K5`), long-string threshold/discretization transition, pulsating turning-point relation (`r0` maximal, `dot r=0`, `Delta(r0)`), pulsating integral-quantization unit, compositional Bohr-Sommerfeld package, compositional reconstruction package for the small-`mu` pulsating spectrum from `mu`/`k` + Bohr-Sommerfeld units, pulsating-threshold pole relation (`n=k/4`, `Delta=k/2` in NSNS), RR-deformation SFT recursion, explicit `W^(1)⊗W^(1)` two-string-bracket structure, second-order RR-SFT compositional package tied to finite-`k` bracket vanishing, four-point mass-shift extraction, RR-spectrum-from-second-order package, pulsating/mass-shift consistency package (matching semiclassical `Delta(mu)` with RR `delta m^2` relation), finite-`k` WZW reduction constraints, finite-`k` WZW OPE-constant normalization data, compositional RR-spectrum correction package assembling SFT/bracket/reduction/OPE units into the mass-shift law, and end-to-end semiclassical/quantum match packages via both general RR-compositional and second-order-RR-SFT-derived routes.
- `AdS3CFTBridge.lean`: cross-lane interfaces tying Section-22 D1-D5 conformal-manifold/symmetric-orbifold source packages and AdS3 WZW/spectral-flow/worldsheet/GSO/supersymmetric-NSNS mass-shell/mixed-flux/mu-k-definition/long-string-transition/pulsating-turning-point/pulsating-integral-quantization/pulsating-bohr-sommerfeld/pulsating-compositional-reconstruction/pulsating-threshold/SFT-mass-shift/pulsating-mass-shift-consistency/finite-`k`-reduction/OPE-constant/two-string-bracket/sft-second-order-compositional/RR-spectrum-compositional-correction/RR-spectrum-from-second-order/semiclassical-quantum-match/semiclassical-quantum-match-from-second-order packages to shared QFT 2D-CFT modules using established package evidence rather than raw assumption parameters.
- `AdS5Integrability.lean`: Section-23 interfaces for planar `N=4` spin-chain integrability, BMN/pp-wave mapping, centrally extended magnon kinematics, S-matrix crossing/dressing constraints, BES cusp relations, and Bethe-Yang/bound-state packages.
- `AdS5MirrorTBAQSC.lean`: Section-24 interfaces for mirror double-Wick kinematics, finite-volume mirror TBA/Y-system, wrapping corrections (including Konishi), and the `Pmu` quantum spectral curve with weak-coupling and small-spin limits.
- `WilsonLinesConfinement.lean`: Section-25 interfaces for Maldacena-Wilson lines, cusp/bremsstrahlung observables, Witten and Sakai-Sugimoto holographic QCD packages, and Klebanov-Witten/Tseytlin/Strassler conifold-cascade confinement data.
- `MatrixTheory.lean`: finite-matrix BFSS substrate with derived commutator-potential theorems for separated diagonal D0 backgrounds and a concrete noncommuting two-D0 test configuration.
- `Core.lean`: lane-level aggregator.

Source modules currently backing those lanes:
- `Prologue.lean`
- `EffectiveString.lean`
- `BosonicQuantization.lean`
- `SuperstringQuantization.lean`
- `Backgrounds.lean`
- `SuperstringGeneralBackgrounds.lean`
- `PerturbativeScattering.lean`
- `SuperstringPerturbation.lean`
- `SuperstringExplicitComputations.lean`
- `ClosedStringFieldTheory.lean`
- `SuperstringFieldTheory.lean`
- `HeteroticStringTheory.lean`
- `DBranes.lean`
- `DBraneDynamicsBosonic.lean`
- `DBraneDynamicsTypeII.lean`
- `OpenStringFieldTheory.lean`
- `DInstantons.lean`
- `TypeIOrientifolds.lean`
- `Dualities.lean`
- `GeometricSingularities.lean`
- `SingularityCFTBridge.lean`
- `Conventions.lean`
- `Anomalies.lean`
- `Holography.lean`
- `AdSCFT.lean`
- `MTheoryHolography.lean`
- `AdS3CFT2.lean`
- `AdS3CFTBridge.lean`
- `AdS5Integrability.lean`
- `AdS5MirrorTBAQSC.lean`
- `WilsonLinesConfinement.lean`
- `MatrixTheory.lean`

## Conventions
- Source-facing string packages are temporary gap boundaries only; lanes such as
  `EffectiveString.lean`, `Conventions.lean`, and `Anomalies.lean` retire them
  once explicit formulas and theorems exist.
- Remaining source-facing string packages are discharged through
  `StringSourceClaim` evidence with aligned support ids and statements.
- Cross-lane bridge builders consume established package propositions directly;
  they must not introduce raw `PhysicsAssumption` parameters.
- Avoid hidden assumptions and raw-string assumption labels.
- Keep declarations composable so they can later be linked to deeper QFT/GR/CFT modules.
- Encode worldsheet diffeomorphism/reparameterization invariance explicitly in
  data structures rather than treating worldsheet points as fixed coordinates.
- Treat string/QFT actions as configuration-space functionals; use complex-valued
  codomains for general quantum/path-integral interfaces.
