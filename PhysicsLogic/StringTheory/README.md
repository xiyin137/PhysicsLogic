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
- `SuperstringGeneralBackgrounds.lean`: Section-09 formula substrate for NS/R
  picture bookkeeping, NSNS deformation weights and action coefficients,
  Calabi-Yau free-field central charge and supersymmetry counts, flat-`B`
  instanton phases, Green-Schwarz BPS/light-cone counts, and superspace
  torsion/`H` signs. Arithmetic checks over these definitions are local
  examples; exported theorem content is limited to closed NSR sector
  picture-bookkeeping facts.
- `PerturbativeScattering.lean`: Section-04 perturbative-scattering formula
  substrate for moduli counts, ghost-number selection, Beltrami/contour and BRST
  boundary predicates, plumbing coordinates, tree-channel denominators, sphere
  normalization, Virasoro-Shapiro kinematics, torus measures, and `c=1` thermal
  density. Arithmetic checks over these definitions are local examples, not
  exported physics theorems.
- `SuperstringPerturbation.lean`: Section-07 formula substrate for
  spin-structure counts, supermoduli even/odd dimensions, PCO counts, diagonal
  Berezinians, NS plumbing coordinates, regulated propagators, beta-gamma
  zero-mode determinants, PCO differential insertions, and vertical-integration
  endpoint data. Arithmetic checks over these definitions are local examples;
  exported theorem content is limited to reusable parity, picture-balance,
  cylinder-positivity, denominator, and PCO-contour coherence facts.
- `SuperstringExplicitComputations.lean`: Section-08 law structures for explicit tree/loop superstring amplitudes (NSNS and RR), spin-structure/PCO prescriptions, higher-genus ghost correlator formulas, and higher-loop vacuum/coupling-function constraints. The old package predicate layer is retired.
- `ClosedStringFieldTheory.lean`: theorem-bearing Section-05 substrate for
  closed-string kinematic kernels, off-shell cycle dimensions, scalar
  BRST/exterior cancellation, Siegel propagator composition, 1PI action
  evaluation, classical bracket-cancellation solutions, the massless field
  dictionary, and the identity background-independence map. The old source-claim
  package layer is retired.
- `SuperstringFieldTheory.lean`: theorem-bearing Section-10 substrate for
  closed super-SFT NS/R kinematic kernels, off-shell chain/PCO bookkeeping, NS
  plumbing additivity, picture-adjusted propagator zero preservation, finite
  Ramond-tower cutoff bounds, BV residual cancellation, RR kinetic positivity,
  flat-bracket homotopy cancellation, and pp-wave residual cancellation. The old
  source-claim package layer is retired.
- `HeteroticStringTheory.lean`: Section-11 law structures for heterotic worldsheet/GSO/spectrum structure, perturbative/effective couplings, non-BPS mass renormalization, background `(0,1)` sigma-model anomalies, Calabi-Yau gauge-bundle/Strominger conditions, and quantum-corrected FI/vacuum data. The old package predicate layer is retired.
- `DBranes.lean`: Section-12 substrate for bosonic/type-II/non-BPS D-brane
  boundary splits, boundary-state reflection signs, open-string mass-shell
  formulas, Chan-Paton diagonal/off-diagonal mode counting, stretched-string
  masses, BPS supercharge/RR-charge bookkeeping, brane-antibrane normalization
  data, intersecting ND-sector masses, and angle-dependent criteria. Exported
  theorem content is limited to reusable split/sign/tachyonicity/coincidence
  and Chan-Paton facts; formula-unfolding checks are local examples. The old
  source-claim package layer is retired.
- `DBraneDynamicsBosonic.lean`: Section-13 formula substrate for open+closed
  moduli-dimension plumbing, disc tachyon normalization, Chan-Paton mode counts,
  bosonic D-brane tension/T-duality/DBI gauge formulas, graviton-dilaton
  exchange coefficients, and `c=1` ZZ/FZZT long-string energy formulas.
  Formula-unfolding checks are local examples, not exported physics theorems.
  The old source-claim package layer is retired.
- `DBraneDynamicsTypeII.lean`: Section-14 formula substrate for boundary
  supermoduli/spin-structure counts, open-closed normalization denominators,
  disc Yang-Mills and `alpha'^2 F^4` coefficients, BPS cylinder terms, RR Dirac
  pairing, Type-IIA/IIB coupling formulas, BIon/F1 densities,
  stretched-string masses, and leading D0/BFSS kinetic and scattering terms.
  Only the non-arithmetic boundary-supermoduli shift remains exported as a
  theorem; formula rescalings are local examples. The old source-claim package
  layer is retired; full kappa-symmetric DBI/WZ, wrapped-calibration, and BFSS
  threshold-index claims remain future theorem-bearing frontiers.
- `OpenStringFieldTheory.lean`: theorem-bearing Section-15 substrate for
  classical open-SFT action evaluation, disk tree moduli dimension, cubic OSFT
  equation/gauge residuals, level-zero tachyon potential, wedge-width algebra,
  `KBc` homotopy exactness, marginal and rolling-tachyon residuals,
  Erler-Maccaferri projection idempotence, and open+closed BV residual
  cancellation. The old source-claim package layer is retired.
- `DInstantons.lean`: Section-16 formula substrate for finite D-instanton
  transseries algebra, semiclassical instanton weights, `c=1` ZZ actions,
  type-IIB D(-1) axio-dilaton actions, zero-mode gauge-volume repair,
  single-instanton normalization powers, Chan-Paton mode counts, and finite
  IKKT positive-term sums. Formula-unfolding checks are local examples;
  exported theorem content is limited to D(-1)/anti-D(-1) action components and
  finite IKKT nonnegativity. The old
  source-claim package layer is retired.
- `TypeIOrientifolds.lean`: theorem-bearing Section-17 substrate for unoriented/type-I one-loop topology bookkeeping, the type-I RR projection, O9/D9 tadpole cancellation, the `SO(32)` Chan-Paton dimension consequence, O9/two-O8 charge conservation, and the non-BPS D0 D0-D9 flavor count induced by tadpole cancellation.
- `Dualities.lean`: Section-18 law structures for non-perturbative dualities across heterotic/type-I, NS5 sectors, type-IIB S-duality and `(p,q)` states, black-brane dictionaries, D7/F-theory, M-theory and heterotic-M-theory maps, and massive-IIA/D8 structures. The old package predicate layer is retired.
- `GeometricSingularities.lean`: Section-19 law structures for NS5/Taub-NUT
  orbifold duality, orbifold conformal manifolds and fractional branes, DSLST
  coset/Liouville structures, conifold transitions and worldsheet instantons,
  and M-theory orbifold/`G_2` singularity moduli data. The old package
  predicate layer is retired.
- `SingularityCFTBridge.lean`: retired Section-19 cross-lane wrapper layer.
  The module remains as an import boundary for geometric-singularity and shared
  2D-CFT substrates, but exports no bridge structures, package propositions, or
  theorem-shaped delegations.
- `Conventions.lean`: theorem-bearing Appendix-A convention formulas for string/gravity couplings, D-brane tensions, genus coupling shifts, and the M2/M5 tension dictionary.
- `Anomalies.lean`: theorem-bearing Appendix-O anomaly substrate: type-IIB 12-form coefficient cancellation, type-I/heterotic dimension-496 factorization, and the Green-Schwarz counter-variation formula.
- `Holography.lean`: Appendix-R holographic-correlator formula substrate for
  scalar boundary dimensions, current/stress dimensions, regulated action
  composition, Witten-diagram coefficients, Mellin variables, exchange poles,
  and flat-space correction bounds. The old source-claim package layer is
  retired; arithmetic checks are not exported as physics theorems.
- `AdSCFT.lean`: Section-20 AdS/CFT law structures for D3 decoupling limits, the parameter map, Coulomb branch, operator/state map, spectra, giant gravitons, and thermodynamics. The old package predicate/source-assumption layer is retired.
- `MTheoryHolography.lean`: Section-21 law structures for M2/M5 near-horizon duals, 3D `N=8` SYM/ABJM structure, and 6D `(0,2)` SCFT compactification. The old package predicate and source-assumption layer is retired.
- `AdS3CFT2.lean`: Section-22 law structures for D1-D5/AdS3-CFT2 moduli and decoupling, AdS3 WZW/spectral-flow spectra, and mixed `(NS,NS)`/`(R,R)` flux deformation data including explicit `mu`/`k` definition (`mu=g_B Q5/K5`, `k=K5`), long-string threshold/discretization transition, pulsating turning-point relation (`r0` maximal, `dot r=0`, `Delta(r0)`), pulsating integral quantization, compositional Bohr-Sommerfeld data, small-`mu` pulsating spectrum reconstruction from `mu`/`k` + Bohr-Sommerfeld units, pulsating-threshold pole relation (`n=k/4`, `Delta=k/2` in NSNS), RR-deformation SFT recursion, explicit `W^(1)⊗W^(1)` two-string-bracket structure, second-order RR-SFT data tied to finite-`k` bracket vanishing, four-point mass-shift extraction, RR-spectrum-from-second-order data, pulsating/mass-shift consistency data, finite-`k` WZW reduction constraints, finite-`k` WZW OPE-constant normalization data, compositional RR-spectrum correction data assembling SFT/bracket/reduction/OPE units into the mass-shift law, and end-to-end semiclassical/quantum match data via both general RR-compositional and second-order-RR-SFT-derived routes. The induced RR mass-shift relation remains theorem-level Lean content.
- `AdS3CFTBridge.lean`: retired Section-22 cross-lane wrapper layer. The module
  remains as an import boundary for the string and shared 2D-CFT Section-22
  substrates, but it no longer exports bridge structures, package propositions,
  or theorem-shaped delegations.
- `AdS5Integrability.lean`: Section-23 interfaces for planar `N=4` spin-chain integrability, BMN/pp-wave mapping, centrally extended magnon kinematics, S-matrix crossing/dressing constraints, BES cusp relations, and Bethe-Yang/bound-state packages.
- `AdS5MirrorTBAQSC.lean`: Section-24 interfaces for mirror double-Wick kinematics, finite-volume mirror TBA/Y-system, wrapping corrections (including Konishi), and the `Pmu` quantum spectral curve with weak-coupling and small-spin limits.
- `WilsonLinesConfinement.lean`: Section-25 law structures for Maldacena-Wilson lines, cusp/bremsstrahlung observables, Witten and Sakai-Sugimoto holographic QCD, and Klebanov-Witten/Tseytlin/Strassler conifold-cascade confinement data. The old package predicate layer is retired.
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
- Source-facing string claim boundaries are temporary gap boundaries only; lanes
  such as `EffectiveString.lean`, `Conventions.lean`, and `Anomalies.lean`
  retire them once explicit formulas and theorems exist.
- Remaining source-facing string claim boundaries are discharged through
  `StringSourceClaim` evidence with aligned support ids and statements.
- Cross-lane bridge builders consume established law structures and theorems
  directly; they must not introduce raw `PhysicsAssumption` parameters.
- Avoid hidden assumptions and raw-string assumption labels.
- Keep declarations composable so they can later be linked to deeper QFT/GR/CFT modules.
- Encode worldsheet diffeomorphism/reparameterization invariance explicitly in
  data structures rather than treating worldsheet points as fixed coordinates.
- Treat string/QFT actions as configuration-space functionals; use complex-valued
  codomains for general quantum/path-integral interfaces.
