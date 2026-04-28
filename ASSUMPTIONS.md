# Physics Assumptions Report

- Registered assumptions in the Lean registry: `459`
- Assumptions referenced in non-Papers modules: registry scan pending after the latest structural hardening pass.
- Assumptions with zero references outside registry: `0`

## Classification Note

`PhysicsAssumption` is a labeled proof-carrying premise mechanism, not a claim
that every listed premise is irreducible physics. Lean-side classification in
`PhysicsLogic.Assumptions` now distinguishes `mathematicalDebt` and
`importedMathematics` from genuine physics premises.

The code also provides two narrower proof-carrying wrappers:
`PhysicsAxiomatization id P` for irreducible modeling/physics input and
`MathSupportAssumption id P` for imported or deferred mathematical facts.  Both
can feed legacy `PhysicsAssumption` APIs during migration, while the registry
classification records priorities and replacement targets.

Known mathematics-facing assumptions flagged by the current Claude audit are
classified as mathematical support/debt, including:

- `bianchiImpliesConservation`
- `lorentzGroupInvMulCancel`
- `poincareGroupInvMulCancel`
- `lorentzInversePreservesMetric`
- `lorentzBoostPreservesMetric`
- `spatialRotationPreservesMetric`
- `conformalPreservesNull`
- `conformalPreservesCausalStructure`
- `symSpinorCliffordAlgebraRelation`
- `symSpinorEvenCliffordFockRelation`
- `symSpinorChiralityEigenspaceDimensions`
- `brstExactImpliesClosed`
- `bvDifferentialNilpotent`
- `bvDifferentialNZero`
- `quantumPureToDensityAxioms`
- `quantumExpectationReal`
- `quantumPauliDirectionObservable`
- `qiNoCloning`
- `qiKleinInequality`
- `qiArakiLieb`
- `qiStrongSubadditivity`

These should be imported or proved as mathematical infrastructure over time;
they must not be presented as philosophical or physical postulates.

The latest semantic hardening pass moved LOCC preservation of separability,
LOCC monotonicity of entanglement of formation, and the inequality
`E_D <= E_F` out of the assumption registry and into the
`EntanglementTheory`/`LOCCTheory` interfaces as structural laws.

Update 2026-04-26: the main call sites for the known mathematics-facing ids
listed above have been migrated from generic `PhysicsAssumption` parameters to
`MathSupportAssumption` parameters, and the registry classification names
replacement targets for the corresponding future Lean/imported derivations.
This does not discharge the mathematics; it makes the debt type-visible.

| AssumptionId | Payload | Core refs | Papers refs | Total refs | Description |
| --- | --- | ---: | ---: | ---: | --- |
| `aqftAnyonsIn3d` | `qft.aqft.anyons_in_3d` | 1 | 0 | 1 | Existence of anyonic exchange-phase parametrization in d = 3 is assumed in this abstraction layer. |
| `aqftBisognanoWichmann` | `qft.aqft.bisognano_wichmann` | 1 | 0 | 1 | Bisognano-Wichmann wedge modular-flow identification is assumed in this abstraction layer. |
| `aqftBoseFermiAlternative` | `qft.aqft.bose_fermi_alternative` | 1 | 0 | 1 | Bose-Fermi alternative in d >= 4 is assumed for AQFT superselection statistics in this abstraction layer. |
| `aqftDoplicherRobertsReconstruction` | `qft.aqft.doplicher_roberts_reconstruction` | 1 | 0 | 1 | Existence of Doplicher-Roberts reconstruction data is assumed in this abstraction layer. |
| `aqftGnsExistence` | `qft.aqft.gns_existence` | 1 | 0 | 1 | GNS representation existence for states on local AQFT algebras is assumed in this abstraction layer. |
| `aqftHaagTheorem` | `qft.aqft.haag_theorem` | 1 | 0 | 1 | AQFT Haag-theorem expectation-value equivalence conclusion is assumed in this abstraction layer. |
| `aqftReehSchlieder` | `qft.aqft.reeh_schlieder` | 1 | 0 | 1 | AQFT Reeh-Schlieder density conclusion is assumed in this abstraction layer. |
| `aqftSpinStatistics` | `qft.aqft.spin_statistics` | 1 | 0 | 1 | Spin-statistics implication statements are assumed in this abstraction layer. |
| `aqftTomitaTakesaki` | `qft.aqft.tomita_takesaki` | 1 | 0 | 1 | Existence of Tomita-Takesaki modular data is assumed in this abstraction layer. |
| `bianchiImpliesConservation` | `gr.bianchi_implies_conservation` | 1 | 0 | 1 | Contracted Bianchi identity implies covariant stress-energy conservation in this abstraction layer. |
| `brstExactImpliesClosed` | `qft.bv.brst.exact_implies_closed` | 1 | 0 | 1 | BRST exact implies BRST closed is assumed in this abstraction layer. |
| `brstGaugeFixedInvariant` | `qft.bv.brst.gauge_fixed_invariant` | 1 | 0 | 1 | BRST invariance of the gauge-fixed action is assumed in this abstraction layer. |
| `brstGaugeFixingDifferenceExact` | `qft.bv.brst.gauge_fixing_difference_exact` | 1 | 0 | 1 | BRST exactness of differences between gauge-fixed actions is assumed in this abstraction layer. |
| `bvDifferentialNZero` | `qft.bv.differential_n_zero` | 1 | 0 | 1 | Vanishing of higher BV differential iterates (n >= 2) is assumed in this abstraction layer. |
| `bvDifferentialNilpotent` | `qft.bv.differential_nilpotent` | 2 | 0 | 2 | Nilpotency of the BV differential under the classical master equation is assumed in this abstraction layer. |
| `bvGaugeIndependence` | `qft.bv.gauge_independence` | 1 | 0 | 1 | Gauge-fixing independence in BV via BV-exact variation is assumed in this abstraction layer. |
| `cft2dAds3BosonicWzwLevelRadius` | `qft.cft.2d.ads3_bosonic_wzw_level_radius` | 2 | 0 | 2 | The bosonic AdS3 `SL(2,R)` WZW level/radius package (`k = R^2/alpha'`, with positive radius and slope) is assumed in this abstraction layer. |
| `cft2dAds3MixedFluxFiniteKWzwFourPointReduction` | `qft.cft.2d.ads3_mixed_flux_finite_k_wzw_four_point_reduction` | 2 | 0 | 2 | The mixed-flux AdS3 finite-`k` WZW reduction package (RHS of the RR-deformation mass-shift equation reduced to bosonic `SL(2)_{k+2}` and `SU(2)_{k-2}` four-point functions with a pair of fundamental and a pair of generic primaries, and large-`k` agreement with semiclassical pulsating-string shifts) is assumed in this abstraction layer. |
| `cft2dAds3MixedFluxMassShiftFromFourPoint` | `qft.cft.2d.ads3_mixed_flux_mass_shift_from_four_point` | 2 | 0 | 2 | The mixed-flux AdS3 RR-deformation mass-shift package (`Delta(mu)=Delta(0)-(alpha'/2)delta m^2`, `delta m^2\|_{mu^2}=mu^2 A_(0,4)/alpha'`, and no-zero-weight intermediate bracket conditions) is assumed in this abstraction layer. |
| `cft2dAds3MixedFluxMuKDefinition` | `qft.cft.2d.ads3_mixed_flux_mu_k_definition` | 2 | 0 | 2 | The mixed-flux AdS3 parameter-definition package (`mu = g_B Q5 / K5`, `k = K5`, positivity of couplings/flux data) used in the pulsating-string formulas is assumed in this abstraction layer. |
| `cft2dAds3MixedFluxPulsatingBohrSommerfeld` | `qft.cft.2d.ads3_mixed_flux_pulsating_bohr_sommerfeld` | 2 | 0 | 2 | The mixed-flux AdS3 pulsating Bohr-Sommerfeld package (`2 ∮_0^{r0} dr (R^2/alpha') (dot r/(1+r^2)) = 2 pi n`, integer level `n`, and turning-point energy relation `Delta = (R^2/alpha') r0 sqrt(1+r0^2) - K5 r0^2`) is assumed in this abstraction layer. |
| `cft2dAds3MixedFluxPulsatingIntegralQuantization` | `qft.cft.2d.ads3_mixed_flux_pulsating_integral_quantization` | 2 | 0 | 2 | The mixed-flux AdS3 pulsating integral-quantization package (`2 ∮_0^{r0} dr (R^2/alpha') (dot r/(1+r^2)) = 2 pi n`, integer level `n`, and positive period normalization interpreted as `2pi`) is assumed in this abstraction layer. |
| `cft2dAds3MixedFluxPulsatingThresholdPole` | `qft.cft.2d.ads3_mixed_flux_pulsating_threshold_pole` | 2 | 0 | 2 | The mixed-flux AdS3 pulsating-threshold package (order-`mu^2` denominator pole at `n = k/4` and equality of the `mu=0` short-string energy with the NSNS long-string threshold `Delta = k/2`) is assumed in this abstraction layer. |
| `cft2dAds3MixedFluxPulsatingTurningPoint` | `qft.cft.2d.ads3_mixed_flux_pulsating_turning_point` | 2 | 0 | 2 | The mixed-flux AdS3 pulsating turning-point package (`r0` maximal radius of oscillatory motion, turning-point radial velocity `dot r = 0`, and `Delta = (R^2/alpha') r0 sqrt(1+r0^2) - K5 r0^2`) is assumed in this abstraction layer. |
| `cft2dAds3MixedFluxRrTwoStringBracketStructure` | `qft.cft.2d.ads3_mixed_flux_rr_two_string_bracket_structure` | 2 | 0 | 2 | The mixed-flux AdS3 RR-deformation two-string-bracket package (`[W^(1)⊗W^(1)]` split into `SL(2)` and `SU(2)` adjoint channels with opposite `\|2 z0\|^{±4/k}` powers and vanishing projected zero-weight component at finite `k`) is assumed in this abstraction layer. |
| `cft2dAds3MixedFluxSftRrDeformation` | `qft.cft.2d.ads3_mixed_flux_sft_rr_deformation` | 2 | 0 | 2 | The mixed-flux AdS3 RR-deformation worldsheet-SFT package (`Q_B W^(2)=-(1/2)P^+[W^(1)⊗W^(1)]`, finite-`k` projected-bracket vanishing, and order-`mu^2` Siegel-resolvent correction) is assumed in this abstraction layer. |
| `cft2dAds3MixedFluxWzwOpeStructureConstants` | `qft.cft.2d.ads3_mixed_flux_wzw_ope_structure_constants` | 2 | 0 | 2 | The mixed-flux AdS3 finite-`k` WZW OPE-constant package (identity-OPE normalization, `C^sl_{-1/2,-1/2,-1} = (4/3)/(C^su_{1/2,1/2,1})`, and common large-`k` limit `2/sqrt(3)`) is assumed in this abstraction layer. |
| `cft2dAds3NsnsAffineLevelShift` | `qft.cft.2d.ads3_nsns_affine_level_shift` | 2 | 0 | 2 | The `(NS,NS)` AdS3/S3 affine-level-shift package (`sl` bosonic level `k+2`, `su` bosonic level `k-2`, and fermion-bilinear current shifts to superconformal descendants) is assumed in this abstraction layer. |
| `cft2dAds3NsnsSpinFieldGsoConstraints` | `qft.cft.2d.ads3_nsns_spin_field_gso_constraints` | 2 | 0 | 2 | The AdS3 `(NS,NS)` Ramond spin-field/GSO package (`epsilon_1 epsilon_2 epsilon_3 = 1`, `epsilon_4 epsilon_5 = 1`, sign quantization `epsilon_I in {+1,-1}`, and 16 BRST-invariant supersymmetry currents) is assumed in this abstraction layer. |
| `cft2dAds3NsnsWorldsheetMatterScft` | `qft.cft.2d.ads3_nsns_worldsheet_matter_scft` | 3 | 0 | 3 | The purely `(NS,NS)` AdS3xS3xM4 worldsheet matter-SCFT package (`R^2=k alpha'`, `c_sl=3(k+2)/k+3/2`, `c_su=3(k-2)/k+3/2`, `c_int=6`, total `c=15`) is assumed in this abstraction layer. |
| `cft2dAds3Sl2MassShellEnergyRelation` | `qft.cft.2d.ads3_sl2_mass_shell_energy_relation` | 3 | 0 | 3 | The AdS3 bosonic mass-shell and spacetime-kinematics package (`-j(j-1)/(k-2)-wm-k w^2/4+N+ell+h-1=0`, `J_0^3=m+k w/2`, `(E+J)/2=J_0^3`) is assumed in this abstraction layer. |
| `cft2dAds3Sl2RepresentationSpectrum` | `qft.cft.2d.ads3_sl2_representation_spectrum` | 1 | 0 | 1 | The AdS3 `SL(2,R)` representation-window package (discrete `1/2<j<(k-1)/2` with reflected window, continuous `j=1/2+is`, and `alpha in [0,1)`) is assumed in this abstraction layer. |
| `cft2dAds3Sl2SpectralFlowAutomorphism` | `qft.cft.2d.ads3_sl2_spectral_flow_automorphism` | 4 | 0 | 4 | The AdS3 affine-`SL(2,R)` spectral-flow automorphism package (`J'^±_n = J^±_{n±w}`, `J'^3_n` and `L'_n` shifts) is assumed in this abstraction layer. |
| `cft2dBuscherRules` | `qft.cft.2d.buscher_rules` | 1 | 0 | 1 | Buscher T-duality transformation rules (including dilaton shift) are assumed valid in this abstraction layer. |
| `cft2dCrossingAssociativity` | `qft.cft.2d.crossing_associativity` | 1 | 0 | 1 | Crossing-equation consistency of sphere four-point conformal-block decompositions (equivalently OPE associativity) is assumed in this abstraction layer. |
| `cft2dD1D5AttractorTauGamma0Level` | `qft.cft.2d.d1d5_attractor_tau_gamma0_level` | 2 | 0 | 2 | The D1-D5 attractor/U-duality package (`tau~ = (Q1/Q5)tau`, `Im(tau)>0`, and arithmetic `Gamma_0(k)` level relation with `k = Q1Q5/(gcd(Q1,Q5))^2`) is assumed in this abstraction layer. |
| `cft2dD1D5ConformalManifoldQuaternionicQuotient` | `qft.cft.2d.d1d5_conformal_manifold_quaternionic_quotient` | 2 | 0 | 2 | The D1-D5 conformal-manifold geometry package (`k = Q1Q5/(gcd(Q1,Q5))^2`, quaternionic local geometry `SO(5,4)/(SO(5)xSO(4))`, and `20=4x5` marginal-direction counting) is assumed in this abstraction layer. |
| `cft2dD1D5SymmetricProductOrbifoldLocus` | `qft.cft.2d.d1d5_symmetric_product_orbifold_locus` | 2 | 0 | 2 | The D1-D5 symmetric-product-orbifold locus package (regular/singular distinction `Re(tau)=1/2` vs `Re(tau)=0` and arithmetic locus relation `(a tau + b)/(Q1 tau + Q5)=1/2+i/g'`) is assumed in this abstraction layer. |
| `cft2dDefectFusionPentagon` | `qft.cft.2d.defect_fusion_pentagon` | 1 | 0 | 1 | Topological-defect fusion/junction data is assumed to satisfy pentagon-type consistency in this abstraction layer. |
| `cft2dFreeBosonHigherGenusCorrelatorFormula` | `qft.cft.2d.free_boson_higher_genus_correlator_formula` | 1 | 0 | 1 | Higher-genus free-boson correlator formulas (with momentum-conservation constraints and period/prime-form data) are assumed in this abstraction layer. |
| `cft2dFreeBosonVertexOperatorStateMap` | `qft.cft.2d.free_boson_vertex_operator_state_map` | 1 | 0 | 1 | The free-boson state/operator map for normal-ordered vertex operators is assumed in this abstraction layer. |
| `cft2dFreeFermionNsRSectorConsistency` | `qft.cft.2d.free_fermion_ns_r_sector_consistency` | 1 | 0 | 1 | Consistency of free-fermion NS/R sector mode assignments and canonical central-charge normalization is assumed in this abstraction layer. |
| `cft2dFreeFieldCentralCharges` | `qft.cft.2d.free_field_central_charges` | 1 | 0 | 1 | Canonical free-field central-charge assignments (`c=1` boson and `c=1/2` Majorana fermion) are assumed in this abstraction layer. |
| `cft2dGaugedWzwCosetFlow` | `qft.cft.2d.gauged_wzw_coset_flow` | 2 | 0 | 2 | The gauged-WZW to coset/nonlinear-sigma-model correspondence in the IR is assumed in this abstraction layer. |
| `cft2dLiouvilleDozzRecursion` | `qft.cft.2d.liouville_dozz_recursion` | 1 | 0 | 1 | Degenerate-field bootstrap recursion constraints leading to DOZZ-type Liouville structure constants are assumed in this abstraction layer. |
| `cft2dLiouvilleMarginality` | `qft.cft.2d.liouville_marginality` | 1 | 0 | 1 | Marginality condition Q = b + 1/b for Liouville interaction and associated conformal fixed-point interpretation are assumed in this abstraction layer. |
| `cft2dOrbifoldConformalManifoldDimensionFormula` | `qft.cft.2d.orbifold_conformal_manifold_dimension_formula` | 2 | 0 | 2 | The `C^2/Z_k` twisted-sector exactly-marginal counting relation (`k-1` twisted sectors and `4(k-1)` `(4,4)`-preserving marginal descendants) is assumed in this abstraction layer. |
| `cft2dOrbifoldKTwoModuliFixedPointDistinction` | `qft.cft.2d.orbifold_k2_moduli_fixed_point_distinction` | 2 | 0 | 2 | The `k=2` orbifold-conformal-manifold package (`M̃₂=(R^3×S^1)/Z₂`, triplet ALE-resolution versus singlet `B`-period direction, and distinction of regular/singular fixed points) is assumed in this abstraction layer. |
| `cft2dStressTensorOPEDefinesVirasoro` | `qft.cft.2d.stress_tensor_ope_defines_virasoro` | 1 | 0 | 1 | The Appendix-E derivation of Virasoro mode commutators from the stress-tensor OPE (`T(z)T(0)` central term and residue computation) is assumed in this abstraction layer. |
| `cft2dSzegoKernelSpinStructurePropagator` | `qft.cft.2d.szego_kernel_spin_structure_propagator` | 1 | 0 | 1 | Spin-structure-dependent Szego-kernel propagator relations (including parity/zero-mode behavior) are assumed in this abstraction layer. |
| `cft2dWeylAnomalyPolyakovFunctional` | `qft.cft.2d.weyl_anomaly_polyakov_functional` | 1 | 0 | 1 | The 2D CFT Weyl/trace-anomaly package (`T^a_a=-(c/12)R`) together with the Polyakov anomaly functional relation for partition-function ratios is assumed in this abstraction layer. |
| `cft2dZamolodchikovMetricTwoPointNormalization` | `qft.cft.2d.zamolodchikov_metric_two_point_normalization` | 1 | 0 | 1 | The Zamolodchikov-metric package for exactly marginal operators (two-point normalization `⟨M_I M_J⟩ = G_IJ/\|z\|^4`, symmetry, and non-negative diagonal entries) is assumed in this abstraction layer. |
| `cft2dZamolodchikovRecurrenceValidity` | `qft.cft.2d.zamolodchikov_recurrence_validity` | 1 | 0 | 1 | Validity of the Zamolodchikov recurrence framework for Virasoro conformal blocks (global-block limit plus pole/residue recursion) is assumed in this abstraction layer. |
| `cftCrossRatiosPositiveFromPoints` | `qft.cft.cross_ratios_positive_from_points` | 1 | 0 | 1 | Computed CFT cross-ratios from the selected point configuration are in the positive region used by the bootstrap layer. |
| `cftHigherGenusPantsDecompositionConsistency` | `qft.cft.higher_genus.pants_decomposition_consistency` | 1 | 0 | 1 | Higher-genus CFT consistency from pair-of-pants decomposition moves (sphere crossing plus torus modular covariance generating full consistency) is assumed in this abstraction layer. |
| `cftRadialQuantizationOpeConvergence` | `qft.cft.radial_quantization_ope_convergence` | 1 | 0 | 1 | Convergence of radial-quantization-induced OPE expansions in the specified separation domain is assumed in this abstraction layer. |
| `cftTDualWeightSymmetry` | `qft.cft.2d.t_dual_weight_symmetry` | 1 | 0 | 1 | Free-boson momentum/winding conformal weights obey the T-duality swap symmetry used in this abstraction layer. |
| `cftTorusOnePointModularCovariance` | `qft.cft.torus_one_point_modular_covariance` | 1 | 0 | 1 | Modular covariance of torus one-point functions under `tau -> tau+1` and `tau -> -1/tau` is assumed in this abstraction layer. |
| `conformalPreservesCausalStructure` | `spacetime.conformal_preserves_causal_structure` | 1 | 0 | 1 | Conformal rescaling preserves causal classification (timelike/spacelike/lightlike) in the current abstraction layer. |
| `conformalPreservesNull` | `spacetime.conformal_preserves_null` | 1 | 0 | 1 | Conformal rescaling preserves null separation in the current abstraction layer. |
| `flrwMetricWellFormed` | `gr.flrw_metric_well_formed` | 3 | 0 | 3 | FLRW metric data is treated as a valid Lorentzian metric package in this abstraction layer. |
| `ghsInequality` | `euclidean.ghs_inequality` | 1 | 0 | 1 | Ferromagnetic Euclidean theories satisfy the stated GHS-type correlation inequality. |
| `haagRuelleEqualsLsz` | `qft.smatrix.haag_ruelle_equals_lsz` | 1 | 0 | 1 | Haag-Ruelle and LSZ constructions give identical scattering amplitudes in the current abstraction layer. |
| `holevoBound` | `qi.holevo_bound` | 1 | 0 | 1 | Classical capacity of the identity channel is bounded by log(dim) in this abstract channel model. |
| `lorentzBoostPreservesMetric` | `spacetime.lorentz_boost_preserves_metric` | 1 | 0 | 1 | The explicit x-direction boost matrix preserves the Minkowski inner product. |
| `lorentzGroupInvMulCancel` | `sym.lorentz.group.inv_mul_cancel` | 1 | 0 | 1 | Lorentz inverse is a left inverse in the chosen abstraction. |
| `lorentzInversePreservesMetric` | `sym.lorentz.inverse_preserves_metric` | 6 | 0 | 6 | The explicit Lorentz inverse construction preserves the Minkowski inner product. |
| `lszReductionFormula` | `qft.smatrix.lsz.reduction_formula` | 1 | 0 | 1 | The LSZ reduction identity for amplitudes is assumed in the current abstraction layer. |
| `osReconstruction` | `euclidean.os_reconstruction` | 1 | 0 | 1 | OS axioms provide analytic continuation to Wightman data in this abstract reconstruction interface. |
| `perfectFluidEnergyConditions` | `gr.perfect_fluid_energy_conditions` | 1 | 0 | 1 | Perfect-fluid stress tensor satisfies WEC and NEC under the declared equation-of-state bounds. |
| `poincareGroupInvMulCancel` | `sym.poincare.group.inv_mul_cancel` | 1 | 0 | 1 | Poincare inverse is a left inverse in the chosen abstraction. |
| `qcdAsymptoticFreedom` | `rg.gellmannlow.qcd_asymptotic_freedom` | 1 | 0 | 1 | One-loop QCD coefficient has the asymptotic-freedom sign in the Nf < 17 regime under the chosen convention. |
| `qftSusy3dN2SigmaDtermRelation` | `qft.susy.3d.n2.sigma_dterm_relation` | 1 | 0 | 1 | The 3D N=2 Chern-Simons-matter D-term elimination relation for sigma is assumed in this abstraction layer. |
| `qftSusyN1HolomorphicOneLoopBeta` | `qft.susy.n1.holomorphic_one_loop_beta` | 1 | 0 | 1 | Holomorphic one-loop exact Wilsonian beta-function structure for 4D N=1 gauge coupling is assumed in this abstraction layer. |
| `qftSusyN1NsvzBetaRelation` | `qft.susy.n1.nsvz_beta_relation` | 1 | 0 | 1 | The NSVZ beta-function relation for canonically normalized 4D N=1 gauge coupling is assumed in this abstraction layer. |
| `qftSusyN2PrepotentialConstraints` | `qft.susy.n2.prepotential_constraints` | 1 | 0 | 1 | The N=2 prepotential constraints determining Kahler potential and gauge kinetic matrix are assumed in this abstraction layer. |
| `qiArakiLieb` | `qi.araki_lieb` | 1 | 0 | 1 | Araki-Lieb entropy triangle inequality is assumed in this abstraction layer. |
| `qiKleinInequality` | `qi.klein_inequality` | 1 | 0 | 1 | Klein inequality equality condition for relative entropy is assumed in this abstraction layer. |
| `qiNoBroadcasting` | `qi.no_broadcasting` | 1 | 0 | 1 | No-broadcasting impossibility statement is assumed in this abstraction layer. |
| `qiNoCloning` | `qi.no_cloning` | 1 | 0 | 1 | No-cloning impossibility statement is assumed in this abstraction layer. |
| `qiNoDeleting` | `qi.no_deleting` | 1 | 0 | 1 | No-deleting impossibility statement is assumed in this abstraction layer. |
| `qiSeparableDiscordNonzero` | `qi.separable_discord_nonzero` | 1 | 0 | 1 | Existence of separable states with nonzero quantum discord is assumed in this abstraction layer. |
| `qiStrongSubadditivity` | `qi.strong_subadditivity` | 1 | 0 | 1 | Strong subadditivity inequality is assumed in this abstraction layer. |
| `quantumExpectationReal` | `quantum.expectation_real` | 1 | 0 | 1 | Reality of expectation values for Hermitian observables is assumed in this abstraction layer. |
| `quantumPauliDirectionObservable` | `quantum.pauli_direction_observable` | 3 | 3 | 6 | Linearity and Hermiticity proof obligations for Bloch-sphere directional Pauli observables are assumed in this abstraction layer. |
| `quantumPureToDensityAxioms` | `quantum.pure_to_density_axioms` | 5 | 1 | 6 | Self-adjointness/positivity/trace-one proof obligations for the pure-state density operator construction are assumed in this abstraction layer. |
| `quantumSingletPauliCorrelation` | `quantum.singlet_pauli_correlation` | 1 | 2 | 3 | Singlet-state Pauli correlation formula is assumed in this abstraction layer. |
| `reissnerNordstromMetricWellFormed` | `gr.reissner_nordstrom_metric_well_formed` | 2 | 0 | 2 | Reissner-Nordstrom metric data is treated as a valid Lorentzian metric package in this abstraction layer. |
| `riemannSurfaceModuliPlumbingCoordinates` | `qft.cft.riemann_surface.moduli_plumbing_coordinates` | 1 | 0 | 1 | Plumbing-fixture coordinate description and corresponding genus-`h` moduli counting package for Riemann surfaces is assumed in this abstraction layer. |
| `schwarzschildMetricWellFormed` | `gr.schwarzschild_metric_well_formed` | 5 | 0 | 5 | Schwarzschild metric data is treated as a valid Lorentzian metric package in this abstraction layer. |
| `spatialRotationPreservesMetric` | `spacetime.spatial_rotation_preserves_metric` | 1 | 0 | 1 | The explicit spatial z-rotation matrix preserves the Minkowski inner product. |
| `stringAdS3MixedFluxFiniteKWzwFourPointReduction` | `string.ads3.mixed_flux_finite_k_wzw_four_point_reduction` | 2 | 0 | 2 | The mixed-flux AdS3 finite-`k` WZW reduction package (RR-deformation mass-shift equation reduced to bosonic `SL(2)_{k+2}` and `SU(2)_{k-2}` four-point functions with a pair of fundamental and a pair of generic primaries, and large-`k` agreement with semiclassical pulsating-string shifts) is assumed in this abstraction layer. |
| `stringAdS3MixedFluxLongStringSpectrumTransition` | `string.ads3.mixed_flux_long_string_spectrum_transition` | 2 | 0 | 2 | The mixed-flux AdS3 long-string transition package (`Delta_threshold = K5/2` and continuum at `mu=0`; no-boundary-reaching, discretized long-string spectrum, and no sharp short/long distinction at nonzero `mu`) is assumed in this abstraction layer. |
| `stringAdS3MixedFluxMassShiftFromFourPoint` | `string.ads3.mixed_flux_mass_shift_from_four_point` | 2 | 0 | 2 | The mixed-flux AdS3 RR-deformation spectrum-shift package from four-string amplitudes (`Delta(mu)=Delta(0)-(alpha'/2)delta m^2`, `delta m^2\|_{mu^2}=mu^2 A_(0,4)/alpha'`, and no-zero-weight intermediate bracket conditions) is assumed in this abstraction layer. |
| `stringAdS3MixedFluxMuKDefinition` | `string.ads3.mixed_flux_mu_k_definition` | 2 | 0 | 2 | The mixed-flux AdS3 parameter-definition package (`mu = g_B Q5 / K5`, `k = K5`, positivity of couplings/flux data) used in the pulsating-string formulas is assumed in this abstraction layer. |
| `stringAdS3MixedFluxParameterization` | `string.ads3.mixed_flux_parameterization` | 2 | 0 | 2 | The mixed `(NS,NS)`/`(R,R)` AdS3 flux parameterization with `R^2 = alpha' sqrt(K5^2 + g_B^2 Q5^2)` and `mu = g_B Q5 / K5` is assumed in this abstraction layer. |
| `stringAdS3MixedFluxPulsatingBohrSommerfeld` | `string.ads3.mixed_flux_pulsating_bohr_sommerfeld` | 2 | 0 | 2 | The mixed-flux AdS3 pulsating Bohr-Sommerfeld package (`2 ∮_0^{r0} dr (R^2/alpha') (dot r/(1+r^2)) = 2 pi n`, integer level `n`, and turning-point energy relation `Delta = (R^2/alpha') r0 sqrt(1+r0^2) - K5 r0^2`) is assumed in this abstraction layer. |
| `stringAdS3MixedFluxPulsatingIntegralQuantization` | `string.ads3.mixed_flux_pulsating_integral_quantization` | 2 | 0 | 2 | The mixed-flux AdS3 pulsating integral-quantization package (`2 ∮_0^{r0} dr (R^2/alpha') (dot r/(1+r^2)) = 2 pi n`, integer level `n`, and positive period normalization interpreted as `2pi`) is assumed in this abstraction layer. |
| `stringAdS3MixedFluxPulsatingShift` | `string.ads3.mixed_flux_pulsating_shift` | 2 | 0 | 2 | The small-`mu` semiclassical correction formula for circular pulsating-string energies in mixed-flux AdS3 backgrounds is assumed in this abstraction layer. |
| `stringAdS3MixedFluxPulsatingThresholdPole` | `string.ads3.mixed_flux_pulsating_threshold_pole` | 2 | 0 | 2 | The mixed-flux AdS3 pulsating-threshold package (order-`mu^2` denominator pole at `n = k/4` and equality of the `mu=0` short-string energy with the NSNS long-string threshold `Delta = k/2`) is assumed in this abstraction layer. |
| `stringAdS3MixedFluxPulsatingTurningPoint` | `string.ads3.mixed_flux_pulsating_turning_point` | 2 | 0 | 2 | The mixed-flux AdS3 pulsating turning-point package (`r0` maximal radius of oscillatory motion, turning-point radial velocity `dot r = 0`, and `Delta = (R^2/alpha') r0 sqrt(1+r0^2) - K5 r0^2`) is assumed in this abstraction layer. |
| `stringAdS3MixedFluxRrTwoStringBracketStructure` | `string.ads3.mixed_flux_rr_two_string_bracket_structure` | 2 | 0 | 2 | The mixed-flux AdS3 RR-deformation two-string-bracket package (`[W^(1)⊗W^(1)]` split into `SL(2)` and `SU(2)` adjoint channels with opposite `\|2 z0\|^{±4/k}` powers and vanishing projected zero-weight component at finite `k`) is assumed in this abstraction layer. |
| `stringAdS3MixedFluxSftRrDeformation` | `string.ads3.mixed_flux_sft_rr_deformation` | 2 | 0 | 2 | The mixed-flux AdS3 RR-deformation closed-superstring-field-theory package (`Q_B W^(2)=-(1/2)P^+[W^(1)⊗W^(1)]`, finite-`k` projected-bracket vanishing, and order-`mu^2` Siegel-resolvent correction) is assumed in this abstraction layer. |
| `stringAdS3MixedFluxWzwOpeStructureConstants` | `string.ads3.mixed_flux_wzw_ope_structure_constants` | 2 | 0 | 2 | The mixed-flux AdS3 finite-`k` WZW OPE-constant package (identity-OPE normalization, `C^sl_{-1/2,-1/2,-1} = (4/3)/(C^su_{1/2,1/2,1})`, and common large-`k` limit `2/sqrt(3)`) is assumed in this abstraction layer. |
| `stringAdSCftD3DecouplingLimit` | `string.adscft.d3_decoupling_limit` | 1 | 0 | 1 | The D3-brane low-energy decoupling-limit inequalities on string-scale and coupling-scale energies are assumed in this abstraction layer. |
| `stringAdSCftDictionary` | `string.adscft.dictionary` | 1 | 0 | 1 | The generating-functional AdS/CFT dictionary relation equating bulk partition data with boundary correlator data is assumed in this abstraction layer. |
| `stringAdSCftParameterMap` | `string.adscft.parameter_map` | 1 | 0 | 1 | The AdS5/CFT4 parameter relations `g_B = g_YM^2/(2pi)`, `lambda = 2 g_YM^2 N`, and `R^4/alpha'^2 = lambda` are assumed in this abstraction layer. |
| `stringAdSCftStateOperatorMap` | `string.adscft.state_operator_map` | 1 | 0 | 1 | The global-AdS/CFT state-operator map relation equating global energy with conformal dimension is assumed in this abstraction layer. |
| `stringConifoldGeometryDeformedResolvedMetrics` | `string.conifold.geometry_deformed_resolved_metrics` | 1 | 0 | 1 | The conifold-geometry package (singular conifold with `T^{1,1}` base, deformed and resolved Ricci-flat branches, and flop exchange of the two small resolutions) is assumed in this abstraction layer. |
| `stringConifoldSingularCftGlsmLiouvilleLimit` | `string.conifold.singular_cft_glsm_liouville_limit` | 1 | 0 | 1 | The singular-conifold CFT package (`U(1)` GLSM with two positive and two negative chiral charges, FI-controlled small resolutions, and conifold-point `N=2` Liouville infrared description) is assumed in this abstraction layer. |
| `stringConifoldTypeIiaTransitionWrappedD2Hypermultiplet` | `string.conifold.type_iia_transition_wrapped_d2_hypermultiplet` | 1 | 0 | 1 | The type-IIA conifold-transition package (complexified Kahler modulus, perturbative cubic prepotential from PQ symmetry, wrapped-D2/D0 sectors, and EFT resolution of the singular point) is assumed in this abstraction layer. |
| `stringConifoldTypeIibTransitionWrappedD3Hypermultiplet` | `string.conifold.type_iib_transition_wrapped_d3_hypermultiplet` | 1 | 0 | 1 | The type-IIB conifold-transition package (special-Kahler period geometry, logarithmic conifold singularity, wrapped-D3 hypermultiplet, and non-singular vector-plus-hyper Wilsonian EFT) is assumed in this abstraction layer. |
| `stringConifoldWorldsheetInstantonExpansion` | `string.conifold.worldsheet_instanton_expansion` | 2 | 0 | 2 | The conifold worldsheet-instanton package (holomorphic-map saddles, rational-map instanton moduli, topological-twist localization, and exponential degree-`k` instanton weights with `a_k = 1/k^3`) is assumed in this abstraction layer. |
| `stringDbraneAtAnglesStabilityBpsCondition` | `string.dbrane.at_angles_stability_bps_condition` | 1 | 0 | 1 | The D-branes-at-angles package (angle-dependent lowest NS masses, tachyon criterion, and equal-angle quarter-BPS condition) is assumed in this abstraction layer. |
| `stringDbraneBosonicBoundaryConditions` | `string.dbrane.bosonic_boundary_conditions` | 1 | 0 | 1 | The bosonic D-brane boundary-condition package (conformal/BRST-preserving boundary constraints with Neumann-Dirichlet split and doubling-trick realization in a bosonic Weyl-anomaly-canceling background) is assumed in this abstraction layer. |
| `stringDbraneBosonicBoundaryStateNormalization` | `string.dbrane.bosonic_boundary_state_normalization` | 1 | 0 | 1 | The bosonic D-brane boundary-state package (oscillator/ghost gluing plus boundary-state normalization fixed by cylinder open/closed duality) is assumed in this abstraction layer. |
| `stringDbraneBoundaryMarginalDeformations` | `string.dbrane.boundary_marginal_deformations` | 1 | 0 | 1 | The D-brane boundary marginal-deformation package (worldvolume gauge/scalar couplings, linearized marginality equations, and transverse position shifts) is assumed in this abstraction layer. |
| `stringDbraneBpsBoundaryStateRrCharge` | `string.dbrane.bps_boundary_state_rr_charge` | 1 | 0 | 1 | The BPS D-brane boundary-state package (NSNS+RR components, modular-crossing consistency, RR charge, and anti-brane sign flip) is assumed in this abstraction layer. |
| `stringDbraneChanPatonGaugeEnhancement` | `string.dbrane.chan_paton_gauge_enhancement` | 1 | 0 | 1 | The Chan-Paton gauge-enhancement package (`H_(B^n,B^n) ~ H_(B,B) tensor Mat(n)`, stretched-string `W` mass, and `U(n)` enhancement at coincidence) is assumed in this abstraction layer. |
| `stringDbraneDynamicsTypeIIBpsBackgroundCouplings` | `string.dbrane_dynamics_type_ii.bps_background_couplings` | 1 | 0 | 1 | The type-II BPS D-brane background-coupling package (DBI dependence on `G,B,Phi,F`, RR Wess-Zumino sum, and force-cancellation consistency) is assumed in this abstraction layer. |
| `stringDbraneDynamicsTypeIIBpsKappaSymmetricAction` | `string.dbrane_dynamics_type_ii.bps_kappa_symmetric_action` | 1 | 0 | 1 | The type-II BPS D-brane kappa-symmetric action package (supersymmetric DBI+WZ structure, projector constraints, static-gauge reduction, and tension matching) is assumed in this abstraction layer. |
| `stringDbraneDynamicsTypeIICylinderNsnsRrCancellation` | `string.dbrane_dynamics_type_ii.cylinder_nsns_rr_cancellation` | 1 | 0 | 1 | The type-II D-brane-dynamics cylinder package (NSNS/RR channel decomposition, Jacobi-theta cancellation for parallel BPS branes, and anti-brane RR-sign reversal) is assumed in this abstraction layer. |
| `stringDbraneDynamicsTypeIID0ScatteringBfssMatrixQM` | `string.dbrane_dynamics_type_ii.d0_scattering_bfss_matrix_qm` | 1 | 0 | 1 | The type-II D0 scattering/BFSS package (moving-brane cylinder amplitude, `v^4/r^7` long-distance behavior, matrix-QM supercharge algebra, and threshold-bound-state statement) is assumed in this abstraction layer. |
| `stringDbraneDynamicsTypeIID2HolomorphicCurveBps` | `string.dbrane_dynamics_type_ii.d2_holomorphic_curve_bps` | 1 | 0 | 1 | The type-II D2 holomorphic-curve BPS package (complex-holomorphic embedding projectors with flat/compactified preserved-supersymmetry fractions) is assumed in this abstraction layer. |
| `stringDbraneDynamicsTypeIID3SpecialLagrangianBps` | `string.dbrane_dynamics_type_ii.d3_special_lagrangian_bps` | 1 | 0 | 1 | The type-II D3 special-Lagrangian BPS package (phase-aligned SLag condition and corresponding supersymmetry projectors) is assumed in this abstraction layer. |
| `stringDbraneDynamicsTypeIIDiscOpenClosedRrCouplings` | `string.dbrane_dynamics_type_ii.disc_open_closed_rr_couplings` | 1 | 0 | 1 | The type-II D-brane-dynamics disc open+closed RR package (RR/NS disc amplitude, `A wedge F_p` and transverse-displacement couplings, and Dp RR charge identification) is assumed in this abstraction layer. |
| `stringDbraneDynamicsTypeIIDiscOpenGaugeAmplitudes` | `string.dbrane_dynamics_type_ii.disc_open_gauge_amplitudes` | 1 | 0 | 1 | The type-II D-brane-dynamics disc open-gauge package (Chan-Paton ordered 3/4-point amplitudes, Yang-Mills matching, and leading `alpha'^2 t8 F^4` correction) is assumed in this abstraction layer. |
| `stringDbraneDynamicsTypeIINonAbelianStackedEffectiveTheory` | `string.dbrane_dynamics_type_ii.non_abelian_stacked_effective_theory` | 1 | 0 | 1 | The type-II stacked-D-brane non-Abelian effective-theory package (maximally supersymmetric Yang-Mills content, commutator potential, and brane-separation vacuum interpretation) is assumed in this abstraction layer. |
| `stringDbraneDynamicsTypeIIOpenClosedPerturbation` | `string.dbrane_dynamics_type_ii.open_closed_perturbation` | 1 | 0 | 1 | The type-II D-brane-dynamics open+closed perturbation package (BSRS transition/boundary-spin data, supermoduli/PCO prescriptions with vertical integration, and normalization conventions) is assumed in this abstraction layer. |
| `stringDbraneDynamicsTypeIIRrChargeDiracQuantization` | `string.dbrane_dynamics_type_ii.rr_charge_dirac_quantization` | 1 | 0 | 1 | The type-II D-brane RR-charge quantization package (electric/magnetic dual sourcing, Dirac quantization, and physical coupling dictionaries) is assumed in this abstraction layer. |
| `stringDbraneDynamicsTypeIIWorldvolumeFluxBion` | `string.dbrane_dynamics_type_ii.worldvolume_flux_bion` | 1 | 0 | 1 | The type-II worldvolume-flux BPS package (BIon condition, quarter-BPS projector, and F1-charge/tension interpretation) is assumed in this abstraction layer. |
| `stringDbraneDynamicsTypeIIWrappedBraneSupersymmetry` | `string.dbrane_dynamics_type_ii.wrapped_brane_supersymmetry` | 1 | 0 | 1 | The type-II wrapped-D-brane supersymmetry package (kappa-projector criterion and preserved-supercharge condition for classical embeddings) is assumed in this abstraction layer. |
| `stringDbraneIntersectingNdSpectrum` | `string.dbrane.intersecting_nd_spectrum` | 1 | 0 | 1 | The intersecting D-brane ND-spectrum package (`m_NS^2 = ((d_ND/8)-1/2)/alpha'`, massless R intersection fermions, and `d_ND mod 4` supersymmetry pattern) is assumed in this abstraction layer. |
| `stringDbraneNonBpsConstruction` | `string.dbrane.non_bps_construction` | 1 | 0 | 1 | The non-BPS D-brane construction package (brane-antibrane projection, pure-NSNS boundary state, vanishing RR charge, full SUSY breaking, and tachyon instability) is assumed in this abstraction layer. |
| `stringDbraneOpenBosonicSpectrum` | `string.dbrane.open_bosonic_spectrum` | 1 | 0 | 1 | The open bosonic D-brane spectrum package (`alpha' k_parallel^2 + N - 1 = 0`, level-0 tachyon, and level-1 vector/scalar states with gauge redundancy) is assumed in this abstraction layer. |
| `stringDbraneOpenSuperstringSpectrum` | `string.dbrane.open_superstring_spectrum` | 1 | 0 | 1 | The open superstring D-brane spectrum package (`alpha' k^2 + N = 0` with GSO removal of NS tachyon and massless NS/R worldvolume multiplets) is assumed in this abstraction layer. |
| `stringDbraneTypeIIBpsBoundarySupersymmetry` | `string.dbrane.type_ii_bps_boundary_supersymmetry` | 1 | 0 | 1 | The type-II BPS D-brane boundary package (superconformal/fermion gluing, parity constraints, and half-supersymmetry preservation) is assumed in this abstraction layer. |
| `stringDslstCigarLiouvilleMirrorDuality` | `string.dslst.cigar_liouville_mirror_duality` | 2 | 0 | 2 | The DSLST cigar/Liouville mirror package (linear-dilaton asymptotics, chiral-primary Liouville deformation, and mirror equivalence to the `SL(2,R)/U(1)` coset) is assumed in this abstraction layer. |
| `stringDslstDoubleScalingCosetBackground` | `string.dslst.double_scaling_coset_background` | 2 | 0 | 2 | The DSLST double-scaling package (ring-distributed NS5 limit with fixed rescaled coupling, T-dual cigar-bell geometry, and exact `((SL(2,R)/U(1)) x (SU(2)/U(1)))/Z_k` worldsheet realization) is assumed in this abstraction layer. |
| `stringDslstMasslessSpectrumSixDInterpretation` | `string.dslst.massless_spectrum_sixd_interpretation` | 1 | 0 | 1 | The DSLST massless-spectrum package (orbifold/GSO constraints, NSNS and RR massless sectors, and six-dimensional NS5 effective-theory interpretation near the little-string limit) is assumed in this abstraction layer. |
| `stringDslstSl2CosetCigarSpectrum` | `string.dslst.sl2_coset_cigar_spectrum` | 1 | 0 | 1 | The DSLST `SL(2,R)_k/U(1)` cigar package (continuous/discrete spectra, winding integrality, reflection relation, and spectral-flow constraints) is assumed in this abstraction layer. |
| `stringDslstSu2CosetNTwoStructure` | `string.dslst.su2_coset_n2_structure` | 1 | 0 | 1 | The DSLST `SU(2)_k/U(1)` coset package (`N=2` SCA, spectral-flow/field-identification constraints, modular selection rules, and emergent `Z_k` structure) is assumed in this abstraction layer. |
| `stringMTheoryGTwoConeBranchesAssociativeCycles` | `string.mtheory.g2_cone_branches_associative_cycles` | 1 | 0 | 1 | The M-theory `G_2` cone package (associative/coassociative form structure, triality-related three-cycle branches, and complex modulus from `C_3` period plus calibrated three-cycle volume) is assumed in this abstraction layer. |
| `stringMTheoryOrbifoldSingularityGaugeSector` | `string.mtheory.orbifold_singularity_gauge_sector` | 1 | 0 | 1 | The M-theory orbifold package (strong-coupling D6 limit to `C^2/Z_k`, localized 7D `SU(k)` gauge sector, and M2/instanton-tension matching) is assumed in this abstraction layer. |
| `stringMTheoryQuantumModuliCurveTrialityInvariant` | `string.mtheory.quantum_moduli_curve_triality_invariant` | 1 | 0 | 1 | The asymptotically conical M-theory quantum-moduli package (`eta_1 eta_2 eta_3 = -1`, triality symmetry, and curve `eta_2 (1-eta_3)=1` smoothly joining the three semiclassical branches) is assumed in this abstraction layer. |
| `stringSingularityNs5TaubNutTDuality` | `string.singularity.ns5_taub_nut_t_duality` | 1 | 0 | 1 | The NS5/Taub-NUT package (smeared NS5 harmonic profile, transverse-circle Buscher duality, Taub-NUT monopole geometry, and `C^2/Z_k` limit with matching marginal-moduli counting) is assumed in this abstraction layer. |
| `stringSingularityOrbifoldConformalManifoldSingularPoints` | `string.singularity.orbifold_conformal_manifold_singular_points` | 2 | 0 | 2 | The orbifold conformal-manifold package (Zamolodchikov metric, `k=2` ALE plus `B`-period parameterization, and distinction between regular and singular fixed points) is assumed in this abstraction layer. |
| `stringSingularityOrbifoldFractionalBraneBoundaryState` | `string.singularity.orbifold_fractional_brane_boundary_state` | 1 | 0 | 1 | The orbifold fractional-brane package (defect-line boundary-state construction, phase-weighted orbifold branes, and ALE map to wrapped D2 configurations) is assumed in this abstraction layer. |
| `stringSingularityOrbifoldNFourTwistMarginal` | `string.singularity.orbifold_n4_twist_marginal` | 2 | 0 | 2 | The `C^2/Z_k` orbifold twisted-sector package (twist-field weights, `(4,4)` chiral primaries, and exactly marginal descendants preserving `(4,4)` superconformal symmetry) is assumed in this abstraction layer. |
| `stringSingularityOrbifoldWrappedDbraneGaugeEnhancement` | `string.singularity.orbifold_wrapped_dbrane_gauge_enhancement` | 1 | 0 | 1 | The singular-orbifold wrapped-brane package (exact BPS wrapped-D2 mass formula and massless-limit `U(1)^(k-1)` to `SU(k)` gauge enhancement) is assumed in this abstraction layer. |
| `symSpinorCliffordAlgebraRelation` | `sym.spinor.clifford_algebra_relation` | 1 | 0 | 1 | The spinor gamma-matrix Clifford algebra anticommutator relation is assumed in this abstraction layer. |
| `symSpinorEvenCliffordFockRelation` | `sym.spinor.even_clifford_fock_relation` | 1 | 0 | 1 | Even-dimensional spinor construction via fermionic-oscillator (creation/annihilation) relations is assumed in this abstraction layer. |
| `symSpinorMajoranaAdmissibleEven` | `sym.spinor.majorana_admissible_even` | 1 | 0 | 1 | Mod-8 admissibility of Majorana reality conditions in even dimensions is assumed in this abstraction layer. |
| `symSpinorMajoranaWeylAdmissible` | `sym.spinor.majorana_weyl_admissible` | 1 | 0 | 1 | Mod-8 admissibility condition for simultaneous Majorana-Weyl constraints is assumed in this abstraction layer. |
| `symSpinorSo12ConventionPackage` | `sym.spinor.so12_convention_package` | 1 | 0 | 1 | The `so(1,2)` real-gamma and symmetric-index convention package is assumed in this abstraction layer. |
| `symSpinorSo13ConventionPackage` | `sym.spinor.so13_convention_package` | 1 | 0 | 1 | The `so(1,3)` Weyl/Majorana gamma-contraction and bilinear-decomposition convention package is assumed in this abstraction layer. |
| `symSpinorSo19ConventionPackage` | `sym.spinor.so19_convention_package` | 1 | 0 | 1 | The `so(1,9)` spinor index-raising/lowering and cyclic gamma-identity convention package is assumed in this abstraction layer. |
| `symSuperPoincareAlgebra` | `sym.super_poincare.algebra` | 1 | 0 | 1 | The `d`-dimensional extended super-Poincare algebra anticommutator relation with momentum and central-charge terms is assumed in this abstraction layer. |
| `symSuperPoincareBpsBound` | `sym.super_poincare.bps_bound` | 1 | 0 | 1 | BPS bound and saturation-implied preserved-supercharge condition are assumed in this abstraction layer. |
| `symSuperspaceN1Algebra4d` | `sym.superspace.n1_algebra_4d` | 1 | 0 | 1 | The 4D N=1 superspace supercharge/superderivative anticommutator algebra is assumed in this abstraction layer. |
| `symSuperspaceN1ChiralConstraint` | `sym.superspace.n1_chiral_constraint` | 1 | 0 | 1 | The 4D N=1 chiral/anti-chiral superfield constraints are assumed in this abstraction layer. |
| `tqftIsingModularAxioms` | `qft.tqft.ising_modular_axioms` | 1 | 0 | 1 | Coherence and modularity proof obligations for the explicit Ising modular-category instance are assumed in this abstraction layer. |
| `tqftSu24FusionAxioms` | `qft.tqft.su24_fusion_axioms` | 3 | 0 | 3 | Coherence proof obligations for the explicit SU(2)_4 fusion-category instance are assumed in this abstraction layer. |
| `tqftSu24RibbonAxioms` | `qft.tqft.su24_ribbon_axioms` | 2 | 0 | 2 | Braiding/twist coherence proof obligations for the explicit SU(2)_4 ribbon-category instance are assumed in this abstraction layer. |
| `tqftZ3ModularAxioms` | `qft.tqft.z3_modular_axioms` | 6 | 2 | 8 | Coherence and modularity proof obligations for the explicit Z3 modular-category instance are assumed in this abstraction layer. |
| `wightmanEuclideanAnalyticContinuationDomain` | `qft.wightman.euclidean_analytic_continuation_domain` | 1 | 0 | 1 | The forward-tube domain characterization for Lorentzian-to-Euclidean analytic continuation of Wightman data is assumed in this abstraction layer. |
| `wightmanHaagTheorem` | `qft.wightman.haag_theorem` | 1 | 0 | 1 | Haag's unitary inequivalence conclusion holds in the current abstraction layer. |
| `wightmanPctTheorem` | `qft.wightman.pct_theorem` | 1 | 0 | 1 | PCT symmetry relation for Wightman functions holds in the current abstraction layer. |
| `wightmanReehSchlieder` | `qft.wightman.reeh_schlieder` | 1 | 0 | 1 | Reeh-Schlieder cyclicity/separating conclusion is assumed at this abstraction layer. |
| `wightmanSpinStatistics` | `qft.wightman.spin_statistics` | 1 | 0 | 1 | Spin-statistics relation holds in the current abstraction layer. |
| `wightmanTemperedness` | `qft.wightman.temperedness` | 1 | 0 | 1 | Temperedness growth bound for Wightman distributions is assumed in the current abstraction layer. |
| `wilsonianIrrelevantSuppression` | `rg.wilsonian.irrelevant_suppression` | 1 | 0 | 1 | Irrelevant operators are power-law suppressed along Wilsonian RG flow in this abstraction layer. |
