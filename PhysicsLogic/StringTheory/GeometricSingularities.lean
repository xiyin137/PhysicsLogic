import PhysicsLogic.StringTheory.SourceClaims
import PhysicsLogic.QFT.PathIntegral.ActionAndMeasure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace PhysicsLogic.StringTheory

set_option autoImplicit false


/-- NS5 with transverse-circle T-duality to Taub-NUT/orbifold data. -/
structure Ns5TaubNutDualityData where
  ns5Count : Nat
  transverseCircleRadius : LengthScale
  stringLengthSquared : StringSlope
  smearedHarmonicProfile : SourceClaim
  buscherDualityAlongTransverseCircle : SourceClaim
  taubNutMetricWithMonopoleConnection : SourceClaim
  decompactificationLimitGivesC2Quotient : SourceClaim
  normalizableMarginalDeformationsMatchBranePositions : SourceClaim
  ns5Count_pos : ns5Count > 0
  transverseCircleRadius_pos : transverseCircleRadius > 0
  stringLengthSquared_pos : stringLengthSquared > 0
  smeared_harmonic_profile : smearedHarmonicProfile
  buscher_duality_along_transverse_circle : buscherDualityAlongTransverseCircle
  taub_nut_metric_with_monopole_connection : taubNutMetricWithMonopoleConnection
  decompactification_limit_gives_c2_quotient : decompactificationLimitGivesC2Quotient
  normalizable_marginal_deformations_match_brane_positions :
    normalizableMarginalDeformationsMatchBranePositions

/-- `C^2/Z_k` orbifold twisted-sector and exactly marginal deformation data. -/
structure OrbifoldTwistMarginalData where
  orbifoldOrder : Nat
  freeFieldOrbifoldConstruction : SourceClaim
  nFourSuperconformalCurrentsSurviveProjection : SourceClaim
  twistedSectorGroundWeightFormula : SourceClaim
  twistedChiralPrimariesConstructed : SourceClaim
  marginalDescendantsFromNFourSupercharges : SourceClaim
  exactMarginalityFromBpsSelectionRules : SourceClaim
  orbifoldOrder_gt_one : orbifoldOrder > 1
  free_field_orbifold_construction : freeFieldOrbifoldConstruction
  n_four_superconformal_currents_survive_projection :
    nFourSuperconformalCurrentsSurviveProjection
  twisted_sector_ground_weight_formula : twistedSectorGroundWeightFormula
  twisted_chiral_primaries_constructed : twistedChiralPrimariesConstructed
  marginal_descendants_from_n_four_supercharges : marginalDescendantsFromNFourSupercharges
  exact_marginality_from_bps_selection_rules : exactMarginalityFromBpsSelectionRules

/-- `C^2/Z_k` conformal-manifold geometry data. -/
structure OrbifoldConformalManifoldData where
  orbifoldOrder : Nat
  exactlyMarginalDimensionFormula : SourceClaim
  zamolodchikovMetricDefinition : SourceClaim
  kTwoAleMetricAndBFieldPeriodDictionary : SourceClaim
  singularAndRegularFixedPointsDistinguished : SourceClaim
  ns5RelativeModuliQuotientByPermutation : SourceClaim
  orbifoldOrder_gt_one : orbifoldOrder > 1
  exactly_marginal_dimension_formula : exactlyMarginalDimensionFormula
  zamolodchikov_metric_definition : zamolodchikovMetricDefinition
  k_two_ale_metric_and_b_field_period_dictionary : kTwoAleMetricAndBFieldPeriodDictionary
  singular_and_regular_fixed_points_distinguished : singularAndRegularFixedPointsDistinguished
  ns5_relative_moduli_quotient_by_permutation : ns5RelativeModuliQuotientByPermutation

/-- Massless wrapped-brane and gauge-enhancement data near orbifold singular points. -/
structure OrbifoldWrappedBraneGaugeEnhancementData where
  typeIIAStringCoupling : DimensionlessCoupling
  wrappedD2BpsMassFormula : SourceClaim
  wrappedD2MassVanishesAtSingularPoint : SourceClaim
  sixDimensionalAbelianToSUkEnhancement : SourceClaim
  wrappedD2IdentifiedWithWBoson : SourceClaim
  typeIIAStringCoupling_pos : typeIIAStringCoupling > 0
  wrapped_d2_bps_mass_formula : wrappedD2BpsMassFormula
  wrapped_d2_mass_vanishes_at_singular_point : wrappedD2MassVanishesAtSingularPoint
  six_dimensional_abelian_to_suk_enhancement : sixDimensionalAbelianToSUkEnhancement
  wrapped_d2_identified_with_w_boson : wrappedD2IdentifiedWithWBoson

/-- D-branes in orbifold boundary-state/fractional-brane data. -/
structure OrbifoldFractionalBraneData where
  orbifoldOrder : Nat
  defectLineEndpointConstruction : SourceClaim
  orbifoldBoundaryStatePhaseSumConstruction : SourceClaim
  openSpectrumFromOrbifoldEigenvalueSectors : SourceClaim
  fractionalDzeroBranesLocalizedAtFixedPoint : SourceClaim
  fractionalMassOneOverKOfBulkDzero : SourceClaim
  aleDeformationMapsFractionalDzeroToWrappedDtwo : SourceClaim
  orbifoldOrder_gt_one : orbifoldOrder > 1
  defect_line_endpoint_construction : defectLineEndpointConstruction
  orbifold_boundary_state_phase_sum_construction : orbifoldBoundaryStatePhaseSumConstruction
  open_spectrum_from_orbifold_eigenvalue_sectors : openSpectrumFromOrbifoldEigenvalueSectors
  fractional_dzero_branes_localized_at_fixed_point : fractionalDzeroBranesLocalizedAtFixedPoint
  fractional_mass_one_over_k_of_bulk_dzero : fractionalMassOneOverKOfBulkDzero
  ale_deformation_maps_fractional_dzero_to_wrapped_dtwo :
    aleDeformationMapsFractionalDzeroToWrappedDtwo

/-- DSLST double-scaling background and exact coset realization data. -/
structure DslstDoubleScalingData where
  ns5Count : Nat
  asymptoticStringCoupling : DimensionlessCoupling
  ringRadiusScale : LengthScale
  doubleScalingLimitRhoZeroWithFixedRescaledCoupling : SourceClaim
  tDualCigarTimesBellWithZkQuotient : SourceClaim
  exactSl2TimesSu2CosetQuotientDescription : SourceClaim
  ns5Count_pos : ns5Count > 0
  asymptoticStringCoupling_pos : asymptoticStringCoupling > 0
  ringRadiusScale_pos : ringRadiusScale > 0
  double_scaling_limit_rho_zero_with_fixed_rescaled_coupling :
    doubleScalingLimitRhoZeroWithFixedRescaledCoupling
  t_dual_cigar_times_bell_with_zk_quotient : tDualCigarTimesBellWithZkQuotient
  exact_sl2_times_su2_coset_quotient_description : exactSl2TimesSu2CosetQuotientDescription

/-- `N=2` supersymmetric `SU(2)_k/U(1)` coset data in DSLST. -/
structure DslstSu2CosetData where
  levelK : Nat
  su2CosetCentralChargeFormula : SourceClaim
  nTwoSupercurrentAndRCurrentConstruction : SourceClaim
  bosonizedParafermionIdentification : SourceClaim
  spectralFlowAndFieldIdentificationRules : SourceClaim
  modularInvariantSelectionRules : SourceClaim
  emergentZkSymmetryFromStrongCoupling : SourceClaim
  levelK_gt_one : levelK > 1
  su2_coset_central_charge_formula : su2CosetCentralChargeFormula
  n_two_supercurrent_and_r_current_construction : nTwoSupercurrentAndRCurrentConstruction
  bosonized_parafermion_identification : bosonizedParafermionIdentification
  spectral_flow_and_field_identification_rules : spectralFlowAndFieldIdentificationRules
  modular_invariant_selection_rules : modularInvariantSelectionRules
  emergent_zk_symmetry_from_strong_coupling : emergentZkSymmetryFromStrongCoupling

/-- `N=2` supersymmetric `SL(2,R)_k/U(1)` coset data in DSLST. -/
structure DslstSl2CosetData where
  levelK : Nat
  sl2CosetCentralChargeFormula : SourceClaim
  continuousAndDiscreteSeriesSpectrum : SourceClaim
  windingIntegralityConstraint : SourceClaim
  asymptoticCigarReflectionRelation : SourceClaim
  spectralFlowConstraintsForCigarSpectrum : SourceClaim
  exactCigarSigmaModelDictionary : SourceClaim
  levelK_pos : levelK > 0
  sl2_coset_central_charge_formula : sl2CosetCentralChargeFormula
  continuous_and_discrete_series_spectrum : continuousAndDiscreteSeriesSpectrum
  winding_integrality_constraint : windingIntegralityConstraint
  asymptotic_cigar_reflection_relation : asymptoticCigarReflectionRelation
  spectral_flow_constraints_for_cigar_spectrum : spectralFlowConstraintsForCigarSpectrum
  exact_cigar_sigma_model_dictionary : exactCigarSigmaModelDictionary

/-- Mirror relation between cigar coset and `N=2` Liouville data. -/
structure DslstLiouvilleMirrorData where
  levelK : Nat
  asymptoticLinearDilatonPlusCircleSystem : SourceClaim
  nTwoScaWithBackgroundCharge : SourceClaim
  liouvilleInteractionFromChiralPrimaryDeformation : SourceClaim
  superspaceLiouvilleAction : SourceClaim
  cigarLiouvilleMirrorEquivalence : SourceClaim
  levelK_pos : levelK > 0
  asymptotic_linear_dilaton_plus_circle_system : asymptoticLinearDilatonPlusCircleSystem
  n_two_sca_with_background_charge : nTwoScaWithBackgroundCharge
  liouville_interaction_from_chiral_primary_deformation :
    liouvilleInteractionFromChiralPrimaryDeformation
  superspace_liouville_action : superspaceLiouvilleAction
  cigar_liouville_mirror_equivalence : cigarLiouvilleMirrorEquivalence

/-- DSLST physical-state spectrum and six-dimensional interpretation data. -/
structure DslstMasslessSpectrumData where
  levelK : Nat
  zkOrbifoldProjectionConstraints : SourceClaim
  gsoConstraintsFromIntegralRCharges : SourceClaim
  masslessNsNsScalarQuantumNumbers : SourceClaim
  masslessRrQuantumNumbers : SourceClaim
  sixDimensionalRelativeNs5ModuliInterpretation : SourceClaim
  littleStringLimitAtVanishingSeparation : SourceClaim
  levelK_gt_one : levelK > 1
  zk_orbifold_projection_constraints : zkOrbifoldProjectionConstraints
  gso_constraints_from_integral_r_charges : gsoConstraintsFromIntegralRCharges
  massless_ns_ns_scalar_quantum_numbers : masslessNsNsScalarQuantumNumbers
  massless_rr_quantum_numbers : masslessRrQuantumNumbers
  six_dimensional_relative_ns5_moduli_interpretation :
    sixDimensionalRelativeNs5ModuliInterpretation
  little_string_limit_at_vanishing_separation : littleStringLimitAtVanishingSeparation

/-- Conifold geometry data for singular, deformed, and resolved phases. -/
structure ConifoldGeometryData where
  deformationParameterAbs : Real
  resolutionParameter : Real
  conifoldEquationAndTOneOneMetric : SourceClaim
  holomorphicDeterminantConstraintDescription : SourceClaim
  deformedConifoldRicciFlatMetric : SourceClaim
  minimalThreeSphereAtTip : SourceClaim
  resolvedConifoldRicciFlatMetric : SourceClaim
  flopTransitionExchangingTwoSpheres : SourceClaim
  deformationParameterAbs_pos : deformationParameterAbs > 0
  resolutionParameter_pos : resolutionParameter > 0
  conifold_equation_and_t_one_one_metric : conifoldEquationAndTOneOneMetric
  holomorphic_determinant_constraint_description : holomorphicDeterminantConstraintDescription
  deformed_conifold_ricci_flat_metric : deformedConifoldRicciFlatMetric
  minimal_three_sphere_at_tip : minimalThreeSphereAtTip
  resolved_conifold_ricci_flat_metric : resolvedConifoldRicciFlatMetric
  flop_transition_exchanging_two_spheres : flopTransitionExchangingTwoSpheres

/-- Type-IIB conifold transition data with wrapped D3-hypermultiplet resolution. -/
structure ConifoldTypeIibTransitionData where
  complexStructurePeriod : Complex
  wrappedD3Mass : InvariantMass
  holomorphicThreeFormPeriods : SourceClaim
  specialKahlerMetricFromPeriods : SourceClaim
  logarithmicMetricBehaviorNearConifoldPoint : SourceClaim
  wrappedD3HypermultipletBecomesMasslessAtVanishingPeriod : SourceClaim
  wilsonianVectorPlusChargedHyperDescription : SourceClaim
  oneLoopHyperContributionReproducesLogPrepotentialTerm : SourceClaim
  coulombAndHiggsBranchesMapToDeformedAndResolvedPhases : SourceClaim
  wrappedD3Mass_nonneg : wrappedD3Mass ≥ 0
  holomorphic_three_form_periods : holomorphicThreeFormPeriods
  special_kahler_metric_from_periods : specialKahlerMetricFromPeriods
  logarithmic_metric_behavior_near_conifold_point : logarithmicMetricBehaviorNearConifoldPoint
  wrapped_d3_hypermultiplet_becomes_massless_at_vanishing_period :
    wrappedD3HypermultipletBecomesMasslessAtVanishingPeriod
  wilsonian_vector_plus_charged_hyper_description : wilsonianVectorPlusChargedHyperDescription
  one_loop_hyper_contribution_reproduces_log_prepotential_term :
    oneLoopHyperContributionReproducesLogPrepotentialTerm
  coulomb_and_higgs_branches_map_to_deformed_and_resolved_phases :
    coulombAndHiggsBranchesMapToDeformedAndResolvedPhases

/-- Type-IIA conifold transition data with complexified Kahler modulus and wrapped D2 states. -/
structure ConifoldTypeIiaTransitionData where
  complexifiedKahlerModulus : Complex
  wrappedD2Mass : InvariantMass
  harmonicOneOneModeForKahlerVariation : SourceClaim
  complexifiedKahlerPeriodDefinition : SourceClaim
  perturbativeCubicPrepotentialFromPecceiQuinnSymmetry : SourceClaim
  worldsheetInstantonsBreakContinuousShiftToIntegerLattice : SourceClaim
  wrappedD2D0TowerRealization : SourceClaim
  oneLoopHypermultipletShiftMatchesLogSingularity : SourceClaim
  wrappedD2Mass_nonneg : wrappedD2Mass ≥ 0
  harmonic_one_one_mode_for_kahler_variation : harmonicOneOneModeForKahlerVariation
  complexified_kahler_period_definition : complexifiedKahlerPeriodDefinition
  perturbative_cubic_prepotential_from_peccei_quinn_symmetry :
    perturbativeCubicPrepotentialFromPecceiQuinnSymmetry
  worldsheet_instantons_break_continuous_shift_to_integer_lattice :
    worldsheetInstantonsBreakContinuousShiftToIntegerLattice
  wrapped_d2_d0_tower_realization : wrappedD2D0TowerRealization
  one_loop_hypermultiplet_shift_matches_log_singularity :
    oneLoopHypermultipletShiftMatchesLogSingularity

/-- Worldsheet-instanton data for the resolved-conifold prepotential. -/
structure ConifoldWorldsheetInstantonData where
  InstantonConfiguration : Type
  selectedConfiguration : InstantonConfiguration
  windingNumber : Nat
  windingNumberOf : InstantonConfiguration → Nat
  complexifiedKahlerModulus : Complex
  instantonActionFunctional : QFT.PathIntegral.ComplexActionFunctional InstantonConfiguration
  holomorphicMapsToExceptionalSphere : SourceClaim
  rationalMapModuliSpaceWithNonzeroResultant : SourceClaim
  topologicalTwistLocalization : SourceClaim
  fermionZeroModeCountingAndCurvatureInsertion : SourceClaim
  degreeKContributionWeightExpTwoPiIKt : SourceClaim
  instantonCoefficientAkEqualsInverseKCube : SourceClaim
  windingNumber_pos : windingNumber > 0
  windingNumberOf_selected_eq : windingNumberOf selectedConfiguration = windingNumber
  instantonActionFunctional_eval_eq :
    instantonActionFunctional.eval selectedConfiguration =
      -2 * Real.pi * Complex.I * (windingNumber : Complex) * complexifiedKahlerModulus
  holomorphic_maps_to_exceptional_sphere : holomorphicMapsToExceptionalSphere
  rational_map_moduli_space_with_nonzero_resultant : rationalMapModuliSpaceWithNonzeroResultant
  topological_twist_localization : topologicalTwistLocalization
  fermion_zero_mode_counting_and_curvature_insertion :
    fermionZeroModeCountingAndCurvatureInsertion
  degree_k_contribution_weight_exp_two_pi_i_kt : degreeKContributionWeightExpTwoPiIKt
  instanton_coefficient_ak_equals_inverse_k_cube : instantonCoefficientAkEqualsInverseKCube

/-- Singular-conifold CFT data from GLSM and effective Liouville limit. -/
structure ConifoldSingularCftData where
  fiParameter : Real
  glsmChargeAssignmentTwoPositiveTwoNegative : SourceClaim
  twoSmallResolutionsByFiSign : SourceClaim
  dualTwistedSuperpotentialDescription : SourceClaim
  conifoldPointRunawayDirectionAndExtraLightModes : SourceClaim
  nTwoLiouvilleInfraredDescriptionAtKOne : SourceClaim
  glsm_charge_assignment_two_positive_two_negative : glsmChargeAssignmentTwoPositiveTwoNegative
  two_small_resolutions_by_fi_sign : twoSmallResolutionsByFiSign
  dual_twisted_superpotential_description : dualTwistedSuperpotentialDescription
  conifold_point_runaway_direction_and_extra_light_modes :
    conifoldPointRunawayDirectionAndExtraLightModes
  n_two_liouville_infrared_description_at_k_one : nTwoLiouvilleInfraredDescriptionAtKOne

/-- M-theory orbifold-singularity data from the `C^2/Z_k` locus. -/
structure MTheoryOrbifoldSingularityData where
  orbifoldOrder : Nat
  elevenDimensionalPlanckMass : MassScale
  sevenDimensionalGaugeCoupling : CouplingScale
  mTheoryLimitOfCoincidentD6Branes : SourceClaim
  localizedSevenDimensionalSUkGaugeSector : SourceClaim
  gaugeCouplingIndependentOfMTheoryCircleRadius : SourceClaim
  instantonStringToM2Identification : SourceClaim
  m2TensionMatchesInstantonAction : SourceClaim
  orbifoldOrder_gt_one : orbifoldOrder > 1
  elevenDimensionalPlanckMass_pos : elevenDimensionalPlanckMass > 0
  sevenDimensionalGaugeCoupling_pos : sevenDimensionalGaugeCoupling > 0
  m_theory_limit_of_coincident_d6_branes : mTheoryLimitOfCoincidentD6Branes
  localized_seven_dimensional_suk_gauge_sector : localizedSevenDimensionalSUkGaugeSector
  gauge_coupling_independent_of_m_theory_circle_radius :
    gaugeCouplingIndependentOfMTheoryCircleRadius
  instanton_string_to_m2_identification : instantonStringToM2Identification
  m2_tension_matches_instanton_action : m2TensionMatchesInstantonAction

/-- `G_2` cone smoothing data and three-branch geometric transition structure. -/
structure MTheoryGTwoConeData where
  coneScale : LengthScale
  cThreePeriodAngle : Angle
  gTwoHolonomyFromCovariantlyConstantSpinor : SourceClaim
  associativeAndCoassociativeClosedForms : SourceClaim
  coneOverS3TimesS3QuotientGeometry : SourceClaim
  trialityPermutationSymmetryOnThreeCycles : SourceClaim
  threeSmoothBranchesByFillingDistinctCycles : SourceClaim
  complexModulusCombinesVolumeAndCThreePeriod : SourceClaim
  m2InstantonActionAsMinusTwoPiIT : SourceClaim
  coneScale_pos : coneScale > 0
  g_two_holonomy_from_covariantly_constant_spinor : gTwoHolonomyFromCovariantlyConstantSpinor
  associative_and_coassociative_closed_forms : associativeAndCoassociativeClosedForms
  cone_over_s3_times_s3_quotient_geometry : coneOverS3TimesS3QuotientGeometry
  triality_permutation_symmetry_on_three_cycles : trialityPermutationSymmetryOnThreeCycles
  three_smooth_branches_by_filling_distinct_cycles : threeSmoothBranchesByFillingDistinctCycles
  complex_modulus_combines_volume_and_c_three_period : complexModulusCombinesVolumeAndCThreePeriod
  m2_instanton_action_as_minus_two_pi_i_t : m2InstantonActionAsMinusTwoPiIT

/-- Quantum moduli-space data for asymptotically conical M-theory vacua. -/
structure MTheoryQuantumModuliData where
  eta1 : Complex
  eta2 : Complex
  eta3 : Complex
  asymptoticMetricAndCThreePeriodsDefineEta : SourceClaim
  anomalyShiftedPhaseConstraint : SourceClaim
  trialityInvarianceConstraints : SourceClaim
  quantumCurveEquation : SourceClaim
  smoothConnectionOfThreeSemiclassicalBranches : SourceClaim
  eta_product_eq : eta1 * eta2 * eta3 = (-1 : Complex)
  eta_curve_eq : eta2 * (1 - eta3) = (1 : Complex)
  asymptotic_metric_and_c_three_periods_define_eta : asymptoticMetricAndCThreePeriodsDefineEta
  anomaly_shifted_phase_constraint : anomalyShiftedPhaseConstraint
  triality_invariance_constraints : trialityInvarianceConstraints
  quantum_curve_equation : quantumCurveEquation
  smooth_connection_of_three_semiclassical_branches :
    smoothConnectionOfThreeSemiclassicalBranches

end PhysicsLogic.StringTheory
