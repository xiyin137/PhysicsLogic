import PhysicsLogic.StringTheory.SourceClaims
import PhysicsLogic.QFT.PathIntegral.ActionAndMeasure
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace PhysicsLogic.StringTheory

set_option autoImplicit false


/-- Heterotic/type-I strong-weak duality dictionary data. -/
structure HeteroticTypeIDualityData where
  einsteinFrameActionsMatched : SourceClaim
  dilatonIdentificationPhiHetEqualsMinusPhiI : SourceClaim
  heteroticFundamentalStringMatchesTypeID1Tension : SourceClaim
  heteroticNs5MapsToTypeID5 : SourceClaim
  oneLoopHetAndTreeTypeIAnomalyCouplingsMatch : SourceClaim
  nonBpsTypeID0MatchesHetSo32SpinorStates : SourceClaim
  einstein_frame_actions_matched : einsteinFrameActionsMatched
  dilaton_identification_phi_het_equals_minus_phi_i :
    dilatonIdentificationPhiHetEqualsMinusPhiI
  heterotic_fundamental_string_matches_type_i_d1_tension :
    heteroticFundamentalStringMatchesTypeID1Tension
  heterotic_ns5_maps_to_type_i_d5 : heteroticNs5MapsToTypeID5
  one_loop_het_and_tree_type_i_anomaly_couplings_match :
    oneLoopHetAndTreeTypeIAnomalyCouplingsMatch
  non_bps_type_i_d0_matches_het_so32_spinor_states :
    nonBpsTypeID0MatchesHetSo32SpinorStates

/-- Type-II NS5-brane BPS supergravity-solution data. -/
structure TypeIINs5BpsData where
  ns5Charge : Nat
  hFluxDiracQuantization : SourceClaim
  bpsMetricDilatonAndHFluxAnsatz : SourceClaim
  killingSpinorProjectionHalfBps : SourceClaim
  ns5StringFrameSolutionWithHarmonicUofr : SourceClaim
  ns5TensionScalesAsInverseStringCouplingSquared : SourceClaim
  ns5Charge_pos : ns5Charge > 0
  h_flux_dirac_quantization : hFluxDiracQuantization
  bps_metric_dilaton_and_h_flux_ansatz : bpsMetricDilatonAndHFluxAnsatz
  killing_spinor_projection_half_bps : killingSpinorProjectionHalfBps
  ns5_string_frame_solution_with_harmonic_uofr :
    ns5StringFrameSolutionWithHarmonicUofr
  ns5_tension_scales_as_inverse_string_coupling_squared :
    ns5TensionScalesAsInverseStringCouplingSquared

/-- NS5 throat worldsheet SCFT data. -/
structure Ns5ThroatScftData where
  levelK : Nat
  nearThroatLinearDilatonAndS3Geometry : SourceClaim
  worldsheetFactorizationR15LinearDilatonSU2k : SourceClaim
  littleStringTheoryInterpretation : SourceClaim
  exactWzwDescriptionForLevelAtLeastTwo : SourceClaim
  levelK_pos : levelK > 0
  near_throat_linear_dilaton_and_s3_geometry : nearThroatLinearDilatonAndS3Geometry
  worldsheet_factorization_r15_linear_dilaton_su2k :
    worldsheetFactorizationR15LinearDilatonSU2k
  little_string_theory_interpretation : littleStringTheoryInterpretation
  exact_wzw_description_for_level_at_least_two : exactWzwDescriptionForLevelAtLeastTwo

/-- Heterotic NS5/gauge-instanton correspondence data. -/
structure HeteroticNs5InstantonData where
  hhatFluxQuantizationAtInfinity : SourceClaim
  supersymmetryRequiresSelfDualGaugeInstanton : SourceClaim
  modifiedBianchiSourcesDilatonProfile : SourceClaim
  instantonNumberQuantization : SourceClaim
  smallInstantonLimitMatchesHeteroticNs5 : SourceClaim
  heteroticNs5ToTypeID5DualityConsistency : SourceClaim
  hhat_flux_quantization_at_infinity : hhatFluxQuantizationAtInfinity
  supersymmetry_requires_self_dual_gauge_instanton :
    supersymmetryRequiresSelfDualGaugeInstanton
  modified_bianchi_sources_dilaton_profile : modifiedBianchiSourcesDilatonProfile
  instanton_number_quantization : instantonNumberQuantization
  small_instanton_limit_matches_heterotic_ns5 : smallInstantonLimitMatchesHeteroticNs5
  heterotic_ns5_to_type_i_d5_duality_consistency :
    heteroticNs5ToTypeID5DualityConsistency

/-- Type-IIB S-duality and modular-coupling data. -/
structure TypeIibSdualityData where
  lowEnergySl2RActsOnAxioDilatonAndTwoForms : SourceClaim
  exactStringDualityReducedToSl2Z : SourceClaim
  fourGravitonR4CouplingObeysModularLaplacianEquation : SourceClaim
  eisensteinEThreeHalfSolutionSelectedByDualityAndAsymptotics : SourceClaim
  oneLoopAndDInstantonChecksMatchModularPrediction : SourceClaim
  low_energy_sl2r_acts_on_axio_dilaton_and_two_forms :
    lowEnergySl2RActsOnAxioDilatonAndTwoForms
  exact_string_duality_reduced_to_sl2z : exactStringDualityReducedToSl2Z
  four_graviton_r4_coupling_obeys_modular_laplacian_equation :
    fourGravitonR4CouplingObeysModularLaplacianEquation
  eisenstein_e_three_half_solution_selected_by_duality_and_asymptotics :
    eisensteinEThreeHalfSolutionSelectedByDualityAndAsymptotics
  one_loop_and_d_instanton_checks_match_modular_prediction :
    oneLoopAndDInstantonChecksMatchModularPrediction

/-- `(p,q)` string and 5-brane bound-state data in type IIB. -/
structure PqStringsFiveBranesData where
  d1WorldvolumeElectricFluxQuantization : SourceClaim
  f1D1ExchangedBySGenerator : SourceClaim
  pOneBoundStateTensionFormula : SourceClaim
  generalPqStringTensionFormula : SourceClaim
  sl2zOrbitGeneratesPqFiveBraneFamily : SourceClaim
  d1_worldvolume_electric_flux_quantization : d1WorldvolumeElectricFluxQuantization
  f1_d1_exchanged_by_s_generator : f1D1ExchangedBySGenerator
  p_one_bound_state_tension_formula : pOneBoundStateTensionFormula
  general_pq_string_tension_formula : generalPqStringTensionFormula
  sl2z_orbit_generates_pq_five_brane_family : sl2zOrbitGeneratesPqFiveBraneFamily

/-- Black p-brane supergravity dictionary data. -/
structure BlackPBraneData where
  braneDimension : Nat
  braneNumber : Nat
  rrFluxQuantizationCondition : SourceClaim
  bpsBlackBraneWarpedMetricAndFieldStrength : SourceClaim
  radiusAndChargeDictionaryWithBraneNumber : SourceClaim
  supergravityValidityConditionsLargeNAndLargeEffectiveCoupling : SourceClaim
  braneDimension_le_eight : braneDimension ≤ 8
  braneNumber_pos : braneNumber > 0
  rr_flux_quantization_condition : rrFluxQuantizationCondition
  bps_black_brane_warped_metric_and_field_strength :
    bpsBlackBraneWarpedMetricAndFieldStrength
  radius_and_charge_dictionary_with_brane_number : radiusAndChargeDictionaryWithBraneNumber
  supergravity_validity_conditions_large_n_and_large_effective_coupling :
    supergravityValidityConditionsLargeNAndLargeEffectiveCoupling

/-- D7/F-theory monodromy-geometry dictionary data. -/
structure D7FTheoryData where
  axioDilatonHasSl2ZMonodromyProfile : SourceClaim
  jInvariantEllipticFibrationAnsatz : SourceClaim
  supersymmetryKillingSpinorConstraintApplied : SourceClaim
  fTheoryOnEllipticK3Interpretation : SourceClaim
  senLimitMatchedToTypeIIBOrientifold : SourceClaim
  axio_dilaton_has_sl2z_monodromy_profile : axioDilatonHasSl2ZMonodromyProfile
  j_invariant_elliptic_fibration_ansatz : jInvariantEllipticFibrationAnsatz
  supersymmetry_killing_spinor_constraint_applied :
    supersymmetryKillingSpinorConstraintApplied
  f_theory_on_elliptic_k3_interpretation : fTheoryOnEllipticK3Interpretation
  sen_limit_matched_to_type_iib_orientifold : senLimitMatchedToTypeIIBOrientifold

/-- M-theory / type-IIA circle-reduction dictionary data. -/
structure MTheoryTypeIIACircleData where
  elevenDimensionalReductionReproducesTypeIIAFields : SourceClaim
  kkMomentumModesMapToD0BoundStates : SourceClaim
  mTheoryCircleRadiusMatchesTypeIIAStringCoupling : SourceClaim
  elevenDimensionalPlanckScaleDictionary : SourceClaim
  mTheoryAsStrongCouplingCompletionOfTypeIIA : SourceClaim
  eleven_dimensional_reduction_reproduces_type_iia_fields :
    elevenDimensionalReductionReproducesTypeIIAFields
  kk_momentum_modes_map_to_d0_bound_states : kkMomentumModesMapToD0BoundStates
  m_theory_circle_radius_matches_type_iia_string_coupling :
    mTheoryCircleRadiusMatchesTypeIIAStringCoupling
  eleven_dimensional_planck_scale_dictionary : elevenDimensionalPlanckScaleDictionary
  m_theory_as_strong_coupling_completion_of_type_iia :
    mTheoryAsStrongCouplingCompletionOfTypeIIA

/-- M2/M5 tension-and-wrapping dictionary data. -/
structure M2M5DictionaryData where
  m2ElectricChargeUnderC3 : SourceClaim
  m5MagneticChargeUnderC3 : SourceClaim
  m2AndM5TensionsScaleOnlyWithM11 : SourceClaim
  wrappedM2MatchesFundamentalStringTension : SourceClaim
  wrappedM5MatchesD4Tension : SourceClaim
  m2_electric_charge_under_c3 : m2ElectricChargeUnderC3
  m5_magnetic_charge_under_c3 : m5MagneticChargeUnderC3
  m2_and_m5_tensions_scale_only_with_m11 : m2AndM5TensionsScaleOnlyWithM11
  wrapped_m2_matches_fundamental_string_tension : wrappedM2MatchesFundamentalStringTension
  wrapped_m5_matches_d4_tension : wrappedM5MatchesD4Tension

/-- D6 / Kaluza-Klein monopole uplift data. -/
structure D6KkMonopoleData where
  taubNUTMetricUsedForMonopoleGeometry : SourceClaim
  d6BraneMappedToKkMonopoleChargeSector : SourceClaim
  smoothCoreUpToExpectedOrbifoldIdentification : SourceClaim
  halfBpsKillingSpinorsPreserved : SourceClaim
  upliftDictionaryMatchesTypeIIAParameterRelations : SourceClaim
  taub_nut_metric_used_for_monopole_geometry : taubNUTMetricUsedForMonopoleGeometry
  d6_brane_mapped_to_kk_monopole_charge_sector : d6BraneMappedToKkMonopoleChargeSector
  smooth_core_up_to_expected_orbifold_identification :
    smoothCoreUpToExpectedOrbifoldIdentification
  half_bps_killing_spinors_preserved : halfBpsKillingSpinorsPreserved
  uplift_dictionary_matches_type_iia_parameter_relations :
    upliftDictionaryMatchesTypeIIAParameterRelations

/-- M-theory higher-derivative protected-coupling data. -/
structure MTheoryHigherDerivativeData where
  iiaToMTheoryDecompactificationLimit : SourceClaim
  rFourCouplingFromProtectedTypeIIAData : SourceClaim
  dFourRFourConstraintAndD6RFourInformation : SourceClaim
  protectedTermsSurviveStrongCouplingLimit : SourceClaim
  genericHigherDerivativeMTheoryCorrectionsUnknownBeyondProtectedSector : SourceClaim
  iia_to_m_theory_decompactification_limit : iiaToMTheoryDecompactificationLimit
  r_four_coupling_from_protected_type_iia_data : rFourCouplingFromProtectedTypeIIAData
  d_four_r_four_constraint_and_d6_r_four_information :
    dFourRFourConstraintAndD6RFourInformation
  protected_terms_survive_strong_coupling_limit : protectedTermsSurviveStrongCouplingLimit
  generic_higher_derivative_m_theory_corrections_unknown_beyond_protected_sector :
    genericHigherDerivativeMTheoryCorrectionsUnknownBeyondProtectedSector

/-- Circle-compactified hetE/hetO Narain-lattice T-duality data. -/
structure HeteroticCircleTdualityData where
  narainLatticeWilsonLineDeformation : SourceClaim
  specificHetEAndHetOWilsonLineBackgroundsChosen : SourceClaim
  latticeEmbeddingIsomorphismConstructedExplicitly : SourceClaim
  radiusInversionWithRightMoverSignFlipApplied : SourceClaim
  dualCompactificationBackgroundGaugeBreakingToSo16TimesSo16 : SourceClaim
  narain_lattice_wilson_line_deformation : narainLatticeWilsonLineDeformation
  specific_het_e_and_het_o_wilson_line_backgrounds_chosen :
    specificHetEAndHetOWilsonLineBackgroundsChosen
  lattice_embedding_isomorphism_constructed_explicitly :
    latticeEmbeddingIsomorphismConstructedExplicitly
  radius_inversion_with_right_mover_sign_flip_applied :
    radiusInversionWithRightMoverSignFlipApplied
  dual_compactification_background_gauge_breaking_to_so16_times_so16 :
    dualCompactificationBackgroundGaugeBreakingToSo16TimesSo16

/-- Strong-coupling hetE to M-theory-on-interval dictionary data. -/
structure HeteroticStrongCouplingIntervalData where
  dualityChainHetEToMTheoryInterval : SourceClaim
  mTheoryIntervalLengthScalesWithHetECoupling : SourceClaim
  boundaryGaugeSymmetryEnhancedToE8TimesE8 : SourceClaim
  heteroticStringRealizedAsStretchedM2 : SourceClaim
  boundaryGaugeCouplingMatchesPlanckScaleDictionary : SourceClaim
  duality_chain_het_e_to_m_theory_interval : dualityChainHetEToMTheoryInterval
  m_theory_interval_length_scales_with_het_e_coupling :
    mTheoryIntervalLengthScalesWithHetECoupling
  boundary_gauge_symmetry_enhanced_to_e8_times_e8 :
    boundaryGaugeSymmetryEnhancedToE8TimesE8
  heterotic_string_realized_as_stretched_m2 : heteroticStringRealizedAsStretchedM2
  boundary_gauge_coupling_matches_planck_scale_dictionary :
    boundaryGaugeCouplingMatchesPlanckScaleDictionary

/-- Horava-Witten bulk-boundary anomaly-inflow data. -/
structure HoravaWittenBoundaryData (BulkField BoundaryField : Type*) where
  effectiveActionFunctional :
    QFT.PathIntegral.ComplexActionFunctional (BulkField × BoundaryField)
  boundaryConditionForG4IncludesGaugeAndCurvatureChernClasses : SourceClaim
  c3GaugeShiftCompensatesBoundaryGaugeVariation : SourceClaim
  bulkChernSimonsTermGeneratesBoundaryAnomalyInflow : SourceClaim
  boundaryQuantumAnomalyPolynomialMatchedByInflow : SourceClaim
  c3WedgeX8GreenSchwarzLikeBulkCountertermIncluded : SourceClaim
  boundaryGaugeCouplingFixedByAnomalyCancellation : SourceClaim
  actionTreatedAsFunctionalNotScalarObservable : SourceClaim
  actionFunctionalAllowsComplexValues : SourceClaim
  boundary_condition_for_g4_includes_gauge_and_curvature_chern_classes :
    boundaryConditionForG4IncludesGaugeAndCurvatureChernClasses
  c3_gauge_shift_compensates_boundary_gauge_variation :
    c3GaugeShiftCompensatesBoundaryGaugeVariation
  bulk_chern_simons_term_generates_boundary_anomaly_inflow :
    bulkChernSimonsTermGeneratesBoundaryAnomalyInflow
  boundary_quantum_anomaly_polynomial_matched_by_inflow :
    boundaryQuantumAnomalyPolynomialMatchedByInflow
  c3_wedge_x8_green_schwarz_like_bulk_counterterm_included :
    c3WedgeX8GreenSchwarzLikeBulkCountertermIncluded
  boundary_gauge_coupling_fixed_by_anomaly_cancellation :
    boundaryGaugeCouplingFixedByAnomalyCancellation
  action_treated_as_functional_not_scalar_observable :
    actionTreatedAsFunctionalNotScalarObservable
  action_functional_allows_complex_values : actionFunctionalAllowsComplexValues

/-- Massive IIA / D8 / Romans-mass data. -/
structure MassiveIiaRomansD8Data where
  romansMassQuantizedInD8ChargeUnits : SourceClaim
  tDualAxionMonodromyDerivation : SourceClaim
  massiveIiaFieldStrengthDeformationsIncluded : SourceClaim
  dilatonPotentialFromRomansMassIncluded : SourceClaim
  isolatedD8GloballyInconsistentWithoutAdditionalSources : SourceClaim
  supersymmetricO8D8IntervalConfigurations : SourceClaim
  romans_mass_quantized_in_d8_charge_units : romansMassQuantizedInD8ChargeUnits
  t_dual_axion_monodromy_derivation : tDualAxionMonodromyDerivation
  massive_iia_field_strength_deformations_included :
    massiveIiaFieldStrengthDeformationsIncluded
  dilaton_potential_from_romans_mass_included : dilatonPotentialFromRomansMassIncluded
  isolated_d8_globally_inconsistent_without_additional_sources :
    isolatedD8GloballyInconsistentWithoutAdditionalSources
  supersymmetric_o8_d8_interval_configurations : supersymmetricO8D8IntervalConfigurations

end PhysicsLogic.StringTheory
