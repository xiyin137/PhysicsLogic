import PhysicsLogic.StringTheory.SourceClaims
import PhysicsLogic.QFT.PathIntegral.ActionAndMeasure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt

namespace PhysicsLogic.StringTheory

set_option autoImplicit false


/-- Worldsheet field-content and gauge-fixing data for heterotic strings. -/
structure HeteroticWorldsheetData where
  spacetimeDimension : ℕ
  leftMovingFermionCount : ℕ
  rightMovingTargetFermionCount : ℕ
  rightTargetFermionCount_matches_dimension :
    rightMovingTargetFermionCount = spacetimeDimension
  leftMatterCentralCharge : CentralCharge
  rightMatterCentralCharge : CentralCharge
  leftGhostCentralCharge : CentralCharge
  rightGhostCentralCharge : CentralCharge
  left_matter_formula :
    leftMatterCentralCharge =
      (spacetimeDimension : ℝ) + (leftMovingFermionCount : ℝ) / 2
  right_matter_formula :
    rightMatterCentralCharge =
      (spacetimeDimension : ℝ) + (rightMovingTargetFermionCount : ℝ) / 2
  left_ghost_formula : leftGhostCentralCharge = -26
  right_ghost_formula : rightGhostCentralCharge = -15
  left_central_charge_cancels : leftMatterCentralCharge + leftGhostCentralCharge = 0
  right_central_charge_cancels : rightMatterCentralCharge + rightGhostCentralCharge = 0
  localChiralSupersymmetry : SourceClaim
  superconformalGaugeFixing01 : SourceClaim
  totalCentralChargeCancels : SourceClaim
  gravitationalAndWeylAnomalyCanceled : SourceClaim
  local_chiral_supersymmetry : localChiralSupersymmetry
  superconformal_gauge_fixing_01 : superconformalGaugeFixing01
  total_central_charge_cancels_claim : totalCentralChargeCancels
  gravitational_and_weyl_anomaly_canceled : gravitationalAndWeylAnomalyCanceled

/-- The critical heterotic field-content counts follow from left/right
central-charge cancellation bookkeeping in the worldsheet data. -/
theorem heterotic_worldsheet_data_implies_critical_counts
    (data : HeteroticWorldsheetData) :
    data.spacetimeDimension = 10 ∧
      data.rightMovingTargetFermionCount = 10 ∧
      data.leftMovingFermionCount = 32 := by
  have h_right_cancel :
      (data.spacetimeDimension : ℝ) + (data.rightMovingTargetFermionCount : ℝ) / 2 - 15 = 0 := by
    calc
      (data.spacetimeDimension : ℝ) + (data.rightMovingTargetFermionCount : ℝ) / 2 - 15
          = data.rightMatterCentralCharge + data.rightGhostCentralCharge := by
            rw [data.right_matter_formula, data.right_ghost_formula]
            ring
      _ = 0 := data.right_central_charge_cancels
  have h_right_count :
      (data.rightMovingTargetFermionCount : ℝ) = (data.spacetimeDimension : ℝ) := by
    norm_num [data.rightTargetFermionCount_matches_dimension]
  have h_dim_real : (data.spacetimeDimension : ℝ) = 10 := by
    nlinarith [h_right_cancel, h_right_count]
  have h_dim : data.spacetimeDimension = 10 :=
    Nat.cast_injective h_dim_real
  have h_right : data.rightMovingTargetFermionCount = 10 := by
    simpa [data.rightTargetFermionCount_matches_dimension] using h_dim
  have h_left_cancel :
      (data.spacetimeDimension : ℝ) + (data.leftMovingFermionCount : ℝ) / 2 - 26 = 0 := by
    calc
      (data.spacetimeDimension : ℝ) + (data.leftMovingFermionCount : ℝ) / 2 - 26
          = data.leftMatterCentralCharge + data.leftGhostCentralCharge := by
            rw [data.left_matter_formula, data.left_ghost_formula]
            ring
      _ = 0 := data.left_central_charge_cancels
  have h_left_real : (data.leftMovingFermionCount : ℝ) = 32 := by
    nlinarith [h_left_cancel, h_dim_real]
  have h_left : data.leftMovingFermionCount = 32 :=
    Nat.cast_injective h_left_real
  exact ⟨h_dim, h_right, h_left⟩

/-- GSO/chiral-CFT data for the left-moving fermion system in heterotic strings. -/
structure HeteroticLambdaGsoData where
  rightMovingChiralGsoApplied : SourceClaim
  leftMovingChiralGsoApplied : SourceClaim
  so32CurrentAlgebraRealized : SourceClaim
  e8TimesE8CurrentAlgebraRealized : SourceClaim
  narainGamma16Realization : SourceClaim
  narainGamma8PlusGamma8Realization : SourceClaim
  modularInvariantProjection : SourceClaim
  right_moving_chiral_gso_applied : rightMovingChiralGsoApplied
  left_moving_chiral_gso_applied : leftMovingChiralGsoApplied
  so32_current_algebra_realized : so32CurrentAlgebraRealized
  e8_times_e8_current_algebra_realized : e8TimesE8CurrentAlgebraRealized
  narain_gamma16_realization : narainGamma16Realization
  narain_gamma8_plus_gamma8_realization : narainGamma8PlusGamma8Realization
  modular_invariant_projection : modularInvariantProjection

/-- Physical-state and spectrum data for the heterotic BRST construction. -/
structure HeteroticSpectrumData where
  alphaPrime : StringSlope
  momentumSq : MomentumSquaredScale
  leftOscillatorLevel : ℤ
  rightOscillatorLevel : ℤ
  brstCohomologyWithSiegelConstraint : SourceClaim
  rightChiralGsoProjection : SourceClaim
  tachyonFreeSpectrum : SourceClaim
  masslessNOneSupergravityMultipletPresent : SourceClaim
  masslessGaugeMultipletPresent : SourceClaim
  alpha_prime_pos : alphaPrime > 0
  left_level_matching :
    ((-alphaPrime / 4) * momentumSq).value = (leftOscillatorLevel : ℝ)
  right_level_matching :
    ((-alphaPrime / 4) * momentumSq).value = (rightOscillatorLevel : ℝ)
  left_oscillator_level_bound : leftOscillatorLevel ≥ -1
  right_oscillator_level_bound : rightOscillatorLevel ≥ 0
  brst_cohomology_with_siegel_constraint : brstCohomologyWithSiegelConstraint
  right_chiral_gso_projection : rightChiralGsoProjection
  tachyon_free_spectrum : tachyonFreeSpectrum
  massless_n_one_supergravity_multiplet_present :
    masslessNOneSupergravityMultipletPresent
  massless_gauge_multiplet_present : masslessGaugeMultipletPresent

/-- Perturbative heterotic amplitude prescription data. -/
structure HeteroticAmplitudePrescriptionData where
  genus : ℕ
  punctures : ℕ
  oddSupermoduliComplexDimension : ℤ
  phasePower : ℤ
  normalizationPrefactor : ComplexAmplitude
  contourIntegral : ComplexAmplitude
  amplitude : ComplexAmplitude
  antiholomorphicSupermoduliOnly : SourceClaim
  pcoReplacementEquivalent : SourceClaim
  spuriousSingularitiesControlled : SourceClaim
  odd_supermoduli_complex_dimension_eq :
    oddSupermoduliComplexDimension = 2 * (genus : ℤ) - 2 + (punctures : ℤ)
  phase_power_eq : phasePower = 3 * (genus : ℤ) - 3 + (punctures : ℤ)
  antiholomorphic_supermoduli_only : antiholomorphicSupermoduliOnly
  pco_replacement_equivalent : pcoReplacementEquivalent
  spurious_singularities_controlled : spuriousSingularitiesControlled
  amplitude_eq : amplitude = normalizationPrefactor * contourIntegral

/-- Tree-level coupling data in the 10D heterotic effective description. -/
structure HeteroticTreeEffectiveCouplingData where
  stringCoupling : DimensionlessCoupling
  alphaPrime : StringSlope
  gravitationalCoupling : CouplingScale
  yangMillsCoupling : CouplingScale
  gravitonThreePointContainsRiemannSqCorrection : SourceClaim
  gravitonThreePointHasNoRiemannCubeCorrection : SourceClaim
  gaugeThreePointMatchesYangMillsWithoutFcube : SourceClaim
  lowEnergyCompletionIsTenDimensionalNOneSupergravity : SourceClaim
  string_coupling_pos : stringCoupling > 0
  alpha_prime_pos : alphaPrime > 0
  gravitational_coupling_eq : gravitationalCoupling = Real.pi * stringCoupling
  yang_mills_coupling_from_string :
    yangMillsCoupling = 2 * Real.pi * stringCoupling / Real.sqrt alphaPrime
  yang_mills_coupling_from_gravity :
    yangMillsCoupling = 2 * gravitationalCoupling / Real.sqrt alphaPrime
  graviton_three_point_contains_riemann_sq_correction :
    gravitonThreePointContainsRiemannSqCorrection
  graviton_three_point_has_no_riemann_cube_correction :
    gravitonThreePointHasNoRiemannCubeCorrection
  gauge_three_point_matches_yang_mills_without_fcube :
    gaugeThreePointMatchesYangMillsWithoutFcube
  low_energy_completion_is_ten_dimensional_n_one_supergravity :
    lowEnergyCompletionIsTenDimensionalNOneSupergravity

/-- Green-Schwarz anomaly-cancellation data in heterotic perturbation theory. -/
structure HeteroticGreenSchwarzData where
  parityOddBTwoWedgeX8CouplingPresent : SourceClaim
  x8PolynomialMatchesGaugeGravitationalAnomaly : SourceClaim
  oddSpinStructureOneLoopFivePointContributionPresent : SourceClaim
  oneLoopBfFourExtractionConsistent : SourceClaim
  anomalyCancellationByBFieldVariation : SourceClaim
  parity_odd_b_two_wedge_x8_coupling_present : parityOddBTwoWedgeX8CouplingPresent
  x8_polynomial_matches_gauge_gravitational_anomaly :
    x8PolynomialMatchesGaugeGravitationalAnomaly
  odd_spin_structure_one_loop_five_point_contribution_present :
    oddSpinStructureOneLoopFivePointContributionPresent
  one_loop_bf_four_extraction_consistent : oneLoopBfFourExtractionConsistent
  anomaly_cancellation_by_b_field_variation : anomalyCancellationByBFieldVariation

/-- Data for non-BPS `SO(32)` spinor-state mass renormalization. -/
structure HeteroticNonBpsSpinorMassRenormalizationData where
  alphaPrime : StringSlope
  stringCoupling : DimensionlessCoupling
  classicalMassSq : MassSquaredScale
  oneLoopMassShiftSq : MassSquaredScale
  correctedMassSq : MassSquaredScale
  has128BosonsAnd128Fermions : SourceClaim
  stableAgainstDecayToMasslessStates : SourceClaim
  offShellOnePiFrameworkRequired : SourceClaim
  torusTwoPointAmplitudeControlsShift : SourceClaim
  alpha_prime_pos : alphaPrime > 0
  string_coupling_pos : stringCoupling > 0
  classical_mass_sq_eq : classicalMassSq = 4 / alphaPrime
  corrected_mass_sq_eq : correctedMassSq = classicalMassSq + oneLoopMassShiftSq
  one_loop_mass_shift_sq_pos : oneLoopMassShiftSq > 0
  has_128_bosons_and_128_fermions : has128BosonsAnd128Fermions
  stable_against_decay_to_massless_states : stableAgainstDecayToMasslessStates
  off_shell_one_pi_framework_required : offShellOnePiFrameworkRequired
  torus_two_point_amplitude_controls_shift : torusTwoPointAmplitudeControlsShift

/-- Background-field `(0,1)` sigma-model data for heterotic strings. -/
structure HeteroticBackgroundNlsmData where
  Configuration : Type
  actionFunctional : QFT.PathIntegral.ComplexActionFunctional Configuration
  alphaPrime : StringSlope
  hasMetricBackground : SourceClaim
  hasBFieldBackground : SourceClaim
  hasGaugeBundleBackground : SourceClaim
  worldsheet01Supersymmetry : SourceClaim
  gaugeTransformationActsOnLambdaFermions : SourceClaim
  bFieldTransformsUnderGaugeAndLorentzAnomalies : SourceClaim
  modifiedHThreeGaugeInvariant : SourceClaim
  modifiedBianchiIdentityIncludesF2AndR2 : SourceClaim
  oneLoopGaugeBetaIsCovariantDivergence : SourceClaim
  twoLoopMetricBetaIncludesRiemannSqAndFSq : SourceClaim
  alpha_prime_pos : alphaPrime > 0
  has_metric_background : hasMetricBackground
  has_b_field_background : hasBFieldBackground
  has_gauge_bundle_background : hasGaugeBundleBackground
  worldsheet_01_supersymmetry : worldsheet01Supersymmetry
  gauge_transformation_acts_on_lambda_fermions :
    gaugeTransformationActsOnLambdaFermions
  b_field_transforms_under_gauge_and_lorentz_anomalies :
    bFieldTransformsUnderGaugeAndLorentzAnomalies
  modified_h_three_gauge_invariant : modifiedHThreeGaugeInvariant
  modified_bianchi_identity_includes_f2_and_r2 :
    modifiedBianchiIdentityIncludesF2AndR2
  one_loop_gauge_beta_is_covariant_divergence : oneLoopGaugeBetaIsCovariantDivergence
  two_loop_metric_beta_includes_riemann_sq_and_f_sq :
    twoLoopMetricBetaIncludesRiemannSqAndFSq

/-- Calabi-Yau compactification with gauge-bundle data in heterotic strings. -/
structure HeteroticCalabiYauGaugeBundleData where
  complexDimension : ℕ
  targetKahler : SourceClaim
  gaugeFieldStrengthHermitian : SourceClaim
  worldsheetU1RSymmetryEnhancedTo02 : SourceClaim
  standardEmbeddingApplied : SourceClaim
  hHatThreeVanishesForFlatBInStandardEmbedding : SourceClaim
  preservesFourDimensionalNOneSupersymmetry : SourceClaim
  unbrokenGaugeGroupSO26TimesU1OrE6TimesE8 : SourceClaim
  complex_dimension_pos : complexDimension > 0
  target_kahler : targetKahler
  gauge_field_strength_hermitian : gaugeFieldStrengthHermitian
  worldsheet_u1_r_symmetry_enhanced_to_02 : worldsheetU1RSymmetryEnhancedTo02
  standard_embedding_applied : standardEmbeddingApplied
  h_hat_three_vanishes_for_flat_b_in_standard_embedding :
    hHatThreeVanishesForFlatBInStandardEmbedding
  preserves_four_dimensional_n_one_supersymmetry :
    preservesFourDimensionalNOneSupersymmetry
  unbroken_gauge_group_so26_times_u1_or_e6_times_e8 :
    unbrokenGaugeGroupSO26TimesU1OrE6TimesE8

/-- Strominger-system data for heterotic supersymmetric backgrounds. -/
structure HeteroticStromingerSystemData where
  complexStructureIntegrable : SourceClaim
  metricHermitianWithRespectToComplexStructure : SourceClaim
  gaugeBundleHolomorphic : SourceClaim
  hThreeEqualsIPartialMinusBarPartialOmega : SourceClaim
  hHatThreeReceivesAlphaPrimeChernSimonsCorrection : SourceClaim
  hermitianYangMillsCondition : SourceClaim
  secondChernCharacterConstraintSatisfied : SourceClaim
  torsionalConnectionHasSU3Holonomy : SourceClaim
  expMinusTwoPhiOmegaClosedAndHolomorphic : SourceClaim
  complex_structure_integrable : complexStructureIntegrable
  metric_hermitian_with_respect_to_complex_structure :
    metricHermitianWithRespectToComplexStructure
  gauge_bundle_holomorphic : gaugeBundleHolomorphic
  h_three_equals_i_partial_minus_bar_partial_omega :
    hThreeEqualsIPartialMinusBarPartialOmega
  h_hat_three_receives_alpha_prime_chern_simons_correction :
    hHatThreeReceivesAlphaPrimeChernSimonsCorrection
  hermitian_yang_mills_condition : hermitianYangMillsCondition
  second_chern_character_constraint_satisfied : secondChernCharacterConstraintSatisfied
  torsional_connection_has_su3_holonomy : torsionalConnectionHasSU3Holonomy
  exp_minus_two_phi_omega_closed_and_holomorphic :
    expMinusTwoPhiOmegaClosedAndHolomorphic

/-- 4D effective-theory/FI-potential data in quantum-corrected heterotic vacua. -/
structure HeteroticFourDEffectiveTheoryData where
  kappa4 : CouplingScale
  alphaPrime : StringSlope
  anomalyCoefficient : ℤ
  inverseDilatonRealPart : DimensionlessCoupling
  chargedScalarQuadraticContribution : MassSquaredScale
  uOneMomentMap : MassSquaredScale
  dTermPotentialContribution : PotentialScale
  axionShiftCancelsUOneAnomaly : SourceClaim
  dilatonInChiralMultiplet : SourceClaim
  kappa4_pos : kappa4 > 0
  alpha_prime_pos : alphaPrime > 0
  inverse_dilaton_real_part_pos : inverseDilatonRealPart > 0
  u_one_moment_map_eq :
    uOneMomentMap =
      chargedScalarQuadraticContribution +
        ((anomalyCoefficient : ℝ) /
          (Real.pi ^ (2 : ℕ) * alphaPrime) * inverseDilatonRealPart)
  d_term_potential_contribution_eq :
    dTermPotentialContribution =
      (kappa4 ^ (2 : ℕ) / (3 * alphaPrime)) * uOneMomentMap ^ (2 : ℕ)
  axion_shift_cancels_u_one_anomaly : axionShiftCancelsUOneAnomaly
  dilaton_in_chiral_multiplet : dilatonInChiralMultiplet

/-- One-loop Fayet-Iliopoulos mass-term data for charged heterotic scalars. -/
structure HeteroticOneLoopFiMassTermData where
  charge : ℤ
  kappa4 : CouplingScale
  alphaPrime : StringSlope
  h21 : ℕ
  h11 : ℕ
  deltaMassSq : MassSquaredScale
  offShellRegularization : SourceClaim
  oddSpinStructureContributionVanishes : SourceClaim
  ramondIndexTraceDeterminesIntegral : SourceClaim
  kappa4_pos : kappa4 > 0
  alpha_prime_pos : alphaPrime > 0
  delta_mass_sq_eq :
    deltaMassSq =
      ((charge : ℝ) * kappa4 ^ (2 : ℕ) /
        (3 * Real.pi ^ (2 : ℕ) * alphaPrime ^ (2 : ℕ)) *
        ((h21 : ℝ) - (h11 : ℝ)))
  off_shell_regularization : offShellRegularization
  odd_spin_structure_contribution_vanishes : oddSpinStructureContributionVanishes
  ramond_index_trace_determines_integral : ramondIndexTraceDeterminesIntegral

/-- Two-loop vacuum-energy data in the quantum-corrected heterotic vacuum analysis. -/
structure HeteroticTwoLoopVacuumEnergyData where
  anomalyCoefficient : ℤ
  twoLoopVacuumAmplitude : ComplexAmplitude
  boundaryOfGenusTwoModuliControlsAmplitude : SourceClaim
  spuriousSingularityResiduesRequired : SourceClaim
  factorizesIntoTorusCurrentIntegrals : SourceClaim
  boundary_of_genus_two_moduli_controls_amplitude :
    boundaryOfGenusTwoModuliControlsAmplitude
  spurious_singularity_residues_required : spuriousSingularityResiduesRequired
  factorizes_into_torus_current_integrals : factorizesIntoTorusCurrentIntegrals
  nonzero_anomaly_forces_nonzero_vacuum_amplitude :
    anomalyCoefficient ≠ 0 → twoLoopVacuumAmplitude ≠ 0

/-- Shifted-vacuum data for quantum restoration of supersymmetry. -/
structure HeteroticShiftedVacuumData where
  h11 : ℕ
  h21 : ℕ
  hasBothPositiveAndNegativeUOneCharges : SourceClaim
  nonzeroChargedScalarVevCancelsDTerm : SourceClaim
  supersymmetryRestoredInShiftedVacuum : SourceClaim
  h11_pos : h11 > 0
  h21_pos : h21 > 0
  has_both_positive_and_negative_u_one_charges : hasBothPositiveAndNegativeUOneCharges
  nonzero_charged_scalar_vev_cancels_d_term : nonzeroChargedScalarVevCancelsDTerm
  supersymmetry_restored_in_shifted_vacuum : supersymmetryRestoredInShiftedVacuum

end PhysicsLogic.StringTheory
