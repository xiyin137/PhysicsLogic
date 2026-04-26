import PhysicsLogic.Assumptions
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
/-- Heterotic worldsheet package:
chiral local supersymmetry with explicit left/right central-charge cancellation
data for a critical `(0,1)` gauge-fixed SCFT. -/
def HeteroticWorldsheetPackage (data : HeteroticWorldsheetData) : Prop :=
  data.localChiralSupersymmetry ∧
  data.superconformalGaugeFixing01 ∧
  data.totalCentralChargeCancels ∧
  data.gravitationalAndWeylAnomalyCanceled

/-- Right-moving central-charge cancellation implies critical target dimension `D=10`. -/
theorem HeteroticWorldsheetData.spacetime_dimension_eq_ten
    (data : HeteroticWorldsheetData) : (data.spacetimeDimension : ℝ) = 10 := by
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
  nlinarith [h_right_cancel, h_right_count]

/-- Left-moving central-charge cancellation then fixes the gauge-fermion count to `32`. -/
theorem HeteroticWorldsheetData.left_moving_fermion_count_eq_thirty_two
    (data : HeteroticWorldsheetData) : (data.leftMovingFermionCount : ℝ) = 32 := by
  have h_left_cancel :
      (data.spacetimeDimension : ℝ) + (data.leftMovingFermionCount : ℝ) / 2 - 26 = 0 := by
    calc
      (data.spacetimeDimension : ℝ) + (data.leftMovingFermionCount : ℝ) / 2 - 26
          = data.leftMatterCentralCharge + data.leftGhostCentralCharge := by
            rw [data.left_matter_formula, data.left_ghost_formula]
            ring
      _ = 0 := data.left_central_charge_cancels
  have h_dim : (data.spacetimeDimension : ℝ) = 10 := data.spacetime_dimension_eq_ten
  nlinarith [h_left_cancel, h_dim]

/-- Nat-valued critical target-dimension consequence. -/
theorem HeteroticWorldsheetData.spacetime_dimension_nat_eq_ten
    (data : HeteroticWorldsheetData) : data.spacetimeDimension = 10 := by
  exact Nat.cast_injective (by simpa using data.spacetime_dimension_eq_ten)

/-- Nat-valued left-moving gauge-fermion count consequence. -/
theorem HeteroticWorldsheetData.left_moving_fermion_count_nat_eq_thirty_two
    (data : HeteroticWorldsheetData) : data.leftMovingFermionCount = 32 := by
  exact Nat.cast_injective (by simpa using data.left_moving_fermion_count_eq_thirty_two)

/-- Assumption-discharge definition for the heterotic worldsheet/chiral-supersymmetry
package from Section 11.1. -/
def heterotic_worldsheet_package_via_assumption
    (data : HeteroticWorldsheetData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringHeteroticWorldsheetChiralSupersymmetry
      (HeteroticWorldsheetPackage data)) :
    HeteroticWorldsheetPackage data :=
  h_phys.proof

/-- Worldsheet package consequences: the critical heterotic field-content counts
follow from left/right central-charge cancellation bookkeeping. -/
theorem heterotic_worldsheet_package_implies_critical_counts
    (data : HeteroticWorldsheetData)
    (_h_pkg : HeteroticWorldsheetPackage data) :
    data.spacetimeDimension = 10 ∧
      data.rightMovingTargetFermionCount = 10 ∧
      data.leftMovingFermionCount = 32 := by
  have h_dim : data.spacetimeDimension = 10 := data.spacetime_dimension_nat_eq_ten
  have h_right : data.rightMovingTargetFermionCount = 10 := by
    simpa [data.rightTargetFermionCount_matches_dimension] using h_dim
  have h_left : data.leftMovingFermionCount = 32 :=
    data.left_moving_fermion_count_nat_eq_thirty_two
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
/-- Heterotic `λ`-sector package:
chiral GSO projections produce either `Spin(32)/Z_2` or `E_8×E_8`
current algebra sectors with Narain-lattice realizations. -/
def HeteroticLambdaGsoPackage (data : HeteroticLambdaGsoData) : Prop :=
  data.rightMovingChiralGsoApplied ∧
  data.leftMovingChiralGsoApplied ∧
  data.so32CurrentAlgebraRealized ∧
  data.e8TimesE8CurrentAlgebraRealized ∧
  data.narainGamma16Realization ∧
  data.narainGamma8PlusGamma8Realization ∧
  data.modularInvariantProjection

/-- Assumption-discharge definition for the heterotic `λ`-sector
GSO/current-algebra package from Section 11.1. -/
def heterotic_lambda_gso_package_via_assumption
    (data : HeteroticLambdaGsoData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringHeteroticLambdaGsoCurrentAlgebras
      (HeteroticLambdaGsoPackage data)) :
    HeteroticLambdaGsoPackage data :=
  h_phys.proof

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
/-- Heterotic physical-spectrum package:
BRST/Siegel cohomology with level matching and right-moving GSO, yielding
tachyon-free spectrum with 10D `N=1` supergravity plus gauge multiplets. -/
def HeteroticSpectrumPackage (data : HeteroticSpectrumData) : Prop :=
  data.alphaPrime > 0 ∧
  ((-data.alphaPrime / 4) * data.momentumSq).value = (data.leftOscillatorLevel : ℝ) ∧
  ((-data.alphaPrime / 4) * data.momentumSq).value = (data.rightOscillatorLevel : ℝ) ∧
  data.leftOscillatorLevel ≥ -1 ∧
  data.rightOscillatorLevel ≥ 0 ∧
  data.brstCohomologyWithSiegelConstraint ∧
  data.rightChiralGsoProjection ∧
  data.tachyonFreeSpectrum ∧
  data.masslessNOneSupergravityMultipletPresent ∧
  data.masslessGaugeMultipletPresent

/-- Assumption-discharge definition for the heterotic physical-spectrum package
from Section 11.1. -/
def heterotic_spectrum_package_via_assumption
    (data : HeteroticSpectrumData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringHeteroticPhysicalSpectrumCohomology
      (HeteroticSpectrumPackage data)) :
    HeteroticSpectrumPackage data :=
  h_phys.proof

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
/-- Heterotic perturbative-amplitude package:
only anti-holomorphic supermoduli are integrated, with PCO-equivalent
prescription and controlled spurious singularities. -/
def HeteroticAmplitudePrescriptionPackage
    (data : HeteroticAmplitudePrescriptionData) : Prop :=
  data.oddSupermoduliComplexDimension =
    2 * (data.genus : ℤ) - 2 + (data.punctures : ℤ) ∧
  data.phasePower = 3 * (data.genus : ℤ) - 3 + (data.punctures : ℤ) ∧
  data.antiholomorphicSupermoduliOnly ∧
  data.pcoReplacementEquivalent ∧
  data.spuriousSingularitiesControlled ∧
  data.amplitude = data.normalizationPrefactor * data.contourIntegral

/-- Assumption-discharge definition for the perturbative heterotic amplitude
prescription from Section 11.2. -/
def heterotic_amplitude_prescription_package_via_assumption
    (data : HeteroticAmplitudePrescriptionData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringHeteroticPerturbativeAmplitudePrescription
      (HeteroticAmplitudePrescriptionPackage data)) :
    HeteroticAmplitudePrescriptionPackage data :=
  h_phys.proof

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
/-- Heterotic tree-level effective-coupling package:
`κ = π g_s`, `g_YM = 2π g_s / sqrt(α') = 2κ / sqrt(α')`,
with tree-level `R^2`-type correction but no independent `R^3` term. -/
def HeteroticTreeEffectiveCouplingPackage
    (data : HeteroticTreeEffectiveCouplingData) : Prop :=
  data.stringCoupling > 0 ∧
  data.alphaPrime > 0 ∧
  data.gravitationalCoupling = Real.pi * data.stringCoupling ∧
  data.yangMillsCoupling =
    2 * Real.pi * data.stringCoupling / Real.sqrt data.alphaPrime ∧
  data.yangMillsCoupling =
    2 * data.gravitationalCoupling / Real.sqrt data.alphaPrime ∧
  data.gravitonThreePointContainsRiemannSqCorrection ∧
  data.gravitonThreePointHasNoRiemannCubeCorrection ∧
  data.gaugeThreePointMatchesYangMillsWithoutFcube ∧
  data.lowEnergyCompletionIsTenDimensionalNOneSupergravity

/-- Assumption-discharge definition for the heterotic tree-level
effective-coupling package from Section 11.2. -/
def heterotic_tree_effective_coupling_package_via_assumption
    (data : HeteroticTreeEffectiveCouplingData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringHeteroticTreeLevelEffectiveCouplings
      (HeteroticTreeEffectiveCouplingPackage data)) :
    HeteroticTreeEffectiveCouplingPackage data :=
  h_phys.proof

/-- Green-Schwarz anomaly-cancellation data in heterotic perturbation theory. -/
structure HeteroticGreenSchwarzData where
  parityOddBTwoWedgeX8CouplingPresent : SourceClaim
  x8PolynomialMatchesGaugeGravitationalAnomaly : SourceClaim
  oddSpinStructureOneLoopFivePointContributionPresent : SourceClaim
  oneLoopBfFourExtractionConsistent : SourceClaim
  anomalyCancellationByBFieldVariation : SourceClaim
/-- Heterotic Green-Schwarz package:
`B_2 ∧ X_8` is generated with odd-spin-structure contribution and cancels
the 10D gauge/gravitational anomaly. -/
def HeteroticGreenSchwarzPackage (data : HeteroticGreenSchwarzData) : Prop :=
  data.parityOddBTwoWedgeX8CouplingPresent ∧
  data.x8PolynomialMatchesGaugeGravitationalAnomaly ∧
  data.oddSpinStructureOneLoopFivePointContributionPresent ∧
  data.oneLoopBfFourExtractionConsistent ∧
  data.anomalyCancellationByBFieldVariation

/-- Assumption-discharge definition for the heterotic Green-Schwarz
anomaly-coupling package from Section 11.2. -/
def heterotic_green_schwarz_package_via_assumption
    (data : HeteroticGreenSchwarzData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringHeteroticGreenSchwarzAnomalyCoupling
      (HeteroticGreenSchwarzPackage data)) :
    HeteroticGreenSchwarzPackage data :=
  h_phys.proof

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
/-- Non-BPS spinor mass-renormalization package:
classical `m^2 = 4/α'`, positive one-loop shift from the torus 2-point function,
and off-shell 1PI control of the physical pole. -/
def HeteroticNonBpsSpinorMassRenormalizationPackage
    (data : HeteroticNonBpsSpinorMassRenormalizationData) : Prop :=
  data.alphaPrime > 0 ∧
  data.stringCoupling > 0 ∧
  data.classicalMassSq = 4 / data.alphaPrime ∧
  data.correctedMassSq = data.classicalMassSq + data.oneLoopMassShiftSq ∧
  data.oneLoopMassShiftSq > 0 ∧
  data.has128BosonsAnd128Fermions ∧
  data.stableAgainstDecayToMasslessStates ∧
  data.offShellOnePiFrameworkRequired ∧
  data.torusTwoPointAmplitudeControlsShift

/-- Assumption-discharge definition for the heterotic non-BPS spinor
mass-renormalization package from Section 11.3. -/
def heterotic_non_bps_spinor_mass_renormalization_package_via_assumption
    (data : HeteroticNonBpsSpinorMassRenormalizationData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringHeteroticNonBpsSpinorMassRenormalization
      (HeteroticNonBpsSpinorMassRenormalizationPackage data)) :
    HeteroticNonBpsSpinorMassRenormalizationPackage data :=
  h_phys.proof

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
/-- Heterotic background sigma-model package:
`(0,1)` NLSM with gauge bundle, anomalous `B` transformation, gauge-invariant
`H-hat`, modified Bianchi identity, and beta-function/EOM matching. -/
def HeteroticBackgroundNlsmPackage (data : HeteroticBackgroundNlsmData) : Prop :=
  data.alphaPrime > 0 ∧
  data.hasMetricBackground ∧
  data.hasBFieldBackground ∧
  data.hasGaugeBundleBackground ∧
  data.worldsheet01Supersymmetry ∧
  data.gaugeTransformationActsOnLambdaFermions ∧
  data.bFieldTransformsUnderGaugeAndLorentzAnomalies ∧
  data.modifiedHThreeGaugeInvariant ∧
  data.modifiedBianchiIdentityIncludesF2AndR2 ∧
  data.oneLoopGaugeBetaIsCovariantDivergence ∧
  data.twoLoopMetricBetaIncludesRiemannSqAndFSq

/-- Assumption-discharge definition for the heterotic background `(0,1)`
sigma-model package from Section 11.4. -/
def heterotic_background_nlsm_package_via_assumption
    (data : HeteroticBackgroundNlsmData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringHeteroticBackgroundNlsmGaugeLorentzAnomaly
      (HeteroticBackgroundNlsmPackage data)) :
    HeteroticBackgroundNlsmPackage data :=
  h_phys.proof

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
/-- Heterotic Calabi-Yau/gauge-bundle package:
Hermitian gauge bundle and standard embedding reduce to `(2,2)` structure with
4D `N=1` vacua and expected unbroken gauge algebra. -/
def HeteroticCalabiYauGaugeBundlePackage
    (data : HeteroticCalabiYauGaugeBundleData) : Prop :=
  data.complexDimension > 0 ∧
  data.targetKahler ∧
  data.gaugeFieldStrengthHermitian ∧
  data.worldsheetU1RSymmetryEnhancedTo02 ∧
  data.standardEmbeddingApplied ∧
  data.hHatThreeVanishesForFlatBInStandardEmbedding ∧
  data.preservesFourDimensionalNOneSupersymmetry ∧
  data.unbrokenGaugeGroupSO26TimesU1OrE6TimesE8

/-- Assumption-discharge definition for the heterotic Calabi-Yau
standard-embedding package from Section 11.5. -/
def heterotic_calabi_yau_gauge_bundle_package_via_assumption
    (data : HeteroticCalabiYauGaugeBundleData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringHeteroticCalabiYauStandardEmbedding
      (HeteroticCalabiYauGaugeBundlePackage data)) :
    HeteroticCalabiYauGaugeBundlePackage data :=
  h_phys.proof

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
/-- Heterotic Strominger-system package:
integrable complex/Hermitian geometry with torsion, corrected `H-hat`
constraint, Hermitian Yang-Mills bundle, and supersymmetry conditions. -/
def HeteroticStromingerSystemPackage
    (data : HeteroticStromingerSystemData) : Prop :=
  data.complexStructureIntegrable ∧
  data.metricHermitianWithRespectToComplexStructure ∧
  data.gaugeBundleHolomorphic ∧
  data.hThreeEqualsIPartialMinusBarPartialOmega ∧
  data.hHatThreeReceivesAlphaPrimeChernSimonsCorrection ∧
  data.hermitianYangMillsCondition ∧
  data.secondChernCharacterConstraintSatisfied ∧
  data.torsionalConnectionHasSU3Holonomy ∧
  data.expMinusTwoPhiOmegaClosedAndHolomorphic

/-- Assumption-discharge definition for the heterotic Strominger-system package
from Section 11.5. -/
def heterotic_strominger_system_package_via_assumption
    (data : HeteroticStromingerSystemData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringHeteroticStromingerSystem
      (HeteroticStromingerSystemPackage data)) :
    HeteroticStromingerSystemPackage data :=
  h_phys.proof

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
/-- Heterotic 4D effective/FI package:
anomalous `U(1)` axion shift, moment-map FI piece from the dilaton multiplet,
and the induced `D`-term scalar-potential contribution. -/
def HeteroticFourDEffectiveTheoryPackage
    (data : HeteroticFourDEffectiveTheoryData) : Prop :=
  data.kappa4 > 0 ∧
  data.alphaPrime > 0 ∧
  data.inverseDilatonRealPart > 0 ∧
  data.uOneMomentMap =
    data.chargedScalarQuadraticContribution +
      ((data.anomalyCoefficient : ℝ) /
        (Real.pi ^ (2 : ℕ) * data.alphaPrime) * data.inverseDilatonRealPart) ∧
  data.dTermPotentialContribution =
    (data.kappa4 ^ (2 : ℕ) / (3 * data.alphaPrime)) * data.uOneMomentMap ^ (2 : ℕ) ∧
  data.axionShiftCancelsUOneAnomaly ∧
  data.dilatonInChiralMultiplet

/-- Assumption-discharge definition for the heterotic 4D effective/FI package
from Section 11.6.1. -/
def heterotic_four_d_effective_theory_package_via_assumption
    (data : HeteroticFourDEffectiveTheoryData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringHeteroticFourDEffectiveFiPotential
      (HeteroticFourDEffectiveTheoryPackage data)) :
    HeteroticFourDEffectiveTheoryPackage data :=
  h_phys.proof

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
/-- One-loop FI mass package:
`δm^2 = q κ^2 (h^{2,1}-h^{1,1}) /(3 π^2 α'^2)` from the regulated torus 2-point
analysis and Ramond-index reduction. -/
def HeteroticOneLoopFiMassTermPackage
    (data : HeteroticOneLoopFiMassTermData) : Prop :=
  data.kappa4 > 0 ∧
  data.alphaPrime > 0 ∧
  data.deltaMassSq =
    ((data.charge : ℝ) * data.kappa4 ^ (2 : ℕ) /
      (3 * Real.pi ^ (2 : ℕ) * data.alphaPrime ^ (2 : ℕ)) *
      ((data.h21 : ℝ) - (data.h11 : ℝ))) ∧
  data.offShellRegularization ∧
  data.oddSpinStructureContributionVanishes ∧
  data.ramondIndexTraceDeterminesIntegral

/-- Assumption-discharge definition for the heterotic one-loop FI mass package
from Section 11.6.2. -/
def heterotic_one_loop_fi_mass_term_package_via_assumption
    (data : HeteroticOneLoopFiMassTermData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringHeteroticOneLoopFiMassTerm
      (HeteroticOneLoopFiMassTermPackage data)) :
    HeteroticOneLoopFiMassTermPackage data :=
  h_phys.proof

/-- Two-loop vacuum-energy data in the quantum-corrected heterotic vacuum analysis. -/
structure HeteroticTwoLoopVacuumEnergyData where
  anomalyCoefficient : ℤ
  twoLoopVacuumAmplitude : ComplexAmplitude
  boundaryOfGenusTwoModuliControlsAmplitude : SourceClaim
  spuriousSingularityResiduesRequired : SourceClaim
  factorizesIntoTorusCurrentIntegrals : SourceClaim
/-- Heterotic two-loop vacuum package:
genus-two boundary/degeneration contributions with spurious-residue control
yield a nonzero vacuum amplitude when the anomaly coefficient is nonzero. -/
def HeteroticTwoLoopVacuumEnergyPackage
    (data : HeteroticTwoLoopVacuumEnergyData) : Prop :=
  data.boundaryOfGenusTwoModuliControlsAmplitude ∧
  data.spuriousSingularityResiduesRequired ∧
  data.factorizesIntoTorusCurrentIntegrals ∧
  (data.anomalyCoefficient ≠ 0 → data.twoLoopVacuumAmplitude ≠ 0)

/-- Assumption-discharge definition for the heterotic two-loop vacuum-energy
package from Section 11.6.3. -/
def heterotic_two_loop_vacuum_energy_package_via_assumption
    (data : HeteroticTwoLoopVacuumEnergyData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringHeteroticTwoLoopVacuumEnergyFromBoundary
      (HeteroticTwoLoopVacuumEnergyPackage data)) :
    HeteroticTwoLoopVacuumEnergyPackage data :=
  h_phys.proof

/-- Shifted-vacuum data for quantum restoration of supersymmetry. -/
structure HeteroticShiftedVacuumData where
  h11 : ℕ
  h21 : ℕ
  hasBothPositiveAndNegativeUOneCharges : SourceClaim
  nonzeroChargedScalarVevCancelsDTerm : SourceClaim
  supersymmetryRestoredInShiftedVacuum : SourceClaim
/-- Shifted heterotic vacuum package:
if both K\"ahler and complex-structure charged multiplets are present, a charged
VEV can cancel the FI `D`-term and restore spacetime supersymmetry. -/
def HeteroticShiftedVacuumPackage (data : HeteroticShiftedVacuumData) : Prop :=
  data.h11 > 0 ∧
  data.h21 > 0 ∧
  data.hasBothPositiveAndNegativeUOneCharges ∧
  data.nonzeroChargedScalarVevCancelsDTerm ∧
  data.supersymmetryRestoredInShiftedVacuum

/-- Assumption-discharge definition for the shifted-vacuum
supersymmetry-restoration package from Section 11.6.4. -/
def heterotic_shifted_vacuum_package_via_assumption
    (data : HeteroticShiftedVacuumData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringHeteroticShiftedVacuumSupersymmetryRestoration
      (HeteroticShiftedVacuumPackage data)) :
    HeteroticShiftedVacuumPackage data :=
  h_phys.proof

end PhysicsLogic.StringTheory
