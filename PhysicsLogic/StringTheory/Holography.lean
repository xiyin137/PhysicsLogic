import PhysicsLogic.StringTheory.SourceClaims
import PhysicsLogic.QFT.PathIntegral.ActionAndMeasure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace PhysicsLogic.StringTheory

open scoped BigOperators
open PhysicsLogic.QFT.PathIntegral

set_option autoImplicit false

/-- Scalar boundary-condition data for EAdS/CFT:
`boundaryLimit x` models `lim_{z→0} z^(Δ-d) φ(x,z)`. -/
structure ScalarBoundaryConditionData (Boundary : Type*) where
  boundaryDimension : ℕ
  operatorDimension : ScalingDimension
  rescalingPower : ScalingDimension
  boundaryLimit : Boundary → ComplexAmplitude
  source : Boundary → ComplexAmplitude

/-- Standard scalar boundary condition `z^(Δ-d) φ -> φ₀` in interface form. -/
def ScalarStandardBoundaryCondition {Boundary : Type*}
    (data : ScalarBoundaryConditionData Boundary) : Prop :=
  data.rescalingPower = data.operatorDimension - (data.boundaryDimension : ℝ) ∧
  ∀ x : Boundary, data.boundaryLimit x = data.source x

/-- Source-claim discharge definition for standard scalar boundary condition for holographic source coupling. -/
def scalar_standard_boundary_condition_via_source_claim
    {Boundary : Type*}
    (data : ScalarBoundaryConditionData Boundary)
    (h_source : StringSourceClaim
      AssumptionId.stringHolographyScalarBoundaryCondition
      (ScalarStandardBoundaryCondition data)) :
    ScalarStandardBoundaryCondition data :=
  h_source.discharge

/-- Scalar two-point data in the holographic normalization convention. -/
structure ScalarTwoPointData (Boundary : Type*) where
  boundaryDimension : ℕ
  operatorDimension : ScalingDimension
  normalizationCDelta : ComplexAmplitude
  distanceWeight : Boundary → Boundary → ComplexAmplitude
  correlator : Boundary → Boundary → ComplexAmplitude

/-- Two-point relation:
`<O(x₁) O(x₂)> = ((2Δ-d) C_Δ) / |x₁₂|^(2Δ)` encoded by `distanceWeight`. -/
def ScalarTwoPointFunction {Boundary : Type*}
    (data : ScalarTwoPointData Boundary) : Prop :=
  ∀ x₁ x₂ : Boundary, x₁ ≠ x₂ →
    data.distanceWeight x₁ x₂ ≠ 0 ∧
    data.correlator x₁ x₂ =
      (((2 * data.operatorDimension - (data.boundaryDimension : ℝ)) : ℝ) : ℂ) *
        data.normalizationCDelta / data.distanceWeight x₁ x₂

/-- Source-claim discharge definition for scalar two-point coefficient relation from holographic renormalization. -/
def scalar_two_point_function_via_source_claim
    {Boundary : Type*}
    (data : ScalarTwoPointData Boundary)
    (h_source : StringSourceClaim
      AssumptionId.stringHolographyScalarTwoPointFunction
      (ScalarTwoPointFunction data)) :
    ScalarTwoPointFunction data :=
  h_source.discharge

/-- Dictionary data for a bulk `U(1)` gauge field and boundary conserved current. -/
structure GaugeCurrentDictionaryData (Boundary CurrentIndex : Type*) where
  boundaryDimension : ℕ
  source : CurrentIndex → Boundary → ComplexAmplitude
  current : CurrentIndex → Boundary → ComplexAmplitude
  currentDimension : ScalingDimension
  divergence : Boundary → ComplexAmplitude

/-- Gauge/current dictionary package:
current dimension `Δ_J = d-1` and current conservation. -/
def GaugeCurrentDictionary {Boundary CurrentIndex : Type*}
    (data : GaugeCurrentDictionaryData Boundary CurrentIndex) : Prop :=
  data.currentDimension = (data.boundaryDimension : ℝ) - 1 ∧
  ∀ x : Boundary, data.divergence x = 0

/-- Source-claim discharge definition for gauge/current holographic dictionary constraints. -/
def gauge_current_dictionary_via_source_claim
    {Boundary CurrentIndex : Type*}
    (data : GaugeCurrentDictionaryData Boundary CurrentIndex)
    (h_source : StringSourceClaim
      AssumptionId.stringHolographyGaugeCurrentDictionary
      (GaugeCurrentDictionary data)) :
    GaugeCurrentDictionary data :=
  h_source.discharge

/-- Dictionary data for bulk graviton source and boundary stress tensor. -/
structure GravityStressTensorDictionaryData (Boundary TensorIndex : Type*) where
  boundaryDimension : ℕ
  metricSource : TensorIndex → TensorIndex → Boundary → ComplexAmplitude
  stressTensor : TensorIndex → TensorIndex → Boundary → ComplexAmplitude
  stressTensorDimension : ScalingDimension
  divergence : TensorIndex → Boundary → ComplexAmplitude

/-- Gravity/stress-tensor dictionary package:
stress-tensor dimension `Δ_T = d` and conservation. -/
def GravityStressTensorDictionary {Boundary TensorIndex : Type*}
    (data : GravityStressTensorDictionaryData Boundary TensorIndex) : Prop :=
  data.stressTensorDimension = (data.boundaryDimension : ℝ) ∧
  ∀ i : TensorIndex, ∀ x : Boundary, data.divergence i x = 0

/-- Source-claim discharge definition for gravity/stress-tensor holographic dictionary constraints. -/
def gravity_stress_tensor_dictionary_via_source_claim
    {Boundary TensorIndex : Type*}
    (data : GravityStressTensorDictionaryData Boundary TensorIndex)
    (h_source : StringSourceClaim
      AssumptionId.stringHolographyGravityStressTensorDictionary
      (GravityStressTensorDictionary data)) :
    GravityStressTensorDictionary data :=
  h_source.discharge

/-- Regularized AdS gravity action data:
Einstein-Hilbert bulk term + Gibbons-Hawking term + local counterterm. -/
structure RegulatedAdSGravityActionData (BulkConfiguration : Type*) where
  bulkEinsteinHilbertFunctional : ComplexActionFunctional BulkConfiguration
  gibbonsHawkingFunctional : ComplexActionFunctional BulkConfiguration
  localCountertermFunctional : ComplexActionFunctional BulkConfiguration
  totalActionFunctional : ComplexActionFunctional BulkConfiguration

/-- Composition rule for the regularized gravitational action. -/
def RegulatedAdSGravityAction {BulkConfiguration : Type*}
    (data : RegulatedAdSGravityActionData BulkConfiguration) : Prop :=
  ∀ cfg : BulkConfiguration,
    data.totalActionFunctional.eval cfg =
      data.bulkEinsteinHilbertFunctional.eval cfg +
        data.gibbonsHawkingFunctional.eval cfg + data.localCountertermFunctional.eval cfg

/-- Source-claim discharge definition for regularized AdS gravity action package from holographic renormalization. -/
def regulated_ads_gravity_action_via_source_claim
    {BulkConfiguration : Type*}
    (data : RegulatedAdSGravityActionData BulkConfiguration)
    (h_source : StringSourceClaim
      AssumptionId.stringHolographyRegulatedGravityAction
      (RegulatedAdSGravityAction data)) :
    RegulatedAdSGravityAction data :=
  h_source.discharge

/-- Cubic scalar Witten-diagram data for the boundary three-point function. -/
structure ScalarCubicWittenData (Boundary : Type*) where
  cubicCoupling : ComplexCoupling
  conformalFactor : ComplexAmplitude
  distanceFactor : Boundary → Boundary → Boundary → ComplexAmplitude
  correlator : Boundary → Boundary → Boundary → ComplexAmplitude

/-- Cubic Witten-diagram relation:
`<OOO> = -g_3 a_Δ / (|x₁₂|^Δ |x₂₃|^Δ |x₁₃|^Δ)` encoded by `distanceFactor`. -/
def ScalarCubicWittenThreePoint {Boundary : Type*}
    (data : ScalarCubicWittenData Boundary) : Prop :=
  ∀ x₁ x₂ x₃ : Boundary,
    data.distanceFactor x₁ x₂ x₃ ≠ 0 ∧
    data.correlator x₁ x₂ x₃ =
      -(data.cubicCoupling * data.conformalFactor) / data.distanceFactor x₁ x₂ x₃

/-- Source-claim discharge definition for cubic scalar Witten-diagram three-point relation. -/
def scalar_cubic_witten_three_point_via_source_claim
    {Boundary : Type*}
    (data : ScalarCubicWittenData Boundary)
    (h_source : StringSourceClaim
      AssumptionId.stringHolographyWittenCubicThreePoint
      (ScalarCubicWittenThreePoint data)) :
    ScalarCubicWittenThreePoint data :=
  h_source.discharge

/-- Mellin-variable data for an `n`-point scalar correlator. -/
structure MellinVariableData (n : ℕ) where
  delta : Fin n → Fin n → ComplexDimensionless
  conformalWeight : Fin n → ComplexDimensionless

/-- Mellin constraints:
`δ_ij = δ_ji` and `Σ_{j ≠ i} δ_ij = Δ_i`. -/
def MellinConstraintSystem {n : ℕ}
    (data : MellinVariableData n) : Prop :=
  (∀ i j : Fin n, data.delta i j = data.delta j i) ∧
  (∀ i : Fin n, (∑ j : Fin n, if j = i then 0 else data.delta i j) = data.conformalWeight i)

/-- Source-claim discharge definition for Mellin-variable constraint system. -/
def mellin_constraint_system_via_source_claim
    {n : ℕ}
    (data : MellinVariableData n)
    (h_source : StringSourceClaim
      AssumptionId.stringHolographyMellinConstraints
      (MellinConstraintSystem data)) :
    MellinConstraintSystem data :=
  h_source.discharge

/-- Contact-diagram Mellin-amplitude data. -/
structure ContactMellinAmplitudeData (n : ℕ) where
  amplitude : (Fin n → Fin n → ComplexDimensionless) → ComplexAmplitude

/-- Contact Witten diagram relation: Mellin amplitude is constant `1`. -/
def ContactMellinAmplitudeIsUnity {n : ℕ}
    (data : ContactMellinAmplitudeData n) : Prop :=
  ∀ deltaVars : Fin n → Fin n → ComplexDimensionless, data.amplitude deltaVars = 1

/-- Source-claim discharge definition for contact-diagram Mellin amplitude normalization `M = 1`. -/
def contact_mellin_amplitude_is_unity_via_source_claim
    {n : ℕ}
    (data : ContactMellinAmplitudeData n)
    (h_source : StringSourceClaim
      AssumptionId.stringHolographyMellinContactAmplitudeUnity
      (ContactMellinAmplitudeIsUnity data)) :
    ContactMellinAmplitudeIsUnity data :=
  h_source.discharge

/-- Exchange-channel Mellin pole data. -/
structure MellinExchangePoleData where
  exchangedDimension : ScalingDimension
  channelInvariant : ℕ → ComplexDimensionless
  residue : ℕ → ComplexAmplitude

/-- Scalar-exchange pole package:
pole locations at `Δ + 2k` (nonzero residues included). -/
def MellinExchangePoleSeries (data : MellinExchangePoleData) : Prop :=
  ∀ k : ℕ,
    data.channelInvariant k = (data.exchangedDimension + 2 * (k : ℝ) : ℂ) ∧
    data.residue k ≠ 0

/-- Source-claim discharge definition for Mellin exchange-pole series structure from tree-level Witten diagrams. -/
def mellin_exchange_pole_series_via_source_claim
    (data : MellinExchangePoleData)
    (h_source : StringSourceClaim
      AssumptionId.stringHolographyMellinExchangePoleSeries
      (MellinExchangePoleSeries data)) :
    MellinExchangePoleSeries data :=
  h_source.discharge

/-- Mellin flat-space-limit data (Penedones transform interface). -/
structure MellinFlatSpaceLimitData where
  adsRadius : LengthScale
  mellinAmplitude : ComplexAmplitude
  transformedFlatAmplitude : ComplexAmplitude
  finiteRadiusCorrection : ComplexAmplitude

/-- Flat-space-limit relation:
the transformed flat amplitude equals the Mellin amplitude up to a correction
whose size is suppressed at large AdS radius. -/
def MellinFlatSpaceLimitRelation (data : MellinFlatSpaceLimitData) : Prop :=
  data.adsRadius > 0 ∧
  data.transformedFlatAmplitude = data.mellinAmplitude + data.finiteRadiusCorrection ∧
  Complex.normSq data.finiteRadiusCorrection ≤ (1 / data.adsRadius) ^ (2 : ℕ)

/-- Source-claim discharge definition for Mellin-to-flat-space transform relation in the large-radius limit. -/
def mellin_flat_space_limit_relation_via_source_claim
    (data : MellinFlatSpaceLimitData)
    (h_source : StringSourceClaim
      AssumptionId.stringHolographyMellinFlatSpaceLimit
      (MellinFlatSpaceLimitRelation data)) :
    MellinFlatSpaceLimitRelation data :=
  h_source.discharge

end PhysicsLogic.StringTheory
