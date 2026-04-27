import PhysicsLogic.StringTheory.SourceClaims
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt

namespace PhysicsLogic.StringTheory

set_option autoImplicit false

/-- Positive real power represented via logarithm/exponential. -/
noncomputable def positiveRealRationalPower (x : ℝ) (num den : ℝ) : ℝ :=
  Real.exp ((num / den) * Real.log x)

/-- Bosonic-string normalization data used in Appendix-A convention tables. -/
structure BosonicNormalizationConventionData where
  genus : ℕ
  externalStates : ℕ
  stringCoupling : DimensionlessCoupling
  gravitationalCoupling : CouplingScale
  amplitudeNormalization : Dimless
  sphereCurvatureNormalization : Dimless

/-- Bosonic normalization package:
`N_{h,n} = g_s^(n+2h-2)` and `K_{S^2} = 8π/κ^2`. -/
def BosonicNormalizationConventionPackage
    (data : BosonicNormalizationConventionData) : Prop :=
  data.stringCoupling > 0 ∧
  data.gravitationalCoupling > 0 ∧
  data.amplitudeNormalization =
    positiveRealRationalPower data.stringCoupling
      ((data.externalStates : ℝ) + 2 * (data.genus : ℝ) - 2) 1 ∧
  data.sphereCurvatureNormalization =
    8 * Real.pi / data.gravitationalCoupling ^ (2 : ℕ)

/-- Source-claim discharge definition for bosonic normalization convention package. -/
def bosonic_normalization_convention_package_via_source_claim
    (data : BosonicNormalizationConventionData)
    (h_source : StringSourceClaim
      AssumptionId.stringConventionsBosonicNormalizationPackage
      (BosonicNormalizationConventionPackage data)) :
    BosonicNormalizationConventionPackage data :=
  h_source.discharge

/-- Cross-theory string/gravitational-coupling conversion data. -/
structure GravitationalCouplingConventionData where
  alphaPrime : StringSlope
  bosonicStringCoupling : DimensionlessCoupling
  bosonicGravitationalCoupling : CouplingScale
  typeIIStringCoupling : DimensionlessCoupling
  typeIIGravitationalCoupling : CouplingScale
  heteroticStringCoupling : DimensionlessCoupling
  heteroticGravitationalCoupling : CouplingScale
  heteroticYangMillsCoupling : CouplingScale

/-- Coupling-convention package:
bosonic `κ = 2π g_s`, type-II `κ = (π/2) g_s`, heterotic `κ = π g_s`,
and heterotic `g_YM = 2π g_s / sqrt(α') = 2κ / sqrt(α')`. -/
def GravitationalCouplingConventionPackage
    (data : GravitationalCouplingConventionData) : Prop :=
  data.alphaPrime > 0 ∧
  data.bosonicStringCoupling > 0 ∧
  data.typeIIStringCoupling > 0 ∧
  data.heteroticStringCoupling > 0 ∧
  data.bosonicGravitationalCoupling =
    2 * Real.pi * data.bosonicStringCoupling ∧
  data.typeIIGravitationalCoupling =
    (Real.pi / 2) * data.typeIIStringCoupling ∧
  data.heteroticGravitationalCoupling =
    Real.pi * data.heteroticStringCoupling ∧
  data.heteroticYangMillsCoupling =
    2 * Real.pi * data.heteroticStringCoupling / Real.sqrt data.alphaPrime ∧
  data.heteroticYangMillsCoupling =
    2 * data.heteroticGravitationalCoupling / Real.sqrt data.alphaPrime

/-- Source-claim discharge definition for cross-theory coupling convention package. -/
def gravitational_coupling_convention_package_via_source_claim
    (data : GravitationalCouplingConventionData)
    (h_source : StringSourceClaim
      AssumptionId.stringConventionsGravitationalCouplingRelations
      (GravitationalCouplingConventionPackage data)) :
    GravitationalCouplingConventionPackage data :=
  h_source.discharge

/-- Bosonic open/closed coupling and Dp-brane tension convention data. -/
structure BosonicDbraneTensionConventionData where
  braneDimension : ℕ
  alphaPrime : StringSlope
  openStringCoupling : DimensionlessCoupling
  closedStringCoupling : DimensionlessCoupling
  gravitationalCoupling : CouplingScale
  dbraneTension : TensionScale

/-- Bosonic Dp-brane convention package:
`g_s = g_o^2`,
`T_p = 1/(2π^2 α' g_o^2)`,
and `T_p = (sqrt(π)/(16κ))(4π^2 α')^((11-p)/2)`. -/
def BosonicDbraneTensionConventionPackage
    (data : BosonicDbraneTensionConventionData) : Prop :=
  data.alphaPrime > 0 ∧
  data.openStringCoupling > 0 ∧
  data.gravitationalCoupling > 0 ∧
  data.closedStringCoupling = data.openStringCoupling ^ (2 : ℕ) ∧
  data.dbraneTension =
    1 / (2 * Real.pi ^ (2 : ℕ) * data.alphaPrime * data.openStringCoupling ^ (2 : ℕ)) ∧
  data.dbraneTension =
    (Real.sqrt Real.pi / (16 * data.gravitationalCoupling)) *
      positiveRealRationalPower
        (4 * Real.pi ^ (2 : ℕ) * data.alphaPrime)
        (11 - (data.braneDimension : ℝ)) 2

/-- Source-claim discharge definition for bosonic open/closed and Dp-tension convention package. -/
def bosonic_dbrane_tension_convention_package_via_source_claim
    (data : BosonicDbraneTensionConventionData)
    (h_source : StringSourceClaim
      AssumptionId.stringConventionsBosonicDpTensionRelations
      (BosonicDbraneTensionConventionPackage data)) :
    BosonicDbraneTensionConventionPackage data :=
  h_source.discharge

/-- Type-II Dp-brane tension convention data. -/
structure TypeIIDbraneTensionConventionData where
  braneDimension : ℕ
  alphaPrime : StringSlope
  gravitationalCoupling : CouplingScale
  dbraneTension : TensionScale

/-- Type-II Dp-brane convention package:
`T_p = (sqrt(π)/κ)(4π^2 α')^((3-p)/2)`. -/
def TypeIIDbraneTensionConventionPackage
    (data : TypeIIDbraneTensionConventionData) : Prop :=
  data.alphaPrime > 0 ∧
  data.gravitationalCoupling > 0 ∧
  data.dbraneTension =
    (Real.sqrt Real.pi / data.gravitationalCoupling) *
      positiveRealRationalPower
        (4 * Real.pi ^ (2 : ℕ) * data.alphaPrime)
        (3 - (data.braneDimension : ℝ)) 2

/-- Source-claim discharge definition for type-II Dp-brane tension convention package. -/
def typeII_dbrane_tension_convention_package_via_source_claim
    (data : TypeIIDbraneTensionConventionData)
    (h_source : StringSourceClaim
      AssumptionId.stringConventionsTypeIIDpTensionRelation
      (TypeIIDbraneTensionConventionPackage data)) :
    TypeIIDbraneTensionConventionPackage data :=
  h_source.discharge

/-- Type-II dimensionless-coupling conversion data. -/
structure TypeIIDimensionlessCouplingConventionData where
  alphaPrime : StringSlope
  gravitationalCoupling : CouplingScale
  stringCoupling : DimensionlessCoupling
  d1Tension : TensionScale
  d0Tension : TensionScale
  typeIIBDimensionlessCoupling : Dimless
  typeIIADimensionlessCoupling : Dimless

/-- Type-II dimensionless-coupling package:
`g_B = 1/(2π α' T_1) = κ/(8π^(7/2) α'^2) = g_s/(16π^(5/2) α'^2)` and
`g_A = 1/(sqrt(α') T_0) = g_s/(16π^(5/2) α'^2)`. -/
def TypeIIDimensionlessCouplingConventionPackage
    (data : TypeIIDimensionlessCouplingConventionData) : Prop :=
  data.alphaPrime > 0 ∧
  data.gravitationalCoupling > 0 ∧
  data.stringCoupling > 0 ∧
  data.d1Tension > 0 ∧
  data.d0Tension > 0 ∧
  data.typeIIBDimensionlessCoupling =
    1 / (2 * Real.pi * data.alphaPrime * data.d1Tension) ∧
  data.typeIIBDimensionlessCoupling =
    data.gravitationalCoupling /
      (8 * positiveRealRationalPower Real.pi 7 2 * data.alphaPrime ^ (2 : ℕ)) ∧
  data.typeIIBDimensionlessCoupling =
    data.stringCoupling /
      (16 * positiveRealRationalPower Real.pi 5 2 * data.alphaPrime ^ (2 : ℕ)) ∧
  data.typeIIADimensionlessCoupling =
    1 / (Real.sqrt data.alphaPrime * data.d0Tension) ∧
  data.typeIIADimensionlessCoupling =
    data.stringCoupling /
      (16 * positiveRealRationalPower Real.pi 5 2 * data.alphaPrime ^ (2 : ℕ))

/-- Source-claim discharge definition for type-II dimensionless-coupling convention package. -/
def typeII_dimensionless_coupling_convention_package_via_source_claim
    (data : TypeIIDimensionlessCouplingConventionData)
    (h_source : StringSourceClaim
      AssumptionId.stringConventionsTypeIIDimensionlessCouplings
      (TypeIIDimensionlessCouplingConventionPackage data)) :
    TypeIIDimensionlessCouplingConventionPackage data :=
  h_source.discharge

/-- M-theory Planck-scale and brane-tension convention data. -/
structure MTheoryScaleTensionConventionData where
  alphaPrime : StringSlope
  stringCouplingIIA : DimensionlessCoupling
  gravitationalCoupling11Squared : CouplingScale
  planckMass11 : MassScale
  membraneTension : TensionScale
  fivebraneTension : TensionScale

/-- M-theory convention package:
`κ_11^2 = 2^7 π^8 α'^(9/2) g_A^3 = 2^7 π^8 M_11^(-9)`,
`T_M2 = M_11^3/(2π)^2`, and `T_M5 = M_11^6/(2π)^5`. -/
def MTheoryScaleTensionConventionPackage
    (data : MTheoryScaleTensionConventionData) : Prop :=
  data.alphaPrime > 0 ∧
  data.stringCouplingIIA > 0 ∧
  data.planckMass11 > 0 ∧
  data.gravitationalCoupling11Squared =
    (2 : ℝ) ^ (7 : ℕ) * Real.pi ^ (8 : ℕ) *
      positiveRealRationalPower data.alphaPrime 9 2 *
      data.stringCouplingIIA ^ (3 : ℕ) ∧
  data.gravitationalCoupling11Squared =
    (2 : ℝ) ^ (7 : ℕ) * Real.pi ^ (8 : ℕ) /
      data.planckMass11 ^ (9 : ℕ) ∧
  data.membraneTension =
    data.planckMass11 ^ (3 : ℕ) / (2 * Real.pi) ^ (2 : ℕ) ∧
  data.fivebraneTension =
    data.planckMass11 ^ (6 : ℕ) / (2 * Real.pi) ^ (5 : ℕ)

/-- Source-claim discharge definition for M-theory Planck/tension convention package. -/
def m_theory_scale_tension_convention_package_via_source_claim
    (data : MTheoryScaleTensionConventionData)
    (h_source : StringSourceClaim
      AssumptionId.stringConventionsMTheoryScaleTensionRelations
      (MTheoryScaleTensionConventionPackage data)) :
    MTheoryScaleTensionConventionPackage data :=
  h_source.discharge

end PhysicsLogic.StringTheory
