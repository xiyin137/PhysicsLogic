import PhysicsLogic.StringTheory.SourceClaims
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt

namespace PhysicsLogic.StringTheory

set_option autoImplicit false


/-- Near-horizon package for coincident M2-branes. -/
structure M2NearHorizonData where
  planckMass : MassScale
  braneCount : ℕ
  curvatureRadius : LengthScale
  adsRadius : LengthScale

/-- M2 near-horizon relations:
`R^6 M11^6 = 32 pi^2 N2` and `R_AdS = R/2`. -/
def M2NearHorizonPackage (data : M2NearHorizonData) : Prop :=
  data.planckMass > 0 ∧
  data.braneCount > 0 ∧
  data.curvatureRadius > 0 ∧
  data.curvatureRadius ^ (6 : ℕ) * data.planckMass ^ (6 : ℕ) =
    32 * Real.pi ^ (2 : ℕ) * (data.braneCount : ℝ) ∧
  data.adsRadius = data.curvatureRadius / 2

/-- Source-claim discharge for M2 near-horizon/AdS4xS7 package. -/
def m2_near_horizon_package_via_source_claim
    (data : M2NearHorizonData)
    (h_source : StringSourceClaim
      AssumptionId.stringMTheoryM2NearHorizonPackage
      (M2NearHorizonPackage data)) :
    M2NearHorizonPackage data :=
  h_source.discharge

/-- Near-horizon package for coincident M5-branes. -/
structure M5NearHorizonData where
  planckMass : MassScale
  braneCount : ℕ
  curvatureRadius : LengthScale
  adsRadius : LengthScale

/-- M5 near-horizon relations:
`R^3 M11^3 = pi N5` and `R_AdS = 2R`. -/
def M5NearHorizonPackage (data : M5NearHorizonData) : Prop :=
  data.planckMass > 0 ∧
  data.braneCount > 0 ∧
  data.curvatureRadius > 0 ∧
  data.curvatureRadius ^ (3 : ℕ) * data.planckMass ^ (3 : ℕ) =
    Real.pi * (data.braneCount : ℝ) ∧
  data.adsRadius = 2 * data.curvatureRadius

/-- Source-claim discharge for M5 near-horizon/AdS7xS4 package. -/
def m5_near_horizon_package_via_source_claim
    (data : M5NearHorizonData)
    (h_source : StringSourceClaim
      AssumptionId.stringMTheoryM5NearHorizonPackage
      (M5NearHorizonPackage data)) :
    M5NearHorizonPackage data :=
  h_source.discharge

/-- D2/M-theory coupling-map data used in the 3D N=8 SYM decoupling argument. -/
structure D2GaugeCouplingData where
  typeIIAStringCoupling : DimensionlessCoupling
  stringLength : StringLength
  planckMass : MassScale
  mTheoryCircleRadius : LengthScale
  yangMillsCouplingSq : CouplingScale

/-- D2/M-theory coupling relations:
`gYM^2 = g_A/ell_A = M11^(3/2) R10`, with `M11^(3/2)` encoded as
`M11 * sqrt(M11)`. -/
def D2GaugeCouplingRelation (data : D2GaugeCouplingData) : Prop :=
  data.typeIIAStringCoupling > 0 ∧
  data.stringLength > 0 ∧
  data.planckMass > 0 ∧
  data.mTheoryCircleRadius > 0 ∧
  data.yangMillsCouplingSq = data.typeIIAStringCoupling / data.stringLength ∧
  data.yangMillsCouplingSq =
    (data.planckMass * Real.sqrt data.planckMass) * data.mTheoryCircleRadius

/-- Source-claim discharge for D2/M-theory relation for the 3D N=8 SYM coupling. -/
def d2_gauge_coupling_relation_via_source_claim
    (data : D2GaugeCouplingData)
    (h_source : StringSourceClaim
      AssumptionId.stringMTheoryD2GaugeCouplingRelation
      (D2GaugeCouplingRelation data)) :
    D2GaugeCouplingRelation data :=
  h_source.discharge

/-- Minimal infrared fixed-point package for 3D N=8 SYM. -/
structure N8SymIrFixedPointData where
  /-- Scaling dimension `[gYM]` (equal to `1/2` in the 3D SYM package used here). -/
  gaugeCouplingScalingDimension : ScalingDimension
  uvRSymmetryIsSo7 : SourceClaim
  irRSymmetryEnhancedToSo8 : SourceClaim
  hasOsp84SuperconformalAlgebra : SourceClaim
/-- IR fixed-point package:
3D coupling dimension `1/2`, `so(7)->so(8)` enhancement, and `osp(8|4)`. -/
def N8SymIrFixedPointPackage (data : N8SymIrFixedPointData) : Prop :=
  data.gaugeCouplingScalingDimension = (1 : ScalingDimension) / 2 ∧
  data.uvRSymmetryIsSo7 ∧
  data.irRSymmetryEnhancedToSo8 ∧
  data.hasOsp84SuperconformalAlgebra

/-- Source-claim discharge for 3D N=8 SYM infrared superconformal package. -/
def n8_sym_ir_fixed_point_package_via_source_claim
    (data : N8SymIrFixedPointData)
    (h_source : StringSourceClaim
      AssumptionId.stringMTheoryN8SymIrFixedPointPackage
      (N8SymIrFixedPointPackage data)) :
    N8SymIrFixedPointPackage data :=
  h_source.discharge

/-- Coulomb-branch quotient data for the `SU(2)` N=8 SYM effective theory. -/
structure N8SymCoulombBranchSU2Data (VacuumPoint : Type*) where
  yangMillsCouplingSq : CouplingScale
  sigmaPeriod : CouplingScale
  z2Action : VacuumPoint → VacuumPoint
  moduliSpaceMatchesS1R7Quotient : SourceClaim
/-- Coulomb-branch package for the `SU(2)` theory:
periodicity `sigma ~ sigma + gYM^2` and a `Z2` quotient involution. -/
def N8SymCoulombBranchSU2Package {VacuumPoint : Type*}
    (data : N8SymCoulombBranchSU2Data VacuumPoint) : Prop :=
  data.yangMillsCouplingSq > 0 ∧
  data.sigmaPeriod = data.yangMillsCouplingSq ∧
  data.moduliSpaceMatchesS1R7Quotient ∧
  ∀ x : VacuumPoint, data.z2Action (data.z2Action x) = x

/-- Source-claim discharge for Coulomb-branch package for 3D N=8 SYM at rank 2. -/
def n8_sym_coulomb_branch_su2_package_via_source_claim
    {VacuumPoint : Type*}
    (data : N8SymCoulombBranchSU2Data VacuumPoint)
    (h_source : StringSourceClaim
      AssumptionId.stringMTheoryN8SymCoulombBranchSU2
      (N8SymCoulombBranchSU2Package data)) :
    N8SymCoulombBranchSU2Package data :=
  h_source.discharge

/-- Coulomb-branch package for `U(N)` 3D N=8 SYM. -/
structure N8SymCoulombBranchUNData where
  rankN : ℕ
  moduliSpaceMatchesS1R7SymmetricQuotient : SourceClaim
/-- General-rank Coulomb-branch quotient relation. -/
def N8SymCoulombBranchUNPackage (data : N8SymCoulombBranchUNData) : Prop :=
  data.rankN > 0 ∧
  data.moduliSpaceMatchesS1R7SymmetricQuotient

/-- Source-claim discharge for general-rank Coulomb-branch package for 3D N=8 SYM. -/
def n8_sym_coulomb_branch_u_n_package_via_source_claim
    (data : N8SymCoulombBranchUNData)
    (h_source : StringSourceClaim
      AssumptionId.stringMTheoryN8SymCoulombBranchUN
      (N8SymCoulombBranchUNPackage data)) :
    N8SymCoulombBranchUNPackage data :=
  h_source.discharge

/-- ABJM Chern-Simons level-quantization data. -/
structure ABJMLevelQuantizationData where
  level : ℤ
  gaugeVariationShift : ℤ → ℝ

/-- Gauge-variation shift package for ABJM Chern-Simons terms:
`Delta S_CS = 2 pi k n`. Integer `k` is built into `level : Z`. -/
def ABJMLevelQuantizationPackage (data : ABJMLevelQuantizationData) : Prop :=
  ∀ n : ℤ, data.gaugeVariationShift n = 2 * Real.pi * (data.level : ℝ) * (n : ℝ)

/-- Source-claim discharge for ABJM Chern-Simons level quantization package. -/
def abjm_level_quantization_package_via_source_claim
    (data : ABJMLevelQuantizationData)
    (h_source : StringSourceClaim
      AssumptionId.stringMTheoryAbjmLevelQuantization
      (ABJMLevelQuantizationPackage data)) :
    ABJMLevelQuantizationPackage data :=
  h_source.discharge

/-- ABJM/M-theory holographic-map data. -/
structure ABJMHolographicMapData where
  planckMass : MassScale
  levelK : ℕ
  rankN : ℕ
  curvatureRadius : LengthScale
  tHooftCoupling : DimensionlessCoupling
  stringCoupling : DimensionlessCoupling
  stringLength : StringLength
  geometryIsAdS4TimesS7Orbifold : SourceClaim
/-- ABJM holographic-map package:
`AdS4 x S7/Z_k`, `R^6 M11^6 = 32 pi^2 kN`, `lambda = N/k`,
and M-theory/IIA circle-coupling relations. -/
def ABJMHolographicMapPackage (data : ABJMHolographicMapData) : Prop :=
  data.planckMass > 0 ∧
  data.levelK > 0 ∧
  data.rankN > 0 ∧
  data.curvatureRadius > 0 ∧
  data.stringCoupling > 0 ∧
  data.stringLength > 0 ∧
  data.geometryIsAdS4TimesS7Orbifold ∧
  data.curvatureRadius ^ (6 : ℕ) * data.planckMass ^ (6 : ℕ) =
    32 * Real.pi ^ (2 : ℕ) * (data.levelK : ℝ) * (data.rankN : ℝ) ∧
  data.tHooftCoupling = (data.rankN : ℝ) / (data.levelK : ℝ) ∧
  data.stringCoupling * data.stringLength = data.curvatureRadius / (data.levelK : ℝ) ∧
  data.stringCoupling * data.stringLength ^ (3 : ℕ) * data.planckMass ^ (3 : ℕ) = 1

/-- Source-claim discharge for ABJM/M-theory holographic-map package. -/
def abjm_holographic_map_package_via_source_claim
    (data : ABJMHolographicMapData)
    (h_source : StringSourceClaim
      AssumptionId.stringMTheoryAbjmAdS4OrbifoldDuality
      (ABJMHolographicMapPackage data)) :
    ABJMHolographicMapPackage data :=
  h_source.discharge

/-- ABJM moduli-space package data. -/
structure ABJMVacuumModuliData where
  rankN : ℕ
  levelK : ℕ
  moduliSpaceMatchesC4ZkSymmetricQuotient : SourceClaim
/-- ABJM vacuum moduli-space relation:
`M = (C^4/Z_k)^N / S_N`. -/
def ABJMVacuumModuliPackage (data : ABJMVacuumModuliData) : Prop :=
  data.rankN > 0 ∧
  data.levelK > 0 ∧
  data.moduliSpaceMatchesC4ZkSymmetricQuotient

/-- Source-claim discharge for ABJM vacuum moduli-space package. -/
def abjm_vacuum_moduli_package_via_source_claim
    (data : ABJMVacuumModuliData)
    (h_source : StringSourceClaim
      AssumptionId.stringMTheoryAbjmVacuumModuliSpace
      (ABJMVacuumModuliPackage data)) :
    ABJMVacuumModuliPackage data :=
  h_source.discharge

/-- ABJM supersymmetry-enhancement data for low levels `k=1,2`. -/
structure ABJMKOneTwoEnhancementData where
  levelK : ℕ
  genericHasOsp64SuperconformalAlgebra : SourceClaim
  lowLevelEnhancedToOsp84 : SourceClaim
  hasTopologicalU1T : SourceClaim
/-- ABJM enhancement package:
generic `osp(6|4)`, and for `k=1,2` enhancement to `osp(8|4)`. -/
def ABJMKOneTwoEnhancementPackage (data : ABJMKOneTwoEnhancementData) : Prop :=
  data.levelK > 0 ∧
  data.genericHasOsp64SuperconformalAlgebra ∧
  data.hasTopologicalU1T ∧
  ((data.levelK = 1 ∨ data.levelK = 2) →
    data.lowLevelEnhancedToOsp84)

/-- Source-claim discharge for ABJM `k=1,2` supersymmetry-enhancement package. -/
def abjm_k_one_two_enhancement_package_via_source_claim
    (data : ABJMKOneTwoEnhancementData)
    (h_source : StringSourceClaim
      AssumptionId.stringMTheoryAbjmKOneTwoEnhancement
      (ABJMKOneTwoEnhancementPackage data)) :
    ABJMKOneTwoEnhancementPackage data :=
  h_source.discharge

/-- 6D `(0,2)` superconformal representation data. -/
structure SixDZeroTwoSuperconformalData where
  hasOsp264SuperconformalAlgebra : SourceClaim
  hasStressTensorMultipletD02 : SourceClaim
  hasKkMultipletFamilyD0kForKGeTwo : SourceClaim
  primaryScalingDimension : ℕ → ScalingDimension

/-- Scaling dimension of the stress-tensor-multiplet primary in a 6D `(0,2)` package.
By representation-theory input this is the `k=2` member of `D[0,k]`. -/
def sixDZeroTwoStressTensorPrimaryDimension
    (data : SixDZeroTwoSuperconformalData) : ScalingDimension :=
  data.primaryScalingDimension 2

/-- 6D `(0,2)` multiplet package:
`osp(2,6|4)`, stress tensor multiplet `D[0,2]`, and `D[0,k]` with `Delta=2k`. -/
def SixDZeroTwoSuperconformalPackage (data : SixDZeroTwoSuperconformalData) : Prop :=
  data.hasOsp264SuperconformalAlgebra ∧
  data.hasStressTensorMultipletD02 ∧
  data.hasKkMultipletFamilyD0kForKGeTwo ∧
  ∀ k : ℕ, k ≥ 2 → data.primaryScalingDimension k = 2 * (k : ℝ)

/-- Source-claim discharge for 6D `(0,2)` superconformal/multiplet package. -/
def six_d_zero_two_superconformal_package_via_source_claim
    (data : SixDZeroTwoSuperconformalData)
    (h_source : StringSourceClaim
      AssumptionId.stringMTheorySixD02SuperconformalMultiplets
      (SixDZeroTwoSuperconformalPackage data)) :
    SixDZeroTwoSuperconformalPackage data :=
  h_source.discharge

/-- In the 6D `(0,2)` multiplet package, the stress-tensor primary has scaling
dimension `Delta=4`, derived from the `D[0,k]` law at `k=2`. -/
theorem six_d_zero_two_stress_tensor_primary_dimension_eq_four
    (data : SixDZeroTwoSuperconformalData)
    (h_pkg : SixDZeroTwoSuperconformalPackage data) :
    sixDZeroTwoStressTensorPrimaryDimension data = 4 := by
  unfold sixDZeroTwoStressTensorPrimaryDimension
  have h_dim := h_pkg.2.2.2 2 (by norm_num)
  norm_num at h_dim
  exact h_dim

/-- Circle-compactification data from 6D `(0,2)` SCFT to 5D maximally supersymmetric YM. -/
structure SixDZeroTwoToFiveDData where
  compactificationRadius : LengthScale
  yangMillsCouplingSq : CouplingScale
  instantonMass : ℕ → MassScale

/-- Compactification relation package:
`gYM^2 = (2pi)^2 R_M` and `M_n = 4pi^2 n / gYM^2 = n/R_M`. -/
def SixDZeroTwoToFiveDPackage (data : SixDZeroTwoToFiveDData) : Prop :=
  data.compactificationRadius > 0 ∧
  data.yangMillsCouplingSq = (2 * Real.pi) ^ (2 : ℕ) * data.compactificationRadius ∧
  ∀ n : ℕ,
    (data.instantonMass n).value =
      (4 * Real.pi ^ (2 : ℕ) * (n : ℝ)) / data.yangMillsCouplingSq ∧
    (data.instantonMass n).value = (n : ℝ) / data.compactificationRadius

/-- Source-claim discharge for 6D `(0,2)` circle-compactification package to 5D maximal SYM. -/
def six_d_zero_two_to_five_d_package_via_source_claim
    (data : SixDZeroTwoToFiveDData)
    (h_source : StringSourceClaim
      AssumptionId.stringMTheorySixD02ToFiveDCompactification
      (SixDZeroTwoToFiveDPackage data)) :
    SixDZeroTwoToFiveDPackage data :=
  h_source.discharge

/-- Moduli-space package for the interacting `A_(N-1)` sector of the 6D `(0,2)` theory. -/
structure SixDZeroTwoVacuumModuliData where
  rankN : ℕ
  effectiveTensorMultipletCount : ℕ
  moduliSpaceMatchesCenterOfMassQuotient : SourceClaim
/-- Vacuum-moduli package:
center-of-mass quotient and `N-1` interacting tensor multiplets at generic vacua. -/
def SixDZeroTwoVacuumModuliPackage (data : SixDZeroTwoVacuumModuliData) : Prop :=
  data.rankN > 0 ∧
  data.effectiveTensorMultipletCount = data.rankN - 1 ∧
  data.moduliSpaceMatchesCenterOfMassQuotient

/-- Source-claim discharge for 6D `(0,2)` vacuum-moduli package. -/
def six_d_zero_two_vacuum_moduli_package_via_source_claim
    (data : SixDZeroTwoVacuumModuliData)
    (h_source : StringSourceClaim
      AssumptionId.stringMTheorySixD02VacuumModuli
      (SixDZeroTwoVacuumModuliPackage data)) :
    SixDZeroTwoVacuumModuliPackage data :=
  h_source.discharge

end PhysicsLogic.StringTheory
