import PhysicsLogic.StringTheory.SourceClaims
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt

namespace PhysicsLogic.StringTheory

set_option autoImplicit false


/-- Near-horizon law data for coincident M2-branes. -/
structure M2NearHorizonData where
  planckMass : MassScale
  braneCount : ℕ
  curvatureRadius : LengthScale
  adsRadius : LengthScale
  planckMass_pos : planckMass > 0
  braneCount_pos : braneCount > 0
  curvatureRadius_pos : curvatureRadius > 0
  radiusFluxRelation :
    curvatureRadius ^ (6 : ℕ) * planckMass ^ (6 : ℕ) =
      32 * Real.pi ^ (2 : ℕ) * (braneCount : ℝ)
  adsRadius_eq_half_curvature : adsRadius = curvatureRadius / 2

/-- Near-horizon law data for coincident M5-branes. -/
structure M5NearHorizonData where
  planckMass : MassScale
  braneCount : ℕ
  curvatureRadius : LengthScale
  adsRadius : LengthScale
  planckMass_pos : planckMass > 0
  braneCount_pos : braneCount > 0
  curvatureRadius_pos : curvatureRadius > 0
  radiusFluxRelation :
    curvatureRadius ^ (3 : ℕ) * planckMass ^ (3 : ℕ) =
      Real.pi * (braneCount : ℝ)
  adsRadius_eq_two_mul_curvature : adsRadius = 2 * curvatureRadius

/-- D2/M-theory coupling-map data used in the 3D N=8 SYM decoupling argument. -/
structure D2GaugeCouplingData where
  typeIIAStringCoupling : DimensionlessCoupling
  stringLength : StringLength
  planckMass : MassScale
  mTheoryCircleRadius : LengthScale
  yangMillsCouplingSq : CouplingScale
  typeIIAStringCoupling_pos : typeIIAStringCoupling > 0
  stringLength_pos : stringLength > 0
  planckMass_pos : planckMass > 0
  mTheoryCircleRadius_pos : mTheoryCircleRadius > 0
  yangMillsCouplingSq_eq_iia_ratio :
    yangMillsCouplingSq = typeIIAStringCoupling / stringLength
  yangMillsCouplingSq_eq_mTheory_radius :
    yangMillsCouplingSq =
      (planckMass * Real.sqrt planckMass) * mTheoryCircleRadius

/-- Minimal infrared fixed-point law data for 3D N=8 SYM. -/
structure N8SymIrFixedPointData where
  /-- Scaling dimension `[gYM]` (equal to `1/2` in the 3D SYM package used here). -/
  gaugeCouplingScalingDimension : ScalingDimension
  gaugeCouplingScalingDimension_eq_half :
    gaugeCouplingScalingDimension = (1 : ScalingDimension) / 2
  uvRSymmetryIsSo7 : SourceClaim
  irRSymmetryEnhancedToSo8 : SourceClaim
  hasOsp84SuperconformalAlgebra : SourceClaim

/-- Coulomb-branch quotient law data for the `SU(2)` N=8 SYM effective theory. -/
structure N8SymCoulombBranchSU2Data (VacuumPoint : Type*) where
  yangMillsCouplingSq : CouplingScale
  sigmaPeriod : CouplingScale
  z2Action : VacuumPoint → VacuumPoint
  moduliSpaceMatchesS1R7Quotient : SourceClaim
  yangMillsCouplingSq_pos : yangMillsCouplingSq > 0
  sigmaPeriod_eq_yangMillsCouplingSq : sigmaPeriod = yangMillsCouplingSq
  z2Action_involutive : ∀ x : VacuumPoint, z2Action (z2Action x) = x

/-- Coulomb-branch law data for `U(N)` 3D N=8 SYM. -/
structure N8SymCoulombBranchUNData where
  rankN : ℕ
  moduliSpaceMatchesS1R7SymmetricQuotient : SourceClaim
  rankN_pos : rankN > 0

/-- ABJM Chern-Simons level-quantization data. -/
structure ABJMLevelQuantizationData where
  level : ℤ
  gaugeVariationShift : ℤ → ℝ
  gaugeVariationShift_eq_level :
    ∀ n : ℤ, gaugeVariationShift n = 2 * Real.pi * (level : ℝ) * (n : ℝ)

/-- ABJM/M-theory holographic-map law data. -/
structure ABJMHolographicMapData where
  planckMass : MassScale
  levelK : ℕ
  rankN : ℕ
  curvatureRadius : LengthScale
  tHooftCoupling : DimensionlessCoupling
  stringCoupling : DimensionlessCoupling
  stringLength : StringLength
  geometryIsAdS4TimesS7Orbifold : SourceClaim
  planckMass_pos : planckMass > 0
  levelK_pos : levelK > 0
  rankN_pos : rankN > 0
  curvatureRadius_pos : curvatureRadius > 0
  stringCoupling_pos : stringCoupling > 0
  stringLength_pos : stringLength > 0
  radiusFluxRelation :
    curvatureRadius ^ (6 : ℕ) * planckMass ^ (6 : ℕ) =
      32 * Real.pi ^ (2 : ℕ) * (levelK : ℝ) * (rankN : ℝ)
  tHooftCoupling_eq_rank_div_level :
    tHooftCoupling = (rankN : ℝ) / (levelK : ℝ)
  circleCouplingRelation :
    stringCoupling * stringLength = curvatureRadius / (levelK : ℝ)
  mTheoryIiaPlanckRelation :
    stringCoupling * stringLength ^ (3 : ℕ) * planckMass ^ (3 : ℕ) = 1

/-- ABJM moduli-space law data. -/
structure ABJMVacuumModuliData where
  rankN : ℕ
  levelK : ℕ
  moduliSpaceMatchesC4ZkSymmetricQuotient : SourceClaim
  rankN_pos : rankN > 0
  levelK_pos : levelK > 0

/-- ABJM supersymmetry-enhancement data for low levels `k=1,2`. -/
structure ABJMKOneTwoEnhancementData where
  levelK : ℕ
  genericHasOsp64SuperconformalAlgebra : SourceClaim
  lowLevelEnhancedToOsp84 : SourceClaim
  hasTopologicalU1T : SourceClaim
  levelK_pos : levelK > 0
  lowLevelEnhancedToOsp84_of_k_one_or_two :
    (levelK = 1 ∨ levelK = 2) → lowLevelEnhancedToOsp84

/-- 6D `(0,2)` superconformal representation law data. -/
structure SixDZeroTwoSuperconformalData where
  hasOsp264SuperconformalAlgebra : SourceClaim
  hasStressTensorMultipletD02 : SourceClaim
  hasKkMultipletFamilyD0kForKGeTwo : SourceClaim
  primaryScalingDimension : ℕ → ScalingDimension
  primaryScalingDimension_eq :
    ∀ k : ℕ, k ≥ 2 → primaryScalingDimension k = 2 * (k : ℝ)

/-- Scaling dimension of the stress-tensor-multiplet primary in a 6D `(0,2)` package.
By representation-theory input this is the `k=2` member of `D[0,k]`. -/
def sixDZeroTwoStressTensorPrimaryDimension
    (data : SixDZeroTwoSuperconformalData) : ScalingDimension :=
  data.primaryScalingDimension 2

/-- Circle-compactification law data from 6D `(0,2)` SCFT to 5D maximally supersymmetric YM. -/
structure SixDZeroTwoToFiveDData where
  compactificationRadius : LengthScale
  yangMillsCouplingSq : CouplingScale
  instantonMass : ℕ → MassScale
  compactificationRadius_pos : compactificationRadius > 0
  yangMillsCouplingSq_eq_radius :
    yangMillsCouplingSq = (2 * Real.pi) ^ (2 : ℕ) * compactificationRadius
  instantonMass_eq_gauge :
    ∀ n : ℕ,
      (instantonMass n).value =
        (4 * Real.pi ^ (2 : ℕ) * (n : ℝ)) / yangMillsCouplingSq
  instantonMass_eq_kk :
    ∀ n : ℕ, (instantonMass n).value = (n : ℝ) / compactificationRadius

/-- Moduli-space law data for the interacting `A_(N-1)` sector of the 6D `(0,2)` theory. -/
structure SixDZeroTwoVacuumModuliData where
  rankN : ℕ
  effectiveTensorMultipletCount : ℕ
  moduliSpaceMatchesCenterOfMassQuotient : SourceClaim
  rankN_pos : rankN > 0
  effectiveTensorMultipletCount_eq : effectiveTensorMultipletCount = rankN - 1

end PhysicsLogic.StringTheory
