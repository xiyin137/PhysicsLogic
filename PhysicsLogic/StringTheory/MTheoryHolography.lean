import PhysicsLogic.Units
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt

namespace PhysicsLogic.StringTheory

set_option autoImplicit false

/-- Named R-symmetry/global-symmetry labels used by the M-theory holography interfaces. -/
inductive MTheorySymmetryLabel where
  | so7
  | so8
  | topologicalU1T

/-- Superconformal-algebra labels appearing in the M2/ABJM/6D `(0,2)` dictionary. -/
inductive MTheorySuperconformalAlgebra where
  | osp84
  | osp64
  | osp264

/-- Moduli-space presentation labels used when the quotient map itself is outside this layer. -/
inductive MTheoryModuliSpacePresentation where
  | s1R7Z2Quotient
  | s1R7SymmetricQuotient
  | c4ZkSymmetricQuotient
  | centerOfMassTensorQuotient

/-- Near-horizon geometry labels for M-theory/ABJM holographic maps. -/
inductive MTheoryHolographicGeometry where
  | ads4S7
  | ads7S4
  | ads4S7ZkOrbifold

/-- Multiplet-family labels in the 6D `(0,2)` superconformal representation package. -/
inductive SixDZeroTwoMultipletLabel where
  | stressTensorD02
  | kkD0k (k : ℕ)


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
  uvRSymmetry : MTheorySymmetryLabel
  irRSymmetry : MTheorySymmetryLabel
  superconformalAlgebra : MTheorySuperconformalAlgebra
  uvRSymmetry_eq_so7 : uvRSymmetry = MTheorySymmetryLabel.so7
  irRSymmetry_eq_so8 : irRSymmetry = MTheorySymmetryLabel.so8
  superconformalAlgebra_eq_osp84 :
    superconformalAlgebra = MTheorySuperconformalAlgebra.osp84

/-- Coulomb-branch quotient law data for the `SU(2)` N=8 SYM effective theory. -/
structure N8SymCoulombBranchSU2Data (VacuumPoint : Type*) where
  yangMillsCouplingSq : CouplingScale
  sigmaPeriod : CouplingScale
  z2Action : VacuumPoint → VacuumPoint
  moduliSpacePresentation : MTheoryModuliSpacePresentation
  yangMillsCouplingSq_pos : yangMillsCouplingSq > 0
  sigmaPeriod_eq_yangMillsCouplingSq : sigmaPeriod = yangMillsCouplingSq
  z2Action_involutive : ∀ x : VacuumPoint, z2Action (z2Action x) = x
  moduliSpace_eq_s1R7Z2 :
    moduliSpacePresentation = MTheoryModuliSpacePresentation.s1R7Z2Quotient

/-- Coulomb-branch law data for `U(N)` 3D N=8 SYM. -/
structure N8SymCoulombBranchUNData where
  rankN : ℕ
  moduliSpacePresentation : MTheoryModuliSpacePresentation
  rankN_pos : rankN > 0
  moduliSpace_eq_s1R7Symmetric :
    moduliSpacePresentation = MTheoryModuliSpacePresentation.s1R7SymmetricQuotient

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
  nearHorizonGeometry : MTheoryHolographicGeometry
  planckMass_pos : planckMass > 0
  levelK_pos : levelK > 0
  rankN_pos : rankN > 0
  curvatureRadius_pos : curvatureRadius > 0
  stringCoupling_pos : stringCoupling > 0
  stringLength_pos : stringLength > 0
  nearHorizonGeometry_eq_ads4S7Zk :
    nearHorizonGeometry = MTheoryHolographicGeometry.ads4S7ZkOrbifold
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
  moduliSpacePresentation : MTheoryModuliSpacePresentation
  rankN_pos : rankN > 0
  levelK_pos : levelK > 0
  moduliSpace_eq_c4ZkSymmetric :
    moduliSpacePresentation =
      MTheoryModuliSpacePresentation.c4ZkSymmetricQuotient

/-- ABJM supersymmetry-enhancement data for low levels `k=1,2`. -/
structure ABJMKOneTwoEnhancementData where
  levelK : ℕ
  genericSuperconformalAlgebra : MTheorySuperconformalAlgebra
  lowLevelSuperconformalAlgebra : MTheorySuperconformalAlgebra
  topologicalSymmetry : MTheorySymmetryLabel
  levelK_pos : levelK > 0
  genericSuperconformalAlgebra_eq_osp64 :
    genericSuperconformalAlgebra = MTheorySuperconformalAlgebra.osp64
  topologicalSymmetry_eq_u1T : topologicalSymmetry = MTheorySymmetryLabel.topologicalU1T
  lowLevelEnhancedToOsp84_of_k_one_or_two :
    (levelK = 1 ∨ levelK = 2) →
      lowLevelSuperconformalAlgebra = MTheorySuperconformalAlgebra.osp84

/-- 6D `(0,2)` superconformal representation law data. -/
structure SixDZeroTwoSuperconformalData where
  superconformalAlgebra : MTheorySuperconformalAlgebra
  stressTensorMultiplet : SixDZeroTwoMultipletLabel
  kkMultipletFamily : (k : ℕ) → k ≥ 2 → SixDZeroTwoMultipletLabel
  primaryScalingDimension : ℕ → ScalingDimension
  superconformalAlgebra_eq_osp264 :
    superconformalAlgebra = MTheorySuperconformalAlgebra.osp264
  stressTensorMultiplet_eq_D02 :
    stressTensorMultiplet = SixDZeroTwoMultipletLabel.stressTensorD02
  kkMultipletFamily_eq_D0k :
    ∀ k : ℕ, ∀ hk : k ≥ 2, kkMultipletFamily k hk = SixDZeroTwoMultipletLabel.kkD0k k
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
  moduliSpacePresentation : MTheoryModuliSpacePresentation
  rankN_pos : rankN > 0
  effectiveTensorMultipletCount_eq : effectiveTensorMultipletCount = rankN - 1
  moduliSpace_eq_centerOfMassTensorQuotient :
    moduliSpacePresentation =
      MTheoryModuliSpacePresentation.centerOfMassTensorQuotient

end PhysicsLogic.StringTheory
