import PhysicsLogic.Assumptions
import PhysicsLogic.StringTheory.GeometricSingularities
import PhysicsLogic.QFT.CFT.TwoDimensional.ConformalManifolds
import PhysicsLogic.QFT.CFT.TwoDimensional.DefectsOrbifolds
import PhysicsLogic.QFT.CFT.TwoDimensional.SigmaModels

namespace PhysicsLogic.StringTheory

set_option autoImplicit false


/-- Cross-lane interface data tying orbifold singularity structure to 2D CFT orbifold axioms. -/
structure OrbifoldSingularityCftBridgeData where
  orbifoldOrder : Nat
  stringData : OrbifoldTwistMarginalData
  OrbifoldGroup : Type
  qftGroupData :
    PhysicsLogic.QFT.CFT.TwoDimensional.OrbifoldGroupData OrbifoldGroup
  qftPartitionFunction : OrbifoldGroup → OrbifoldGroup → ℂ

/-- Orbifold bridge package:
Section-19 twisted-marginal orbifold input + 2D-CFT modular-orbifold input. -/
def OrbifoldSingularityCftBridgePackage
    (data : OrbifoldSingularityCftBridgeData) : Prop :=
  data.orbifoldOrder = data.stringData.orbifoldOrder /\
  OrbifoldTwistMarginalPackage data.stringData /\
  PhysicsLogic.QFT.CFT.TwoDimensional.OrbifoldConstructionModularInvariant
    data.qftGroupData data.qftPartitionFunction

/-- Assumption-discharge definition for orbifold bridge package combining StringTheory-Section19 and QFT-2D orbifold inputs. -/
theorem orbifold_singularity_cft_bridge_package
    (data : OrbifoldSingularityCftBridgeData)
    (h_order_sync : data.orbifoldOrder = data.stringData.orbifoldOrder)
    (h_string : PhysicsAssumption
      AssumptionId.stringSingularityOrbifoldNFourTwistMarginal
      (OrbifoldTwistMarginalPackage data.stringData))
    (h_qft : PhysicsAssumption
      AssumptionId.cft2dOrbifoldConstructionModularInvariant
      (PhysicsLogic.QFT.CFT.TwoDimensional.OrbifoldConstructionModularInvariant
        data.qftGroupData data.qftPartitionFunction)) :
    OrbifoldSingularityCftBridgePackage data := by
  exact ⟨h_order_sync, h_string.proof, h_qft.proof⟩

/-- Cross-lane data tying Section-19 orbifold conformal-manifold structure
to QFT 2D-CFT conformal-manifold packages. -/
structure OrbifoldConformalManifoldBridgeData where
  stringData : OrbifoldConformalManifoldData
  qftCountData : PhysicsLogic.QFT.CFT.TwoDimensional.OrbifoldConformalManifoldData
  qftKTwoData : PhysicsLogic.QFT.CFT.TwoDimensional.OrbifoldKTwoConformalManifoldData

/-- Bridge package for orbifold conformal manifolds:
Section-19 package + QFT counting package + `k=2` fixed-point distinction. -/
def OrbifoldConformalManifoldBridgePackage
    (data : OrbifoldConformalManifoldBridgeData) : Prop :=
  OrbifoldConformalManifoldPackage data.stringData /\
  data.stringData.orbifoldOrder = data.qftCountData.orbifoldOrder /\
  data.qftCountData.exactlyMarginalCount =
    4 * (data.stringData.orbifoldOrder - 1) /\
  (data.stringData.orbifoldOrder = 2 ->
    data.qftKTwoData.z2FixedPointCount = 2 /\
    data.qftKTwoData.regularFixedPointCount = 1 /\
    data.qftKTwoData.singularFixedPointCount = 1)

/-- Assumption-discharge definition for orbifold conformal-manifold bridge:
string-theory orbifold package matched to QFT conformal-manifold counting and `k=2` fixed points. -/
theorem orbifold_conformal_manifold_bridge_package
    (data : OrbifoldConformalManifoldBridgeData)
    (h_orbifold_order_sync :
      data.stringData.orbifoldOrder = data.qftCountData.orbifoldOrder)
    (h_string : PhysicsAssumption
      AssumptionId.stringSingularityOrbifoldConformalManifoldSingularPoints
      (OrbifoldConformalManifoldPackage data.stringData))
    (h_qft_count : PhysicsAssumption
      AssumptionId.cft2dOrbifoldConformalManifoldDimensionFormula
      (PhysicsLogic.QFT.CFT.TwoDimensional.OrbifoldConformalManifoldDimensionFormula
        data.qftCountData))
    (h_qft_k2 : PhysicsAssumption
      AssumptionId.cft2dOrbifoldKTwoModuliFixedPointDistinction
      (PhysicsLogic.QFT.CFT.TwoDimensional.OrbifoldKTwoModuliFixedPointDistinction
        data.qftKTwoData)) :
    OrbifoldConformalManifoldBridgePackage data := by
  have h_string_pkg : OrbifoldConformalManifoldPackage data.stringData :=
    orbifold_conformal_manifold_package_via_assumption data.stringData h_string
  have h_qft_count_pkg :
      PhysicsLogic.QFT.CFT.TwoDimensional.OrbifoldConformalManifoldDimensionFormula
        data.qftCountData :=
    PhysicsLogic.QFT.CFT.TwoDimensional.orbifold_conformal_manifold_dimension_formula_via_assumption
      data.qftCountData h_qft_count
  have h_qft_k2_pkg :
      PhysicsLogic.QFT.CFT.TwoDimensional.OrbifoldKTwoModuliFixedPointDistinction
        data.qftKTwoData :=
    PhysicsLogic.QFT.CFT.TwoDimensional.orbifold_k_two_moduli_fixed_point_distinction_via_assumption
      data.qftKTwoData h_qft_k2
  rcases h_qft_count_pkg with ⟨_, h_twisted, h_exact⟩
  rcases h_qft_k2_pkg with ⟨_, h_fixed, h_regular, h_singular, _, _⟩
  refine ⟨h_string_pkg, h_orbifold_order_sync, ?_, ?_⟩
  · have h_exact_from_order :
      data.qftCountData.exactlyMarginalCount =
        4 * (data.qftCountData.orbifoldOrder - 1) := by
      simpa [h_twisted] using h_exact
    simpa [h_orbifold_order_sync] using h_exact_from_order
  · intro _
    exact ⟨h_fixed, h_regular, h_singular⟩

/-- Cross-lane interface data for DSLST coset construction and gauged-WZW/coset flow. -/
structure DslstCosetCftBridgeData where
  cosetLevel : Nat
  stringData : DslstDoubleScalingData
  qftCosetData : PhysicsLogic.QFT.CFT.TwoDimensional.GaugedWzwCosetData

/-- DSLST coset bridge package:
exact DSLST coset background + QFT gauged-WZW/coset-flow assumption. -/
def DslstCosetCftBridgePackage (data : DslstCosetCftBridgeData) : Prop :=
  data.cosetLevel = data.stringData.ns5Count /\
  data.cosetLevel = data.qftCosetData.level /\
  DslstDoubleScalingPackage data.stringData /\
  PhysicsLogic.QFT.CFT.TwoDimensional.GaugedWzwCosetFlow data.qftCosetData

/-- Assumption-discharge definition for DSLST coset bridge package combining StringTheory and QFT coset inputs. -/
theorem dslst_coset_cft_bridge_package
    (data : DslstCosetCftBridgeData)
    (h_string_level : data.cosetLevel = data.stringData.ns5Count)
    (h_qft_level : data.cosetLevel = data.qftCosetData.level)
    (h_string : PhysicsAssumption
      AssumptionId.stringDslstDoubleScalingCosetBackground
      (DslstDoubleScalingPackage data.stringData))
    (h_qft : PhysicsAssumption
      AssumptionId.cft2dGaugedWzwCosetFlow
      (PhysicsLogic.QFT.CFT.TwoDimensional.GaugedWzwCosetFlow data.qftCosetData)) :
    DslstCosetCftBridgePackage data := by
  exact ⟨h_string_level, h_qft_level, h_string.proof, h_qft.proof⟩

/-- Cross-lane interface data for cigar/Liouville mirror structure. -/
structure CigarLiouvilleMirrorBridgeData where
  stringData : DslstLiouvilleMirrorData
  liouvilleB : ScalingDimension
  liouvilleQ : ScalingDimension
  liouvilleCentralCharge : CentralCharge

/-- Mirror bridge package:
string-theory cigar/Liouville mirror input + 2D-CFT mirror-duality input. -/
def CigarLiouvilleMirrorBridgePackage
    (data : CigarLiouvilleMirrorBridgeData) : Prop :=
  DslstLiouvilleMirrorPackage data.stringData /\
  PhysicsLogic.QFT.CFT.TwoDimensional.LiouvilleMarginalityData
    data.liouvilleB data.liouvilleQ data.liouvilleCentralCharge

/-- Assumption-discharge definition for cigar/Liouville mirror bridge package. -/
theorem cigar_liouville_mirror_bridge_package
    (data : CigarLiouvilleMirrorBridgeData)
    (h_string : PhysicsAssumption
      AssumptionId.stringDslstCigarLiouvilleMirrorDuality
      (DslstLiouvilleMirrorPackage data.stringData))
    (h_qft : PhysicsAssumption
      AssumptionId.cft2dLiouvilleMarginality
      (PhysicsLogic.QFT.CFT.TwoDimensional.LiouvilleMarginalityData
        data.liouvilleB data.liouvilleQ data.liouvilleCentralCharge)) :
    CigarLiouvilleMirrorBridgePackage data := by
  exact ⟨h_string.proof, h_qft.proof⟩

/-- Cross-lane interface data for conifold worldsheet instantons and 2D NLSM conformality assumptions. -/
structure ConifoldInstantonNlsmBridgeData where
  stringData : ConifoldWorldsheetInstantonData
  Target : Type
  qftWeylAnomaly : PhysicsLogic.QFT.CFT.TwoDimensional.HattedWeylAnomaly Target

/-- Conifold/NLSM bridge package:
worldsheet-instanton conifold input + 2D NLSM Weyl-anomaly-vanishing input. -/
def ConifoldInstantonNlsmBridgePackage
    (data : ConifoldInstantonNlsmBridgeData) : Prop :=
  ConifoldWorldsheetInstantonPackage data.stringData /\
  PhysicsLogic.QFT.CFT.TwoDimensional.NlsmWeylAnomalyVanishing data.qftWeylAnomaly

/-- Assumption-discharge definition for conifold/NLSM bridge package. -/
theorem conifold_instanton_nlsm_bridge_package
    (data : ConifoldInstantonNlsmBridgeData)
    (h_string : PhysicsAssumption
      AssumptionId.stringConifoldWorldsheetInstantonExpansion
      (ConifoldWorldsheetInstantonPackage data.stringData))
    (h_qft : PhysicsAssumption
      AssumptionId.cft2dNlsmWeylAnomalyVanishing
      (PhysicsLogic.QFT.CFT.TwoDimensional.NlsmWeylAnomalyVanishing
        data.qftWeylAnomaly)) :
    ConifoldInstantonNlsmBridgePackage data := by
  exact ⟨h_string.proof, h_qft.proof⟩

end PhysicsLogic.StringTheory
