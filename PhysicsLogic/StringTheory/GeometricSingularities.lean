import PhysicsLogic.Assumptions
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
/-- Section 19.1 package:
NS5 transverse-circle background, Buscher duality to Taub-NUT, and orbifold limit. -/
def Ns5TaubNutDualityPackage (data : Ns5TaubNutDualityData) : Prop :=
  data.ns5Count > 0 /\
  data.transverseCircleRadius > 0 /\
  data.stringLengthSquared > 0 /\
  data.smearedHarmonicProfile /\
  data.buscherDualityAlongTransverseCircle /\
  data.taubNutMetricWithMonopoleConnection /\
  data.decompactificationLimitGivesC2Quotient /\
  data.normalizableMarginalDeformationsMatchBranePositions

/-- Assumption-discharge definition for Section 19.1 NS5/Taub-NUT duality package. -/
def ns5_taub_nut_duality_package_via_assumption
    (data : Ns5TaubNutDualityData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringSingularityNs5TaubNutTDuality
      (Ns5TaubNutDualityPackage data)) :
    Ns5TaubNutDualityPackage data :=
  h_phys.proof

/-- `C^2/Z_k` orbifold twisted-sector and exactly marginal deformation data. -/
structure OrbifoldTwistMarginalData where
  orbifoldOrder : Nat
  freeFieldOrbifoldConstruction : SourceClaim
  nFourSuperconformalCurrentsSurviveProjection : SourceClaim
  twistedSectorGroundWeightFormula : SourceClaim
  twistedChiralPrimariesConstructed : SourceClaim
  marginalDescendantsFromNFourSupercharges : SourceClaim
  exactMarginalityFromBpsSelectionRules : SourceClaim

/-- Section 19.2.1 package:
twisted-sector chiral primaries and exactly marginal `(4,4)` preserving deformations. -/
def OrbifoldTwistMarginalPackage (data : OrbifoldTwistMarginalData) : Prop :=
  data.orbifoldOrder > 1 /\
  data.freeFieldOrbifoldConstruction /\
  data.nFourSuperconformalCurrentsSurviveProjection /\
  data.twistedSectorGroundWeightFormula /\
  data.twistedChiralPrimariesConstructed /\
  data.marginalDescendantsFromNFourSupercharges /\
  data.exactMarginalityFromBpsSelectionRules

/-- Assumption-discharge definition for Section 19.2.1 orbifold twist/marginal package. -/
def orbifold_twist_marginal_package_via_assumption
    (data : OrbifoldTwistMarginalData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringSingularityOrbifoldNFourTwistMarginal
      (OrbifoldTwistMarginalPackage data)) :
    OrbifoldTwistMarginalPackage data :=
  h_phys.proof

/-- `C^2/Z_k` conformal-manifold geometry data. -/
structure OrbifoldConformalManifoldData where
  orbifoldOrder : Nat
  exactlyMarginalDimensionFormula : SourceClaim
  zamolodchikovMetricDefinition : SourceClaim
  kTwoAleMetricAndBFieldPeriodDictionary : SourceClaim
  singularAndRegularFixedPointsDistinguished : SourceClaim
  ns5RelativeModuliQuotientByPermutation : SourceClaim

/-- Section 19.2.2 package:
orbifold conformal manifold geometry and `k=2` ALE/B-field parameterization. -/
def OrbifoldConformalManifoldPackage
    (data : OrbifoldConformalManifoldData) : Prop :=
  data.orbifoldOrder > 1 /\
  data.exactlyMarginalDimensionFormula /\
  data.zamolodchikovMetricDefinition /\
  data.kTwoAleMetricAndBFieldPeriodDictionary /\
  data.singularAndRegularFixedPointsDistinguished /\
  data.ns5RelativeModuliQuotientByPermutation

/-- Assumption-discharge definition for Section 19.2.2 orbifold conformal-manifold package. -/
def orbifold_conformal_manifold_package_via_assumption
    (data : OrbifoldConformalManifoldData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringSingularityOrbifoldConformalManifoldSingularPoints
      (OrbifoldConformalManifoldPackage data)) :
    OrbifoldConformalManifoldPackage data :=
  h_phys.proof

/-- Massless wrapped-brane and gauge-enhancement data near orbifold singular points. -/
structure OrbifoldWrappedBraneGaugeEnhancementData where
  typeIIAStringCoupling : DimensionlessCoupling
  wrappedD2BpsMassFormula : SourceClaim
  wrappedD2MassVanishesAtSingularPoint : SourceClaim
  sixDimensionalAbelianToSUkEnhancement : SourceClaim
  wrappedD2IdentifiedWithWBoson : SourceClaim
/-- Section 19.2.3 package:
wrapped D2 BPS states and non-abelian gauge enhancement at singular CFT points. -/
def OrbifoldWrappedBraneGaugeEnhancementPackage
    (data : OrbifoldWrappedBraneGaugeEnhancementData) : Prop :=
  data.typeIIAStringCoupling > 0 /\
  data.wrappedD2BpsMassFormula /\
  data.wrappedD2MassVanishesAtSingularPoint /\
  data.sixDimensionalAbelianToSUkEnhancement /\
  data.wrappedD2IdentifiedWithWBoson

/-- Assumption-discharge definition for Section 19.2.3 singular-orbifold wrapped-brane package. -/
def orbifold_wrapped_brane_gauge_enhancement_package_via_assumption
    (data : OrbifoldWrappedBraneGaugeEnhancementData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringSingularityOrbifoldWrappedDbraneGaugeEnhancement
      (OrbifoldWrappedBraneGaugeEnhancementPackage data)) :
    OrbifoldWrappedBraneGaugeEnhancementPackage data :=
  h_phys.proof

/-- D-branes in orbifold boundary-state/fractional-brane data. -/
structure OrbifoldFractionalBraneData where
  orbifoldOrder : Nat
  defectLineEndpointConstruction : SourceClaim
  orbifoldBoundaryStatePhaseSumConstruction : SourceClaim
  openSpectrumFromOrbifoldEigenvalueSectors : SourceClaim
  fractionalDzeroBranesLocalizedAtFixedPoint : SourceClaim
  fractionalMassOneOverKOfBulkDzero : SourceClaim
  aleDeformationMapsFractionalDzeroToWrappedDtwo : SourceClaim
/-- Section 19.3 package:
orbifold boundary-state construction and fractional-brane interpretation. -/
def OrbifoldFractionalBranePackage (data : OrbifoldFractionalBraneData) : Prop :=
  data.orbifoldOrder > 1 /\
  data.defectLineEndpointConstruction /\
  data.orbifoldBoundaryStatePhaseSumConstruction /\
  data.openSpectrumFromOrbifoldEigenvalueSectors /\
  data.fractionalDzeroBranesLocalizedAtFixedPoint /\
  data.fractionalMassOneOverKOfBulkDzero /\
  data.aleDeformationMapsFractionalDzeroToWrappedDtwo

/-- Assumption-discharge definition for Section 19.3 orbifold D-brane package. -/
def orbifold_fractional_brane_package_via_assumption
    (data : OrbifoldFractionalBraneData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringSingularityOrbifoldFractionalBraneBoundaryState
      (OrbifoldFractionalBranePackage data)) :
    OrbifoldFractionalBranePackage data :=
  h_phys.proof

/-- DSLST double-scaling background and exact coset realization data. -/
structure DslstDoubleScalingData where
  ns5Count : Nat
  asymptoticStringCoupling : DimensionlessCoupling
  ringRadiusScale : LengthScale
  doubleScalingLimitRhoZeroWithFixedRescaledCoupling : SourceClaim
  tDualCigarTimesBellWithZkQuotient : SourceClaim
  exactSl2TimesSu2CosetQuotientDescription : SourceClaim

/-- Section 19.4 package:
double-scaling NS5 limit and exact `((SL(2,R)/U(1)) x (SU(2)/U(1)))/Z_k` background. -/
def DslstDoubleScalingPackage (data : DslstDoubleScalingData) : Prop :=
  data.ns5Count > 0 /\
  data.asymptoticStringCoupling > 0 /\
  data.ringRadiusScale > 0 /\
  data.doubleScalingLimitRhoZeroWithFixedRescaledCoupling /\
  data.tDualCigarTimesBellWithZkQuotient /\
  data.exactSl2TimesSu2CosetQuotientDescription

/-- Assumption-discharge definition for Section 19.4 DSLST double-scaling/coset package. -/
def dslst_double_scaling_package_via_assumption
    (data : DslstDoubleScalingData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringDslstDoubleScalingCosetBackground
      (DslstDoubleScalingPackage data)) :
    DslstDoubleScalingPackage data :=
  h_phys.proof

/-- `N=2` supersymmetric `SU(2)_k/U(1)` coset data in DSLST. -/
structure DslstSu2CosetData where
  levelK : Nat
  su2CosetCentralChargeFormula : SourceClaim
  nTwoSupercurrentAndRCurrentConstruction : SourceClaim
  bosonizedParafermionIdentification : SourceClaim
  spectralFlowAndFieldIdentificationRules : SourceClaim
  modularInvariantSelectionRules : SourceClaim
  emergentZkSymmetryFromStrongCoupling : SourceClaim

/-- Section 19.4.1 package:
`N=2` `SU(2)_k/U(1)` coset structure, spectrum constraints, and `Z_k` action. -/
def DslstSu2CosetPackage (data : DslstSu2CosetData) : Prop :=
  data.levelK > 1 /\
  data.su2CosetCentralChargeFormula /\
  data.nTwoSupercurrentAndRCurrentConstruction /\
  data.bosonizedParafermionIdentification /\
  data.spectralFlowAndFieldIdentificationRules /\
  data.modularInvariantSelectionRules /\
  data.emergentZkSymmetryFromStrongCoupling

/-- Assumption-discharge definition for Section 19.4.1 `SU(2)_k/U(1)` coset package. -/
def dslst_su2_coset_package_via_assumption
    (data : DslstSu2CosetData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringDslstSu2CosetNTwoStructure
      (DslstSu2CosetPackage data)) :
    DslstSu2CosetPackage data :=
  h_phys.proof

/-- `N=2` supersymmetric `SL(2,R)_k/U(1)` coset data in DSLST. -/
structure DslstSl2CosetData where
  levelK : Nat
  sl2CosetCentralChargeFormula : SourceClaim
  continuousAndDiscreteSeriesSpectrum : SourceClaim
  windingIntegralityConstraint : SourceClaim
  asymptoticCigarReflectionRelation : SourceClaim
  spectralFlowConstraintsForCigarSpectrum : SourceClaim
  exactCigarSigmaModelDictionary : SourceClaim

/-- Section 19.4.2 package:
`N=2` `SL(2,R)_k/U(1)` cigar spectrum and winding/spectral-flow constraints. -/
def DslstSl2CosetPackage (data : DslstSl2CosetData) : Prop :=
  data.levelK > 0 /\
  data.sl2CosetCentralChargeFormula /\
  data.continuousAndDiscreteSeriesSpectrum /\
  data.windingIntegralityConstraint /\
  data.asymptoticCigarReflectionRelation /\
  data.spectralFlowConstraintsForCigarSpectrum /\
  data.exactCigarSigmaModelDictionary

/-- Assumption-discharge definition for Section 19.4.2 `SL(2,R)_k/U(1)` coset package. -/
def dslst_sl2_coset_package_via_assumption
    (data : DslstSl2CosetData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringDslstSl2CosetCigarSpectrum
      (DslstSl2CosetPackage data)) :
    DslstSl2CosetPackage data :=
  h_phys.proof

/-- Mirror relation between cigar coset and `N=2` Liouville data. -/
structure DslstLiouvilleMirrorData where
  levelK : Nat
  asymptoticLinearDilatonPlusCircleSystem : SourceClaim
  nTwoScaWithBackgroundCharge : SourceClaim
  liouvilleInteractionFromChiralPrimaryDeformation : SourceClaim
  superspaceLiouvilleAction : SourceClaim
  cigarLiouvilleMirrorEquivalence : SourceClaim

/-- Section 19.4.3 package:
mirror relation between cigar coset and `N=2` Liouville theory. -/
def DslstLiouvilleMirrorPackage (data : DslstLiouvilleMirrorData) : Prop :=
  data.levelK > 0 /\
  data.asymptoticLinearDilatonPlusCircleSystem /\
  data.nTwoScaWithBackgroundCharge /\
  data.liouvilleInteractionFromChiralPrimaryDeformation /\
  data.superspaceLiouvilleAction /\
  data.cigarLiouvilleMirrorEquivalence

/-- Assumption-discharge definition for Section 19.4.3 cigar/Liouville mirror package. -/
def dslst_liouville_mirror_package_via_assumption
    (data : DslstLiouvilleMirrorData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringDslstCigarLiouvilleMirrorDuality
      (DslstLiouvilleMirrorPackage data)) :
    DslstLiouvilleMirrorPackage data :=
  h_phys.proof

/-- DSLST physical-state spectrum and six-dimensional interpretation data. -/
structure DslstMasslessSpectrumData where
  levelK : Nat
  zkOrbifoldProjectionConstraints : SourceClaim
  gsoConstraintsFromIntegralRCharges : SourceClaim
  masslessNsNsScalarQuantumNumbers : SourceClaim
  masslessRrQuantumNumbers : SourceClaim
  sixDimensionalRelativeNs5ModuliInterpretation : SourceClaim
  littleStringLimitAtVanishingSeparation : SourceClaim

/-- Section 19.4.4 package:
DSLST massless states and six-dimensional NS5-brane effective interpretation. -/
def DslstMasslessSpectrumPackage (data : DslstMasslessSpectrumData) : Prop :=
  data.levelK > 1 /\
  data.zkOrbifoldProjectionConstraints /\
  data.gsoConstraintsFromIntegralRCharges /\
  data.masslessNsNsScalarQuantumNumbers /\
  data.masslessRrQuantumNumbers /\
  data.sixDimensionalRelativeNs5ModuliInterpretation /\
  data.littleStringLimitAtVanishingSeparation

/-- Assumption-discharge definition for Section 19.4.4 DSLST massless-spectrum package. -/
def dslst_massless_spectrum_package_via_assumption
    (data : DslstMasslessSpectrumData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringDslstMasslessSpectrumSixDInterpretation
      (DslstMasslessSpectrumPackage data)) :
    DslstMasslessSpectrumPackage data :=
  h_phys.proof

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

/-- Section 19.5.1 package:
conifold geometry and its deformed/resolved Ricci-flat branches. -/
def ConifoldGeometryPackage (data : ConifoldGeometryData) : Prop :=
  data.deformationParameterAbs > 0 /\
  data.resolutionParameter > 0 /\
  data.conifoldEquationAndTOneOneMetric /\
  data.holomorphicDeterminantConstraintDescription /\
  data.deformedConifoldRicciFlatMetric /\
  data.minimalThreeSphereAtTip /\
  data.resolvedConifoldRicciFlatMetric /\
  data.flopTransitionExchangingTwoSpheres

/-- Assumption-discharge definition for Section 19.5.1 conifold geometry package. -/
def conifold_geometry_package_via_assumption
    (data : ConifoldGeometryData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringConifoldGeometryDeformedResolvedMetrics
      (ConifoldGeometryPackage data)) :
    ConifoldGeometryPackage data :=
  h_phys.proof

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
/-- Section 19.5.2 package:
type-IIB conifold EFT with vector/hypermultiplet transition description. -/
def ConifoldTypeIibTransitionPackage
    (data : ConifoldTypeIibTransitionData) : Prop :=
  data.wrappedD3Mass ≥ 0 /\
  data.holomorphicThreeFormPeriods /\
  data.specialKahlerMetricFromPeriods /\
  data.logarithmicMetricBehaviorNearConifoldPoint /\
  data.wrappedD3HypermultipletBecomesMasslessAtVanishingPeriod /\
  data.wilsonianVectorPlusChargedHyperDescription /\
  data.oneLoopHyperContributionReproducesLogPrepotentialTerm /\
  data.coulombAndHiggsBranchesMapToDeformedAndResolvedPhases

/-- Assumption-discharge definition for Section 19.5.2 type-IIB conifold transition package. -/
def conifold_type_iib_transition_package_via_assumption
    (data : ConifoldTypeIibTransitionData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringConifoldTypeIibTransitionWrappedD3Hypermultiplet
      (ConifoldTypeIibTransitionPackage data)) :
    ConifoldTypeIibTransitionPackage data :=
  h_phys.proof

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
/-- Section 19.5.3 package:
type-IIA conifold EFT and wrapped D2/D0 non-perturbative structure. -/
def ConifoldTypeIiaTransitionPackage
    (data : ConifoldTypeIiaTransitionData) : Prop :=
  data.wrappedD2Mass ≥ 0 /\
  data.harmonicOneOneModeForKahlerVariation /\
  data.complexifiedKahlerPeriodDefinition /\
  data.perturbativeCubicPrepotentialFromPecceiQuinnSymmetry /\
  data.worldsheetInstantonsBreakContinuousShiftToIntegerLattice /\
  data.wrappedD2D0TowerRealization /\
  data.oneLoopHypermultipletShiftMatchesLogSingularity

/-- Assumption-discharge definition for Section 19.5.3 type-IIA conifold transition package. -/
def conifold_type_iia_transition_package_via_assumption
    (data : ConifoldTypeIiaTransitionData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringConifoldTypeIiaTransitionWrappedD2Hypermultiplet
      (ConifoldTypeIiaTransitionPackage data)) :
    ConifoldTypeIiaTransitionPackage data :=
  h_phys.proof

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
/-- Section 19.5.4 package:
worldsheet-instanton expansion of conifold Yukawa coupling/prepotential. -/
def ConifoldWorldsheetInstantonPackage
    (data : ConifoldWorldsheetInstantonData) : Prop :=
  data.windingNumber > 0 /\
  data.windingNumberOf data.selectedConfiguration = data.windingNumber /\
  data.instantonActionFunctional.eval data.selectedConfiguration =
    -2 * Real.pi * Complex.I * (data.windingNumber : Complex) *
      data.complexifiedKahlerModulus /\
  data.holomorphicMapsToExceptionalSphere /\
  data.rationalMapModuliSpaceWithNonzeroResultant /\
  data.topologicalTwistLocalization /\
  data.fermionZeroModeCountingAndCurvatureInsertion /\
  data.degreeKContributionWeightExpTwoPiIKt /\
  data.instantonCoefficientAkEqualsInverseKCube

/-- Assumption-discharge definition for Section 19.5.4 conifold worldsheet-instanton package. -/
def conifold_worldsheet_instanton_package_via_assumption
    (data : ConifoldWorldsheetInstantonData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringConifoldWorldsheetInstantonExpansion
      (ConifoldWorldsheetInstantonPackage data)) :
    ConifoldWorldsheetInstantonPackage data :=
  h_phys.proof

/-- Singular-conifold CFT data from GLSM and effective Liouville limit. -/
structure ConifoldSingularCftData where
  fiParameter : Real
  glsmChargeAssignmentTwoPositiveTwoNegative : SourceClaim
  twoSmallResolutionsByFiSign : SourceClaim
  dualTwistedSuperpotentialDescription : SourceClaim
  conifoldPointRunawayDirectionAndExtraLightModes : SourceClaim
  nTwoLiouvilleInfraredDescriptionAtKOne : SourceClaim

/-- Section 19.5.5 package:
singular conifold CFT from GLSM and its Liouville effective limit. -/
def ConifoldSingularCftPackage (data : ConifoldSingularCftData) : Prop :=
  data.glsmChargeAssignmentTwoPositiveTwoNegative /\
  data.twoSmallResolutionsByFiSign /\
  data.dualTwistedSuperpotentialDescription /\
  data.conifoldPointRunawayDirectionAndExtraLightModes /\
  data.nTwoLiouvilleInfraredDescriptionAtKOne

/-- Assumption-discharge definition for Section 19.5.5 singular-conifold CFT package. -/
def conifold_singular_cft_package_via_assumption
    (data : ConifoldSingularCftData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringConifoldSingularCftGlsmLiouvilleLimit
      (ConifoldSingularCftPackage data)) :
    ConifoldSingularCftPackage data :=
  h_phys.proof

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

/-- Section 19.6.1 package:
M-theory `C^2/Z_k` singularity and localized 7D gauge-sector dictionary. -/
def MTheoryOrbifoldSingularityPackage
    (data : MTheoryOrbifoldSingularityData) : Prop :=
  data.orbifoldOrder > 1 /\
  data.elevenDimensionalPlanckMass > 0 /\
  data.sevenDimensionalGaugeCoupling > 0 /\
  data.mTheoryLimitOfCoincidentD6Branes /\
  data.localizedSevenDimensionalSUkGaugeSector /\
  data.gaugeCouplingIndependentOfMTheoryCircleRadius /\
  data.instantonStringToM2Identification /\
  data.m2TensionMatchesInstantonAction

/-- Assumption-discharge definition for Section 19.6.1 M-theory orbifold-singularity package. -/
def m_theory_orbifold_singularity_package_via_assumption
    (data : MTheoryOrbifoldSingularityData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringMTheoryOrbifoldSingularityGaugeSector
      (MTheoryOrbifoldSingularityPackage data)) :
    MTheoryOrbifoldSingularityPackage data :=
  h_phys.proof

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

/-- Section 19.6.2 package:
`G_2` cone geometry, triality-related smooth branches, and complex modulus data. -/
def MTheoryGTwoConePackage (data : MTheoryGTwoConeData) : Prop :=
  data.coneScale > 0 /\
  data.gTwoHolonomyFromCovariantlyConstantSpinor /\
  data.associativeAndCoassociativeClosedForms /\
  data.coneOverS3TimesS3QuotientGeometry /\
  data.trialityPermutationSymmetryOnThreeCycles /\
  data.threeSmoothBranchesByFillingDistinctCycles /\
  data.complexModulusCombinesVolumeAndCThreePeriod /\
  data.m2InstantonActionAsMinusTwoPiIT

/-- Assumption-discharge definition for Section 19.6.2 `G_2` cone/branch package. -/
def m_theory_g_two_cone_package_via_assumption
    (data : MTheoryGTwoConeData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringMTheoryGTwoConeBranchesAssociativeCycles
      (MTheoryGTwoConePackage data)) :
    MTheoryGTwoConePackage data :=
  h_phys.proof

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

/-- Section 19.6.3 package:
triality-compatible quantum moduli curve for asymptotically conical vacua. -/
def MTheoryQuantumModuliPackage (data : MTheoryQuantumModuliData) : Prop :=
  data.eta1 * data.eta2 * data.eta3 = (-1 : Complex) /\
  data.eta2 * (1 - data.eta3) = (1 : Complex) /\
  data.asymptoticMetricAndCThreePeriodsDefineEta /\
  data.anomalyShiftedPhaseConstraint /\
  data.trialityInvarianceConstraints /\
  data.quantumCurveEquation /\
  data.smoothConnectionOfThreeSemiclassicalBranches

/-- Assumption-discharge definition for Section 19.6.3 M-theory quantum-moduli-curve package. -/
def m_theory_quantum_moduli_package_via_assumption
    (data : MTheoryQuantumModuliData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringMTheoryQuantumModuliCurveTrialityInvariant
      (MTheoryQuantumModuliPackage data)) :
    MTheoryQuantumModuliPackage data :=
  h_phys.proof

end PhysicsLogic.StringTheory
