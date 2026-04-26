import PhysicsLogic.Assumptions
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
/-- Section 18.1 package:
heterotic `SO(32)` / type-I strong-weak dictionary. -/
def HeteroticTypeIDualityPackage
    (data : HeteroticTypeIDualityData) : Prop :=
  data.einsteinFrameActionsMatched /\
  data.dilatonIdentificationPhiHetEqualsMinusPhiI /\
  data.heteroticFundamentalStringMatchesTypeID1Tension /\
  data.heteroticNs5MapsToTypeID5 /\
  data.oneLoopHetAndTreeTypeIAnomalyCouplingsMatch /\
  data.nonBpsTypeID0MatchesHetSo32SpinorStates

/-- Assumption-discharge definition for Section 18.1 heterotic/type-I duality package. -/
def heterotic_type_i_duality_package_via_assumption
    (data : HeteroticTypeIDualityData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringDualityHeteroticTypeIStrongWeak
      (HeteroticTypeIDualityPackage data)) :
    HeteroticTypeIDualityPackage data :=
  h_phys.proof

/-- Type-II NS5-brane BPS supergravity-solution data. -/
structure TypeIINs5BpsData where
  ns5Charge : Nat
  hFluxDiracQuantization : SourceClaim
  bpsMetricDilatonAndHFluxAnsatz : SourceClaim
  killingSpinorProjectionHalfBps : SourceClaim
  ns5StringFrameSolutionWithHarmonicUofr : SourceClaim
  ns5TensionScalesAsInverseStringCouplingSquared : SourceClaim
/-- Section 18.2.1 package:
type-II NS5-brane BPS solution and charge/tension dictionary. -/
def TypeIINs5BpsPackage (data : TypeIINs5BpsData) : Prop :=
  data.ns5Charge > 0 /\
  data.hFluxDiracQuantization /\
  data.bpsMetricDilatonAndHFluxAnsatz /\
  data.killingSpinorProjectionHalfBps /\
  data.ns5StringFrameSolutionWithHarmonicUofr /\
  data.ns5TensionScalesAsInverseStringCouplingSquared

/-- Assumption-discharge definition for Section 18.2.1 type-II NS5 BPS package. -/
def type_ii_ns5_bps_package_via_assumption
    (data : TypeIINs5BpsData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringDualityTypeIINS5BpsSoliton
      (TypeIINs5BpsPackage data)) :
    TypeIINs5BpsPackage data :=
  h_phys.proof

/-- NS5 throat worldsheet SCFT data. -/
structure Ns5ThroatScftData where
  levelK : Nat
  nearThroatLinearDilatonAndS3Geometry : SourceClaim
  worldsheetFactorizationR15LinearDilatonSU2k : SourceClaim
  littleStringTheoryInterpretation : SourceClaim
  exactWzwDescriptionForLevelAtLeastTwo : SourceClaim
/-- Section 18.2.2 package:
NS5 throat SCFT and little-string-theory interpretation. -/
def Ns5ThroatScftPackage (data : Ns5ThroatScftData) : Prop :=
  data.levelK > 0 /\
  data.nearThroatLinearDilatonAndS3Geometry /\
  data.worldsheetFactorizationR15LinearDilatonSU2k /\
  data.littleStringTheoryInterpretation /\
  data.exactWzwDescriptionForLevelAtLeastTwo

/-- Assumption-discharge definition for Section 18.2.2 NS5-throat SCFT package. -/
def ns5_throat_scft_package_via_assumption
    (data : Ns5ThroatScftData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringDualityNS5ThroatLittleStringScft
      (Ns5ThroatScftPackage data)) :
    Ns5ThroatScftPackage data :=
  h_phys.proof

/-- Heterotic NS5/gauge-instanton correspondence data. -/
structure HeteroticNs5InstantonData where
  hhatFluxQuantizationAtInfinity : SourceClaim
  supersymmetryRequiresSelfDualGaugeInstanton : SourceClaim
  modifiedBianchiSourcesDilatonProfile : SourceClaim
  instantonNumberQuantization : SourceClaim
  smallInstantonLimitMatchesHeteroticNs5 : SourceClaim
  heteroticNs5ToTypeID5DualityConsistency : SourceClaim
/-- Section 18.2.3 package:
heterotic NS5-brane as small-instanton limit of gauge instantons. -/
def HeteroticNs5InstantonPackage
    (data : HeteroticNs5InstantonData) : Prop :=
  data.hhatFluxQuantizationAtInfinity /\
  data.supersymmetryRequiresSelfDualGaugeInstanton /\
  data.modifiedBianchiSourcesDilatonProfile /\
  data.instantonNumberQuantization /\
  data.smallInstantonLimitMatchesHeteroticNs5 /\
  data.heteroticNs5ToTypeID5DualityConsistency

/-- Assumption-discharge definition for Section 18.2.3 heterotic NS5/gauge-instanton package. -/
def heterotic_ns5_instanton_package_via_assumption
    (data : HeteroticNs5InstantonData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringDualityHeteroticNS5GaugeInstantonSmallInstanton
      (HeteroticNs5InstantonPackage data)) :
    HeteroticNs5InstantonPackage data :=
  h_phys.proof

/-- Type-IIB S-duality and modular-coupling data. -/
structure TypeIibSdualityData where
  lowEnergySl2RActsOnAxioDilatonAndTwoForms : SourceClaim
  exactStringDualityReducedToSl2Z : SourceClaim
  fourGravitonR4CouplingObeysModularLaplacianEquation : SourceClaim
  eisensteinEThreeHalfSolutionSelectedByDualityAndAsymptotics : SourceClaim
  oneLoopAndDInstantonChecksMatchModularPrediction : SourceClaim
/-- Section 18.3 package:
type-IIB S-duality and modularly completed `R^4` coupling. -/
def TypeIibSdualityPackage (data : TypeIibSdualityData) : Prop :=
  data.lowEnergySl2RActsOnAxioDilatonAndTwoForms /\
  data.exactStringDualityReducedToSl2Z /\
  data.fourGravitonR4CouplingObeysModularLaplacianEquation /\
  data.eisensteinEThreeHalfSolutionSelectedByDualityAndAsymptotics /\
  data.oneLoopAndDInstantonChecksMatchModularPrediction

/-- Assumption-discharge definition for Section 18.3 type-IIB S-duality package. -/
def type_iib_s_duality_package_via_assumption
    (data : TypeIibSdualityData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringDualityTypeIIBSdualityModularInvariantCouplings
      (TypeIibSdualityPackage data)) :
    TypeIibSdualityPackage data :=
  h_phys.proof

/-- `(p,q)` string and 5-brane bound-state data in type IIB. -/
structure PqStringsFiveBranesData where
  d1WorldvolumeElectricFluxQuantization : SourceClaim
  f1D1ExchangedBySGenerator : SourceClaim
  pOneBoundStateTensionFormula : SourceClaim
  generalPqStringTensionFormula : SourceClaim
  sl2zOrbitGeneratesPqFiveBraneFamily : SourceClaim
/-- Section 18.4 package:
`(p,q)` strings and 5-branes from SL(2,Z) duality orbits. -/
def PqStringsFiveBranesPackage (data : PqStringsFiveBranesData) : Prop :=
  data.d1WorldvolumeElectricFluxQuantization /\
  data.f1D1ExchangedBySGenerator /\
  data.pOneBoundStateTensionFormula /\
  data.generalPqStringTensionFormula /\
  data.sl2zOrbitGeneratesPqFiveBraneFamily

/-- Assumption-discharge definition for Section 18.4 `(p,q)` strings/5-branes package. -/
def pq_strings_five_branes_package_via_assumption
    (data : PqStringsFiveBranesData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringDualityPQStringsAndFiveBranes
      (PqStringsFiveBranesPackage data)) :
    PqStringsFiveBranesPackage data :=
  h_phys.proof

/-- Black p-brane supergravity dictionary data. -/
structure BlackPBraneData where
  braneDimension : Nat
  braneNumber : Nat
  rrFluxQuantizationCondition : SourceClaim
  bpsBlackBraneWarpedMetricAndFieldStrength : SourceClaim
  radiusAndChargeDictionaryWithBraneNumber : SourceClaim
  supergravityValidityConditionsLargeNAndLargeEffectiveCoupling : SourceClaim

/-- Section 18.5 package:
RR-charged black p-brane supergravity solutions and parameter dictionaries. -/
def BlackPBranePackage (data : BlackPBraneData) : Prop :=
  data.braneDimension ≤ 8 /\
  data.braneNumber > 0 /\
  data.rrFluxQuantizationCondition /\
  data.bpsBlackBraneWarpedMetricAndFieldStrength /\
  data.radiusAndChargeDictionaryWithBraneNumber /\
  data.supergravityValidityConditionsLargeNAndLargeEffectiveCoupling

/-- Assumption-discharge definition for Section 18.5 black p-brane package. -/
def black_p_brane_package_via_assumption
    (data : BlackPBraneData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringDualityBlackPBraneSupergravityDictionary
      (BlackPBranePackage data)) :
    BlackPBranePackage data :=
  h_phys.proof

/-- D7/F-theory monodromy-geometry dictionary data. -/
structure D7FTheoryData where
  axioDilatonHasSl2ZMonodromyProfile : SourceClaim
  jInvariantEllipticFibrationAnsatz : SourceClaim
  supersymmetryKillingSpinorConstraintApplied : SourceClaim
  fTheoryOnEllipticK3Interpretation : SourceClaim
  senLimitMatchedToTypeIIBOrientifold : SourceClaim
/-- Section 18.6 package:
D7-brane axio-dilaton monodromies and F-theory elliptic-fibration dictionary. -/
def D7FTheoryPackage (data : D7FTheoryData) : Prop :=
  data.axioDilatonHasSl2ZMonodromyProfile /\
  data.jInvariantEllipticFibrationAnsatz /\
  data.supersymmetryKillingSpinorConstraintApplied /\
  data.fTheoryOnEllipticK3Interpretation /\
  data.senLimitMatchedToTypeIIBOrientifold

/-- Assumption-discharge definition for Section 18.6 D7/F-theory package. -/
def d7_f_theory_package_via_assumption
    (data : D7FTheoryData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringDualityD7BraneFTheoryEllipticMonodromy
      (D7FTheoryPackage data)) :
    D7FTheoryPackage data :=
  h_phys.proof

/-- M-theory / type-IIA circle-reduction dictionary data. -/
structure MTheoryTypeIIACircleData where
  elevenDimensionalReductionReproducesTypeIIAFields : SourceClaim
  kkMomentumModesMapToD0BoundStates : SourceClaim
  mTheoryCircleRadiusMatchesTypeIIAStringCoupling : SourceClaim
  elevenDimensionalPlanckScaleDictionary : SourceClaim
  mTheoryAsStrongCouplingCompletionOfTypeIIA : SourceClaim
/-- Section 18.7 package:
M-theory circle compactification and type-IIA dual dictionary. -/
def MTheoryTypeIIACirclePackage
    (data : MTheoryTypeIIACircleData) : Prop :=
  data.elevenDimensionalReductionReproducesTypeIIAFields /\
  data.kkMomentumModesMapToD0BoundStates /\
  data.mTheoryCircleRadiusMatchesTypeIIAStringCoupling /\
  data.elevenDimensionalPlanckScaleDictionary /\
  data.mTheoryAsStrongCouplingCompletionOfTypeIIA

/-- Assumption-discharge definition for Section 18.7 M-theory/type-IIA circle package. -/
def m_theory_type_iia_circle_package_via_assumption
    (data : MTheoryTypeIIACircleData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringDualityMTheoryTypeIIACircleRelation
      (MTheoryTypeIIACirclePackage data)) :
    MTheoryTypeIIACirclePackage data :=
  h_phys.proof

/-- M2/M5 tension-and-wrapping dictionary data. -/
structure M2M5DictionaryData where
  m2ElectricChargeUnderC3 : SourceClaim
  m5MagneticChargeUnderC3 : SourceClaim
  m2AndM5TensionsScaleOnlyWithM11 : SourceClaim
  wrappedM2MatchesFundamentalStringTension : SourceClaim
  wrappedM5MatchesD4Tension : SourceClaim
/-- Section 18.7.1 package:
M2/M5 brane tension relations and type-IIA wrapping maps. -/
def M2M5DictionaryPackage (data : M2M5DictionaryData) : Prop :=
  data.m2ElectricChargeUnderC3 /\
  data.m5MagneticChargeUnderC3 /\
  data.m2AndM5TensionsScaleOnlyWithM11 /\
  data.wrappedM2MatchesFundamentalStringTension /\
  data.wrappedM5MatchesD4Tension

/-- Assumption-discharge definition for Section 18.7.1 M2/M5 dictionary package. -/
def m2_m5_dictionary_package_via_assumption
    (data : M2M5DictionaryData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringDualityM2M5BraneTensionDictionary
      (M2M5DictionaryPackage data)) :
    M2M5DictionaryPackage data :=
  h_phys.proof

/-- D6 / Kaluza-Klein monopole uplift data. -/
structure D6KkMonopoleData where
  taubNUTMetricUsedForMonopoleGeometry : SourceClaim
  d6BraneMappedToKkMonopoleChargeSector : SourceClaim
  smoothCoreUpToExpectedOrbifoldIdentification : SourceClaim
  halfBpsKillingSpinorsPreserved : SourceClaim
  upliftDictionaryMatchesTypeIIAParameterRelations : SourceClaim
/-- Section 18.7.2 package:
D6-brane interpretation as Kaluza-Klein monopole in M-theory. -/
def D6KkMonopolePackage (data : D6KkMonopoleData) : Prop :=
  data.taubNUTMetricUsedForMonopoleGeometry /\
  data.d6BraneMappedToKkMonopoleChargeSector /\
  data.smoothCoreUpToExpectedOrbifoldIdentification /\
  data.halfBpsKillingSpinorsPreserved /\
  data.upliftDictionaryMatchesTypeIIAParameterRelations

/-- Assumption-discharge definition for Section 18.7.2 D6/KK-monopole package. -/
def d6_kk_monopole_package_via_assumption
    (data : D6KkMonopoleData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringDualityD6KaluzaKleinMonopoleUplift
      (D6KkMonopolePackage data)) :
    D6KkMonopolePackage data :=
  h_phys.proof

/-- M-theory higher-derivative protected-coupling data. -/
structure MTheoryHigherDerivativeData where
  iiaToMTheoryDecompactificationLimit : SourceClaim
  rFourCouplingFromProtectedTypeIIAData : SourceClaim
  dFourRFourConstraintAndD6RFourInformation : SourceClaim
  protectedTermsSurviveStrongCouplingLimit : SourceClaim
  genericHigherDerivativeMTheoryCorrectionsUnknownBeyondProtectedSector : SourceClaim
/-- Section 18.7.4 package:
protected higher-derivative couplings in M-theory from type-IIA data. -/
def MTheoryHigherDerivativePackage
    (data : MTheoryHigherDerivativeData) : Prop :=
  data.iiaToMTheoryDecompactificationLimit /\
  data.rFourCouplingFromProtectedTypeIIAData /\
  data.dFourRFourConstraintAndD6RFourInformation /\
  data.protectedTermsSurviveStrongCouplingLimit /\
  data.genericHigherDerivativeMTheoryCorrectionsUnknownBeyondProtectedSector

/-- Assumption-discharge definition for Section 18.7.4 M-theory higher-derivative package. -/
def m_theory_higher_derivative_package_via_assumption
    (data : MTheoryHigherDerivativeData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringDualityMTheoryHigherDerivativeProtectedTerms
      (MTheoryHigherDerivativePackage data)) :
    MTheoryHigherDerivativePackage data :=
  h_phys.proof

/-- Circle-compactified hetE/hetO Narain-lattice T-duality data. -/
structure HeteroticCircleTdualityData where
  narainLatticeWilsonLineDeformation : SourceClaim
  specificHetEAndHetOWilsonLineBackgroundsChosen : SourceClaim
  latticeEmbeddingIsomorphismConstructedExplicitly : SourceClaim
  radiusInversionWithRightMoverSignFlipApplied : SourceClaim
  dualCompactificationBackgroundGaugeBreakingToSo16TimesSo16 : SourceClaim
/-- Section 18.8.1 package:
hetE/hetO circle T-duality via Narain-lattice identification with Wilson lines. -/
def HeteroticCircleTdualityPackage
    (data : HeteroticCircleTdualityData) : Prop :=
  data.narainLatticeWilsonLineDeformation /\
  data.specificHetEAndHetOWilsonLineBackgroundsChosen /\
  data.latticeEmbeddingIsomorphismConstructedExplicitly /\
  data.radiusInversionWithRightMoverSignFlipApplied /\
  data.dualCompactificationBackgroundGaugeBreakingToSo16TimesSo16

/-- Assumption-discharge definition for Section 18.8.1 heterotic-circle T-duality package. -/
def heterotic_circle_tduality_package_via_assumption
    (data : HeteroticCircleTdualityData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringDualityHeteroticE8SO32CircleTduality
      (HeteroticCircleTdualityPackage data)) :
    HeteroticCircleTdualityPackage data :=
  h_phys.proof

/-- Strong-coupling hetE to M-theory-on-interval dictionary data. -/
structure HeteroticStrongCouplingIntervalData where
  dualityChainHetEToMTheoryInterval : SourceClaim
  mTheoryIntervalLengthScalesWithHetECoupling : SourceClaim
  boundaryGaugeSymmetryEnhancedToE8TimesE8 : SourceClaim
  heteroticStringRealizedAsStretchedM2 : SourceClaim
  boundaryGaugeCouplingMatchesPlanckScaleDictionary : SourceClaim
/-- Sections 18.8.2 and 18.8.4 package:
strong-coupling hetE as M-theory on an interval with boundary gauge sectors. -/
def HeteroticStrongCouplingIntervalPackage
    (data : HeteroticStrongCouplingIntervalData) : Prop :=
  data.dualityChainHetEToMTheoryInterval /\
  data.mTheoryIntervalLengthScalesWithHetECoupling /\
  data.boundaryGaugeSymmetryEnhancedToE8TimesE8 /\
  data.heteroticStringRealizedAsStretchedM2 /\
  data.boundaryGaugeCouplingMatchesPlanckScaleDictionary

/-- Assumption-discharge definition for strong-coupling hetE/M-theory-interval package. -/
def heterotic_strong_coupling_interval_package_via_assumption
    (data : HeteroticStrongCouplingIntervalData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringDualityHeteroticStrongCouplingMTheoryInterval
      (HeteroticStrongCouplingIntervalPackage data)) :
    HeteroticStrongCouplingIntervalPackage data :=
  h_phys.proof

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
/-- Section 18.8.3 package:
Horava-Witten bulk-boundary action and anomaly-inflow consistency. -/
def HoravaWittenBoundaryPackage
    {BulkField BoundaryField : Type*}
    (data : HoravaWittenBoundaryData BulkField BoundaryField) : Prop :=
  data.boundaryConditionForG4IncludesGaugeAndCurvatureChernClasses /\
  data.c3GaugeShiftCompensatesBoundaryGaugeVariation /\
  data.bulkChernSimonsTermGeneratesBoundaryAnomalyInflow /\
  data.boundaryQuantumAnomalyPolynomialMatchedByInflow /\
  data.c3WedgeX8GreenSchwarzLikeBulkCountertermIncluded /\
  data.boundaryGaugeCouplingFixedByAnomalyCancellation /\
  data.actionTreatedAsFunctionalNotScalarObservable /\
  data.actionFunctionalAllowsComplexValues

/-- Assumption-discharge definition for Section 18.8.3 Horava-Witten boundary/anomaly package. -/
def horava_witten_boundary_package_via_assumption
    {BulkField BoundaryField : Type*}
    (data : HoravaWittenBoundaryData BulkField BoundaryField)
    (h_phys : PhysicsAssumption
      AssumptionId.stringDualityHoravaWittenBoundaryAnomalyInflow
      (HoravaWittenBoundaryPackage data)) :
    HoravaWittenBoundaryPackage data :=
  h_phys.proof

/-- Massive IIA / D8 / Romans-mass data. -/
structure MassiveIiaRomansD8Data where
  romansMassQuantizedInD8ChargeUnits : SourceClaim
  tDualAxionMonodromyDerivation : SourceClaim
  massiveIiaFieldStrengthDeformationsIncluded : SourceClaim
  dilatonPotentialFromRomansMassIncluded : SourceClaim
  isolatedD8GloballyInconsistentWithoutAdditionalSources : SourceClaim
  supersymmetricO8D8IntervalConfigurations : SourceClaim

/-- Section 18.9 package:
massive IIA with Romans mass and D8/O8 system consistency. -/
def MassiveIiaRomansD8Package (data : MassiveIiaRomansD8Data) : Prop :=
  data.romansMassQuantizedInD8ChargeUnits /\
  data.tDualAxionMonodromyDerivation /\
  data.massiveIiaFieldStrengthDeformationsIncluded /\
  data.dilatonPotentialFromRomansMassIncluded /\
  data.isolatedD8GloballyInconsistentWithoutAdditionalSources /\
  data.supersymmetricO8D8IntervalConfigurations

/-- Assumption-discharge definition for Section 18.9 massive-IIA Romans/D8 package. -/
def massive_iia_romans_d8_package_via_assumption
    (data : MassiveIiaRomansD8Data)
    (h_phys : PhysicsAssumption
      AssumptionId.stringDualityMassiveIIARomansD8System
      (MassiveIiaRomansD8Package data)) :
    MassiveIiaRomansD8Package data :=
  h_phys.proof

end PhysicsLogic.StringTheory
