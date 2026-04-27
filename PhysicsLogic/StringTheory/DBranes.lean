import PhysicsLogic.StringTheory.SourceClaims
import PhysicsLogic.StringTheory.EffectiveString
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace PhysicsLogic.StringTheory

set_option autoImplicit false


/-- Bosonic D-brane boundary-condition data. -/
structure BosonicDbraneBoundaryData where
  spacetimeDimension : Nat
  /-- Explicit anomaly-cancellation data for the ambient bosonic background. -/
  criticalityData : BosonicWeylCriticalityData spacetimeDimension
  braneSpatialDimension : Nat
  conformalStressTensorBoundaryCondition : SourceClaim
  ghostBoundaryConditionsPreserveBrst : SourceClaim
  neumannDirichletSplitImplemented : SourceClaim
  doublingTrickAnalyticContinuation : SourceClaim
  worldsheetDiffeomorphismInvariantBoundary : SourceClaim
/-- Bosonic D-brane boundary package:
conformal/BRST-preserving boundary conditions with ND split and doubling-trick
realization in a bosonic Weyl-anomaly-canceling background. -/
def BosonicDbraneBoundaryPackage (data : BosonicDbraneBoundaryData) : Prop :=
  BosonicWeylCriticalityPackage data.criticalityData /\
  data.braneSpatialDimension < data.spacetimeDimension /\
  data.conformalStressTensorBoundaryCondition /\
  data.ghostBoundaryConditionsPreserveBrst /\
  data.neumannDirichletSplitImplemented /\
  data.doublingTrickAnalyticContinuation /\
  data.worldsheetDiffeomorphismInvariantBoundary

/-- Any bosonic D-brane boundary package is automatically in the critical
bosonic dimension by Weyl-anomaly cancellation. -/
theorem BosonicDbraneBoundaryPackage.spacetime_dimension_eq_26
    (data : BosonicDbraneBoundaryData)
    (h : BosonicDbraneBoundaryPackage data) :
    data.spacetimeDimension = 26 :=
  Int.ofNat.inj (data.criticalityData.dimension_eq_26 h.1)

/-- Source-claim discharge for bosonic D-brane boundary-condition package from Section 12.1. -/
def bosonic_dbrane_boundary_package_via_source_claim
    (data : BosonicDbraneBoundaryData)
    (h_source : StringSourceClaim
      AssumptionId.stringDbraneBosonicBoundaryConditions
      (BosonicDbraneBoundaryPackage data)) :
    BosonicDbraneBoundaryPackage data :=
  h_source.discharge

/-- Bosonic D-brane boundary-state data. -/
structure BosonicDbraneBoundaryStateData where
  boundaryStateExists : SourceClaim
  oscillatorGluingConditionsSatisfied : SourceClaim
  ghostGluingConditionsSatisfied : SourceClaim
  cylinderOpenClosedDualityFixesNormalization : SourceClaim
  momentumZeroModeLocalizationOnTransversePosition : SourceClaim
/-- Bosonic D-brane boundary-state package:
boundary-state gluing conditions and normalization fixed by cylinder
open/closed channel duality. -/
def BosonicDbraneBoundaryStatePackage
    (data : BosonicDbraneBoundaryStateData) : Prop :=
  data.boundaryStateExists /\
  data.oscillatorGluingConditionsSatisfied /\
  data.ghostGluingConditionsSatisfied /\
  data.cylinderOpenClosedDualityFixesNormalization /\
  data.momentumZeroModeLocalizationOnTransversePosition

/-- Source-claim discharge for bosonic D-brane boundary-state package from Section 12.1. -/
def bosonic_dbrane_boundary_state_package_via_source_claim
    (data : BosonicDbraneBoundaryStateData)
    (h_source : StringSourceClaim
      AssumptionId.stringDbraneBosonicBoundaryStateNormalization
      (BosonicDbraneBoundaryStatePackage data)) :
    BosonicDbraneBoundaryStatePackage data :=
  h_source.discharge

/-- Open-bosonic-string spectrum data on a D-brane. -/
structure OpenBosonicDbraneSpectrumData where
  alphaPrime : StringSlope
  momentumParallelSq : MomentumSquaredScale
  oscillatorLevel : Nat
  massShellResidual : Dimless
  siegelConstraint : SourceClaim
  brstCohomology : SourceClaim
  levelZeroTachyonPresent : SourceClaim
  levelOneVectorAndScalarsPresent : SourceClaim
  levelOneGaugeRedundancyPresent : SourceClaim
/-- Open bosonic D-brane spectrum package:
mass-shell relation `alpha' k_parallel^2 + N - 1 = 0`, tachyon at level zero,
and massless vector/scalar multiplet data at level one. -/
def OpenBosonicDbraneSpectrumPackage
    (data : OpenBosonicDbraneSpectrumData) : Prop :=
  data.alphaPrime > 0 /\
  data.massShellResidual =
    data.alphaPrime * data.momentumParallelSq + (data.oscillatorLevel : ScalingDimension) - 1 /\
  data.massShellResidual = 0 /\
  data.siegelConstraint /\
  data.brstCohomology /\
  data.levelZeroTachyonPresent /\
  data.levelOneVectorAndScalarsPresent /\
  data.levelOneGaugeRedundancyPresent

/-- Source-claim discharge for open-bosonic D-brane spectrum package from Section 12.1.1. -/
def open_bosonic_dbrane_spectrum_package_via_source_claim
    (data : OpenBosonicDbraneSpectrumData)
    (h_source : StringSourceClaim
      AssumptionId.stringDbraneOpenBosonicSpectrum
      (OpenBosonicDbraneSpectrumPackage data)) :
    OpenBosonicDbraneSpectrumPackage data :=
  h_source.discharge

/-- Boundary-marginal open-string deformation data on a D-brane worldvolume. -/
structure DbraneWorldvolumeDeformationData where
  gaugeBoundaryCouplingPresent : SourceClaim
  transverseScalarBoundaryCouplingPresent : SourceClaim
  linearizedBoundaryMarginalityConstraints : SourceClaim
  constantScalarBackgroundShiftsBranePosition : SourceClaim
  openStringEndpointCarriesOppositeCharges : SourceClaim
/-- D-brane worldvolume deformation package:
massless open-string modes induce gauge/scalar boundary deformations, with
constant transverse scalar profile shifting D-brane position. -/
def DbraneWorldvolumeDeformationPackage
    (data : DbraneWorldvolumeDeformationData) : Prop :=
  data.gaugeBoundaryCouplingPresent /\
  data.transverseScalarBoundaryCouplingPresent /\
  data.linearizedBoundaryMarginalityConstraints /\
  data.constantScalarBackgroundShiftsBranePosition /\
  data.openStringEndpointCarriesOppositeCharges

/-- Source-claim discharge for D-brane worldvolume deformation package from Section 12.1.2. -/
def dbrane_worldvolume_deformation_package_via_source_claim
    (data : DbraneWorldvolumeDeformationData)
    (h_source : StringSourceClaim
      AssumptionId.stringDbraneBoundaryMarginalDeformations
      (DbraneWorldvolumeDeformationPackage data)) :
    DbraneWorldvolumeDeformationPackage data :=
  h_source.discharge

/-- Chan-Paton and gauge-enhancement data for multiple D-branes. -/
structure DbraneChanPatonData where
  stackSize : Nat
  alphaPrime : StringSlope
  transverseSeparationNorm : LengthScale
  wBosonMass : InvariantMass
  chanPatonMatrixFactorization : SourceClaim
  stretchedStringsCarryBifundamentalCharges : SourceClaim
  coincidentLimitEnhancesGaugeGroupToUStackSize : SourceClaim
/-- Chan-Paton package:
`H_(B^n,B^n) ~ H_(B,B) tensor Mat(n)` and W-boson mass
`m = |Delta x|/(2 pi alpha')` with `U(n)` enhancement at coincidence. -/
def DbraneChanPatonPackage (data : DbraneChanPatonData) : Prop :=
  data.stackSize > 0 /\
  data.alphaPrime > 0 /\
  data.wBosonMass = data.transverseSeparationNorm / (2 * Real.pi * data.alphaPrime) /\
  data.chanPatonMatrixFactorization /\
  data.stretchedStringsCarryBifundamentalCharges /\
  data.coincidentLimitEnhancesGaugeGroupToUStackSize

/-- Source-claim discharge for Chan-Paton/gauge-enhancement package from Section 12.1.3. -/
def dbrane_chan_paton_package_via_source_claim
    (data : DbraneChanPatonData)
    (h_source : StringSourceClaim
      AssumptionId.stringDbraneChanPatonGaugeEnhancement
      (DbraneChanPatonPackage data)) :
    DbraneChanPatonPackage data :=
  h_source.discharge

/-- BPS type-II D-brane boundary-condition and supersymmetry data. -/
structure TypeIIBpsDbraneBoundaryData where
  braneSpatialDimension : Nat
  superconformalBoundaryConditionsSatisfied : SourceClaim
  worldsheetFermionGluingSatisfied : SourceClaim
  ramondSpinFieldBoundaryConditionChosen : SourceClaim
  iiaOrIibParityConstraintSatisfied : SourceClaim
  preservesHalfSpacetimeSupercharges : SourceClaim
/-- Type-II BPS D-brane boundary package:
superconformal gluing plus Ramond-sector boundary conditions preserving half of
spacetime supersymmetry. -/
def TypeIIBpsDbraneBoundaryPackage
    (data : TypeIIBpsDbraneBoundaryData) : Prop :=
  data.braneSpatialDimension < 10 /\
  data.superconformalBoundaryConditionsSatisfied /\
  data.worldsheetFermionGluingSatisfied /\
  data.ramondSpinFieldBoundaryConditionChosen /\
  data.iiaOrIibParityConstraintSatisfied /\
  data.preservesHalfSpacetimeSupercharges

/-- Source-claim discharge for type-II BPS D-brane boundary/supersymmetry package from Section 12.2. -/
def type_ii_bps_dbrane_boundary_package_via_source_claim
    (data : TypeIIBpsDbraneBoundaryData)
    (h_source : StringSourceClaim
      AssumptionId.stringDbraneTypeIIBpsBoundarySupersymmetry
      (TypeIIBpsDbraneBoundaryPackage data)) :
    TypeIIBpsDbraneBoundaryPackage data :=
  h_source.discharge

/-- Open-superstring spectrum data on a BPS type-II D-brane. -/
structure OpenSuperstringDbraneSpectrumData where
  alphaPrime : StringSlope
  momentumParallelSq : MomentumSquaredScale
  oscillatorWeight : Nat
  massShellResidual : Dimless
  nsMasslessVectorAndTransverseScalarsPresent : SourceClaim
  rMasslessGoldstinoMultipletPresent : SourceClaim
  gsoProjectionRemovesNsTachyon : SourceClaim
  brstAndSiegelConstraints : SourceClaim

/-- Open superstring D-brane spectrum package:
mass shell `alpha' k^2 + N = 0` with GSO projection removing the NS tachyon and
producing massless NS/R worldvolume multiplets. -/
def OpenSuperstringDbraneSpectrumPackage
    (data : OpenSuperstringDbraneSpectrumData) : Prop :=
  data.alphaPrime > 0 /\
  data.massShellResidual =
    data.alphaPrime * data.momentumParallelSq + (data.oscillatorWeight : ScalingDimension) /\
  data.massShellResidual = 0 /\
  data.nsMasslessVectorAndTransverseScalarsPresent /\
  data.rMasslessGoldstinoMultipletPresent /\
  data.gsoProjectionRemovesNsTachyon /\
  data.brstAndSiegelConstraints

/-- Source-claim discharge for open-superstring D-brane spectrum package from Section 12.2.1. -/
def open_superstring_dbrane_spectrum_package_via_source_claim
    (data : OpenSuperstringDbraneSpectrumData)
    (h_source : StringSourceClaim
      AssumptionId.stringDbraneOpenSuperstringSpectrum
      (OpenSuperstringDbraneSpectrumPackage data)) :
    OpenSuperstringDbraneSpectrumPackage data :=
  h_source.discharge

/-- Boundary-state and RR-charge data for BPS type-II D-branes. -/
structure BpsDbraneBoundaryStateRrData where
  nsnsBoundaryStateComponentPresent : SourceClaim
  rrBoundaryStateComponentPresent : SourceClaim
  spinStructureAverageImposesGso : SourceClaim
  rrChargeNonzeroForBpsDbrane : SourceClaim
  antiDbraneFlipsRrChargeSign : SourceClaim
  cylinderModularCrossingRelationsSatisfied : SourceClaim
/-- BPS boundary-state RR package:
BPS D-branes carry NSNS and RR boundary-state components, satisfy modular
crossing consistency, and source RR gauge potentials with orientation sign. -/
def BpsDbraneBoundaryStateRrPackage
    (data : BpsDbraneBoundaryStateRrData) : Prop :=
  data.nsnsBoundaryStateComponentPresent /\
  data.rrBoundaryStateComponentPresent /\
  data.spinStructureAverageImposesGso /\
  data.rrChargeNonzeroForBpsDbrane /\
  data.antiDbraneFlipsRrChargeSign /\
  data.cylinderModularCrossingRelationsSatisfied

/-- Source-claim discharge for BPS boundary-state/RR-charge package from Section 12.2.2. -/
def bps_dbrane_boundary_state_rr_package_via_source_claim
    (data : BpsDbraneBoundaryStateRrData)
    (h_source : StringSourceClaim
      AssumptionId.stringDbraneBpsBoundaryStateRrCharge
      (BpsDbraneBoundaryStateRrPackage data)) :
    BpsDbraneBoundaryStateRrPackage data :=
  h_source.discharge

/-- Non-BPS D-brane construction data from brane-antibrane sectors. -/
structure NonBpsDbraneConstructionData where
  oppositeGsoProjectionInBraneAntibraneSector : SourceClaim
  braneAntibraneOpenStringTachyonPresent : SourceClaim
  projectedNonBpsBoundaryStatePureNsns : SourceClaim
  nonBpsDbraneRrChargeVanishes : SourceClaim
  allSpacetimeSupersymmetriesBroken : SourceClaim
  openStringTachyonSignalsClassicalInstability : SourceClaim
/-- Non-BPS D-brane package:
brane-antibrane projection yields non-BPS D-branes with no RR charge, full SUSY
breaking, and open-string tachyon instability. -/
def NonBpsDbraneConstructionPackage
    (data : NonBpsDbraneConstructionData) : Prop :=
  data.oppositeGsoProjectionInBraneAntibraneSector /\
  data.braneAntibraneOpenStringTachyonPresent /\
  data.projectedNonBpsBoundaryStatePureNsns /\
  data.nonBpsDbraneRrChargeVanishes /\
  data.allSpacetimeSupersymmetriesBroken /\
  data.openStringTachyonSignalsClassicalInstability

/-- Source-claim discharge for non-BPS D-brane construction package from Section 12.3. -/
def non_bps_dbrane_construction_package_via_source_claim
    (data : NonBpsDbraneConstructionData)
    (h_source : StringSourceClaim
      AssumptionId.stringDbraneNonBpsConstruction
      (NonBpsDbraneConstructionPackage data)) :
    NonBpsDbraneConstructionPackage data :=
  h_source.discharge

/-- Intersecting D-brane spectrum and supersymmetry data. -/
structure IntersectingDbraneNdData where
  alphaPrime : StringSlope
  ndDirectionCount : Nat
  nsIntersectionMassSq : MassSquaredScale
  rIntersectionFermionsMassless : SourceClaim
  ndCongruentZeroModFourPreservesQuarterBps : SourceClaim
  ndCongruentTwoModFourBreaksSupersymmetry : SourceClaim
/-- Intersecting D-brane ND package:
`m_NS^2 = ((d_ND/8)-1/2)/alpha'` with massless R fermions at intersections, and
SUSY determined by `d_ND mod 4`. -/
def IntersectingDbraneNdPackage (data : IntersectingDbraneNdData) : Prop :=
  data.alphaPrime > 0 /\
  data.ndDirectionCount % 2 = 0 /\
  data.nsIntersectionMassSq =
    ((data.ndDirectionCount : ScalingDimension) / 8 - (1 / 2 : ScalingDimension)) /
      data.alphaPrime /\
  data.rIntersectionFermionsMassless /\
  data.ndCongruentZeroModFourPreservesQuarterBps /\
  data.ndCongruentTwoModFourBreaksSupersymmetry

/-- Source-claim discharge for intersecting D-brane ND-spectrum package from Section 12.4.1. -/
def intersecting_dbrane_nd_package_via_source_claim
    (data : IntersectingDbraneNdData)
    (h_source : StringSourceClaim
      AssumptionId.stringDbraneIntersectingNdSpectrum
      (IntersectingDbraneNdPackage data)) :
    IntersectingDbraneNdPackage data :=
  h_source.discharge

/-- D-branes-at-angles data for low-lying open-string modes and BPS condition. -/
structure DbranesAtAnglesData where
  alphaPrime : StringSlope
  thetaOne : ThetaAngle
  thetaTwo : ThetaAngle
  d1d1PrimeLowestNsMassSq : MassSquaredScale
  d2d2PrimeModeOneMassSq : MassSquaredScale
  d2d2PrimeModeTwoMassSq : MassSquaredScale
  equalAnglesImpliesNoTachyon : SourceClaim
  equalAnglesImpliesQuarterBps : SourceClaim
/-- D-branes-at-angles package:
for D1-D1' the lowest NS mode has `m^2 = -theta/(2 pi alpha')`; for D2-D2'
the two low NS modes have masses proportional to `theta_1-theta_2`, and
`theta_1 = theta_2` gives tachyon-free quarter-BPS configuration. -/
def DbranesAtAnglesPackage (data : DbranesAtAnglesData) : Prop :=
  data.alphaPrime > 0 /\
  0 < data.thetaOne /\ data.thetaOne < Real.pi /\
  0 < data.thetaTwo /\ data.thetaTwo < Real.pi /\
  data.d1d1PrimeLowestNsMassSq =
    -data.thetaOne / (2 * Real.pi * data.alphaPrime) /\
  data.d2d2PrimeModeOneMassSq =
    (data.thetaOne - data.thetaTwo) / (2 * Real.pi * data.alphaPrime) /\
  data.d2d2PrimeModeTwoMassSq =
    (data.thetaTwo - data.thetaOne) / (2 * Real.pi * data.alphaPrime) /\
  data.equalAnglesImpliesNoTachyon /\
  data.equalAnglesImpliesQuarterBps

/-- Source-claim discharge for D-branes-at-angles package from Section 12.4.2. -/
def dbranes_at_angles_package_via_source_claim
    (data : DbranesAtAnglesData)
    (h_source : StringSourceClaim
      AssumptionId.stringDbraneAtAnglesStabilityBpsCondition
      (DbranesAtAnglesPackage data)) :
    DbranesAtAnglesPackage data :=
  h_source.discharge

end PhysicsLogic.StringTheory
