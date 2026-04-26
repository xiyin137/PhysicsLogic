import PhysicsLogic.Assumptions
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

/-- Assumed bosonic D-brane boundary-condition package from Section 12.1. -/
theorem bosonic_dbrane_boundary_package
    (data : BosonicDbraneBoundaryData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringDbraneBosonicBoundaryConditions
      (BosonicDbraneBoundaryPackage data)) :
    BosonicDbraneBoundaryPackage data := by
  exact h_phys.proof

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

/-- Assumed bosonic D-brane boundary-state package from Section 12.1. -/
theorem bosonic_dbrane_boundary_state_package
    (data : BosonicDbraneBoundaryStateData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringDbraneBosonicBoundaryStateNormalization
      (BosonicDbraneBoundaryStatePackage data)) :
    BosonicDbraneBoundaryStatePackage data := by
  exact h_phys.proof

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

/-- Assumed open-bosonic D-brane spectrum package from Section 12.1.1. -/
theorem open_bosonic_dbrane_spectrum_package
    (data : OpenBosonicDbraneSpectrumData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringDbraneOpenBosonicSpectrum
      (OpenBosonicDbraneSpectrumPackage data)) :
    OpenBosonicDbraneSpectrumPackage data := by
  exact h_phys.proof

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

/-- Assumed D-brane worldvolume deformation package from Section 12.1.2. -/
theorem dbrane_worldvolume_deformation_package
    (data : DbraneWorldvolumeDeformationData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringDbraneBoundaryMarginalDeformations
      (DbraneWorldvolumeDeformationPackage data)) :
    DbraneWorldvolumeDeformationPackage data := by
  exact h_phys.proof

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

/-- Assumed Chan-Paton/gauge-enhancement package from Section 12.1.3. -/
theorem dbrane_chan_paton_package
    (data : DbraneChanPatonData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringDbraneChanPatonGaugeEnhancement
      (DbraneChanPatonPackage data)) :
    DbraneChanPatonPackage data := by
  exact h_phys.proof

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

/-- Assumed type-II BPS D-brane boundary/supersymmetry package from Section 12.2. -/
theorem type_ii_bps_dbrane_boundary_package
    (data : TypeIIBpsDbraneBoundaryData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringDbraneTypeIIBpsBoundarySupersymmetry
      (TypeIIBpsDbraneBoundaryPackage data)) :
    TypeIIBpsDbraneBoundaryPackage data := by
  exact h_phys.proof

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

/-- Assumed open-superstring D-brane spectrum package from Section 12.2.1. -/
theorem open_superstring_dbrane_spectrum_package
    (data : OpenSuperstringDbraneSpectrumData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringDbraneOpenSuperstringSpectrum
      (OpenSuperstringDbraneSpectrumPackage data)) :
    OpenSuperstringDbraneSpectrumPackage data := by
  exact h_phys.proof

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

/-- Assumed BPS boundary-state/RR-charge package from Section 12.2.2. -/
theorem bps_dbrane_boundary_state_rr_package
    (data : BpsDbraneBoundaryStateRrData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringDbraneBpsBoundaryStateRrCharge
      (BpsDbraneBoundaryStateRrPackage data)) :
    BpsDbraneBoundaryStateRrPackage data := by
  exact h_phys.proof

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

/-- Assumed non-BPS D-brane construction package from Section 12.3. -/
theorem non_bps_dbrane_construction_package
    (data : NonBpsDbraneConstructionData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringDbraneNonBpsConstruction
      (NonBpsDbraneConstructionPackage data)) :
    NonBpsDbraneConstructionPackage data := by
  exact h_phys.proof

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

/-- Assumed intersecting D-brane ND-spectrum package from Section 12.4.1. -/
theorem intersecting_dbrane_nd_package
    (data : IntersectingDbraneNdData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringDbraneIntersectingNdSpectrum
      (IntersectingDbraneNdPackage data)) :
    IntersectingDbraneNdPackage data := by
  exact h_phys.proof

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

/-- Assumed D-branes-at-angles package from Section 12.4.2. -/
theorem dbranes_at_angles_package
    (data : DbranesAtAnglesData)
    (h_phys : PhysicsAssumption
      AssumptionId.stringDbraneAtAnglesStabilityBpsCondition
      (DbranesAtAnglesPackage data)) :
    DbranesAtAnglesPackage data := by
  exact h_phys.proof

end PhysicsLogic.StringTheory
