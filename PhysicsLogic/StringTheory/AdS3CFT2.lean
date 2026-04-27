import PhysicsLogic.StringTheory.SourceClaims
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt

namespace PhysicsLogic.StringTheory

set_option autoImplicit false

/-- Endomorphism algebra used for operator-valued worldsheet mode interfaces. -/
abbrev ModeEndomorphism (H : Type*) [AddCommGroup H] [Module ℂ H] := Module.End ℂ H

/-- Internal compact space choice for the D1-D5 system. -/
inductive D1D5InternalSpace where
  | t4
  | k3
  deriving DecidableEq, Repr

/-- D1/D5 charge and instanton-number data. -/
structure D1D5InstantonChargeData where
  q1 : ℕ
  q5 : ℕ
  instantonNumber : ℕ
  internalSpace : D1D5InternalSpace

/-- Instanton-number/charge map:
`n = Q1` for `T^4`, `n = Q1 + Q5` for K3. -/
def D1D5InstantonChargeMap (data : D1D5InstantonChargeData) : Prop :=
  data.q1 > 0 ∧
  data.q5 > 0 ∧
  match data.internalSpace with
  | .t4 => data.instantonNumber = data.q1
  | .k3 => data.instantonNumber = data.q1 + data.q5

/-- Source-claim discharge definition for D1/D5 instanton-number mapping for `T^4` and K3 compactifications. -/
def d1_d5_instanton_charge_map_via_source_claim
    (data : D1D5InstantonChargeData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS3D1D5InstantonChargeMap
      (D1D5InstantonChargeMap data)) :
    D1D5InstantonChargeMap data :=
  h_source.discharge

/-- Low-energy branch-structure data for the 2D `(4,4)` D1-D5 gauge theory. -/
structure D1D5BranchStructureData where
  fiDeformationScale : MassSquaredScale
  coulombBranchLifted : SourceClaim
  higgsBranchFromDTermQuotient : SourceClaim
  higgsBranchMatchesAdhmInstantonModuli : SourceClaim
/-- Branch-structure package:
FI deformation lifts the Coulomb branch and Higgs branch matches ADHM data. -/
def D1D5BranchStructurePackage (data : D1D5BranchStructureData) : Prop :=
  data.higgsBranchFromDTermQuotient ∧
  data.higgsBranchMatchesAdhmInstantonModuli ∧
  (data.fiDeformationScale > 0 → data.coulombBranchLifted)

/-- Source-claim discharge definition for D1-D5 branch-structure package with FI-induced lifting of Coulomb branch. -/
def d1_d5_branch_structure_package_via_source_claim
    (data : D1D5BranchStructureData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS3D1D5BranchStructure
      (D1D5BranchStructurePackage data)) :
    D1D5BranchStructurePackage data :=
  h_source.discharge

/-- Dimension data for the D1-D5 Higgs-branch instanton moduli space. -/
structure D1D5InstantonModuliDimensionData where
  q1 : ℕ
  q5 : ℕ
  internalSpace : D1D5InternalSpace
  moduliDimension : ℕ

/-- Instanton-moduli dimension package:
`dim = 4 Q1 Q5` for `T^4`, `dim = 4 (Q1 Q5 + 1)` for K3. -/
def D1D5InstantonModuliDimensionPackage
    (data : D1D5InstantonModuliDimensionData) : Prop :=
  data.q1 > 0 ∧
  data.q5 > 0 ∧
  match data.internalSpace with
  | .t4 => data.moduliDimension = 4 * data.q1 * data.q5
  | .k3 => data.moduliDimension = 4 * (data.q1 * data.q5 + 1)

/-- Source-claim discharge definition for D1-D5 instanton-moduli dimension relation. -/
def d1_d5_instanton_moduli_dimension_package_via_source_claim
    (data : D1D5InstantonModuliDimensionData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS3D1D5InstantonModuliDimension
      (D1D5InstantonModuliDimensionPackage data)) :
    D1D5InstantonModuliDimensionPackage data :=
  h_source.discharge

/-- Near-horizon geometric parameter data for the D1-D5 black-brane system. -/
structure D1D5NearHorizonData where
  stringCoupling : DimensionlessCoupling
  alphaPrime : StringSlope
  m4Volume : VolumeScale
  q1 : ℕ
  q5 : ℕ
  r1Sq : AreaScale
  r5Sq : AreaScale
  geometryIsAdS3TimesS3TimesM4 : SourceClaim
  fluxQuantizationMatchesQ5Q1Charges : SourceClaim
/-- D1-D5 near-horizon package:
`R1^2 = g Q1 α' (2π sqrt(α'))^4 / V4`, `R5^2 = g Q5 α'`, and
near-horizon geometry `AdS3 x S3 x M4`. -/
def D1D5NearHorizonPackage (data : D1D5NearHorizonData) : Prop :=
  data.stringCoupling > 0 ∧
  data.alphaPrime > 0 ∧
  data.m4Volume > 0 ∧
  data.q1 > 0 ∧
  data.q5 > 0 ∧
  data.r1Sq =
    data.stringCoupling * (data.q1 : ℝ) * data.alphaPrime *
      ((2 * Real.pi * Real.sqrt data.alphaPrime) ^ (4 : ℕ) / data.m4Volume) ∧
  data.r5Sq = data.stringCoupling * (data.q5 : ℝ) * data.alphaPrime ∧
  data.geometryIsAdS3TimesS3TimesM4 ∧
  data.fluxQuantizationMatchesQ5Q1Charges

/-- Source-claim discharge definition for D1-D5 near-horizon/decoupling package. -/
def d1_d5_near_horizon_package_via_source_claim
    (data : D1D5NearHorizonData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS3D1D5NearHorizonGeometry
      (D1D5NearHorizonPackage data)) :
    D1D5NearHorizonPackage data :=
  h_source.discharge

/-- Brown-Henneaux central-charge data for the D1-D5 AdS3 dual pair. -/
structure D1D5CentralChargeData where
  q1 : ℕ
  q5 : ℕ
  centralCharge : CentralCharge

/-- Central-charge package:
`c = 6 Q1 Q5`. -/
def D1D5CentralChargePackage (data : D1D5CentralChargeData) : Prop :=
  data.q1 > 0 ∧
  data.q5 > 0 ∧
  data.centralCharge = 6 * (data.q1 : ℝ) * (data.q5 : ℝ)

/-- Source-claim discharge definition for Brown-Henneaux/D1-D5 central-charge relation. -/
def d1_d5_central_charge_package_via_source_claim
    (data : D1D5CentralChargeData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS3D1D5CentralCharge
      (D1D5CentralChargePackage data)) :
    D1D5CentralChargePackage data :=
  h_source.discharge

/-- Conformal-manifold/U-duality data for D1-D5 CFT moduli. -/
structure D1D5ConformalManifoldData where
  q1 : ℕ
  q5 : ℕ
  gcdCharge : ℕ
  invariantK : ℕ
  tau : ℂ
  tauTilde : ℂ
  moduliSpaceMatchesQuaternionicCoset : SourceClaim
  gamma0SubgroupActsOnTau : SourceClaim
/-- Conformal-manifold/U-duality package:
`Q1 Q5 = k (gcd(Q1,Q5))^2`, attractor `τ~ = (Q1/Q5) τ`,
and moduli-space/coset tags. -/
def D1D5ConformalManifoldPackage (data : D1D5ConformalManifoldData) : Prop :=
  data.q1 > 0 ∧
  data.q5 > 0 ∧
  data.gcdCharge = Nat.gcd data.q1 data.q5 ∧
  data.invariantK * data.gcdCharge ^ (2 : ℕ) = data.q1 * data.q5 ∧
  data.tauTilde = ((data.q1 : ℂ) / (data.q5 : ℂ)) * data.tau ∧
  data.moduliSpaceMatchesQuaternionicCoset ∧
  data.gamma0SubgroupActsOnTau

/-- Source-claim discharge definition for D1-D5 conformal-manifold/U-duality package. -/
def d1_d5_conformal_manifold_package_via_source_claim
    (data : D1D5ConformalManifoldData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS3D1D5ConformalManifoldUduality
      (D1D5ConformalManifoldPackage data)) :
    D1D5ConformalManifoldPackage data :=
  h_source.discharge

/-- Symmetric-product orbifold locus data in the D1-D5 conformal manifold. -/
structure D1D5SymmetricOrbifoldData where
  q1 : ℕ
  q5 : ℕ
  fiDeformationScale : MassSquaredScale
  orbifoldIsSymmetricProductT4 : SourceClaim
  orbifoldSymmetricLocusAtReTauHalf : SourceClaim
  coulombBranchLifted : SourceClaim
/-- Symmetric-orbifold package:
`Sym^(Q1 Q5)(T^4)` locus and FI deformation lifting of the Coulomb branch. -/
def D1D5SymmetricOrbifoldPackage (data : D1D5SymmetricOrbifoldData) : Prop :=
  data.q1 > 0 ∧
  data.q5 > 0 ∧
  data.orbifoldIsSymmetricProductT4 ∧
  data.orbifoldSymmetricLocusAtReTauHalf ∧
  (data.fiDeformationScale > 0 → data.coulombBranchLifted)

/-- Source-claim discharge definition for symmetric-product orbifold/FI-lift package for D1-D5 CFT. -/
def d1_d5_symmetric_orbifold_package_via_source_claim
    (data : D1D5SymmetricOrbifoldData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS3D1D5SymmetricOrbifoldLocus
      (D1D5SymmetricOrbifoldPackage data)) :
    D1D5SymmetricOrbifoldPackage data :=
  h_source.discharge

/-- Bosonic AdS3 WZW parameter data. -/
structure AdS3BosonicWZWData where
  radius : LengthScale
  alphaPrime : StringSlope
  levelK : ScalingDimension

/-- Bosonic AdS3 WZW level/radius relation:
`k = R^2/α'`. -/
def AdS3BosonicWZWLevelRadiusRelation (data : AdS3BosonicWZWData) : Prop :=
  data.radius > 0 ∧
  data.alphaPrime > 0 ∧
  data.levelK = data.radius ^ (2 : ℕ) / data.alphaPrime

/-- Source-claim discharge definition for bosonic AdS3 WZW level/radius relation. -/
def ads3_bosonic_wzw_level_radius_relation_via_source_claim
    (data : AdS3BosonicWZWData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS3BosonicWzwLevelRadius
      (AdS3BosonicWZWLevelRadiusRelation data)) :
    AdS3BosonicWZWLevelRadiusRelation data :=
  h_source.discharge

/-- Bosonic `SL(2,R)` spectral-flow mode-eigenvalue data. -/
structure AdS3BosonicSpectralFlowData where
  levelK : ScalingDimension
  flowW : ℤ
  j3ModeEigenvalue : ℤ → ℝ
  virasoroModeEigenvalue : ℤ → ℝ
  flowedJ3ModeEigenvalue : ℤ → ℝ
  flowedVirasoroModeEigenvalue : ℤ → ℝ

/-- Spectral-flow automorphism package:
`J_n^3 -> J_n^3 - (k/2) w δ_{n,0}`,
`L_n -> L_n + w J_n^3 - (k/4) w^2 δ_{n,0}`. -/
def AdS3BosonicSpectralFlowPackage (data : AdS3BosonicSpectralFlowData) : Prop :=
  data.levelK > 2 ∧
  (∀ n : ℤ,
    data.flowedJ3ModeEigenvalue n =
      data.j3ModeEigenvalue n -
        (data.levelK / 2) * (data.flowW : ℝ) * (if n = 0 then 1 else 0)) ∧
  (∀ n : ℤ,
    data.flowedVirasoroModeEigenvalue n =
      data.virasoroModeEigenvalue n + (data.flowW : ℝ) * data.j3ModeEigenvalue n -
        (data.levelK / 4) * (data.flowW : ℝ) ^ (2 : ℕ) * (if n = 0 then 1 else 0))

/-- Source-claim discharge definition for bosonic AdS3 spectral-flow automorphism package. -/
def ads3_bosonic_spectral_flow_package_via_source_claim
    (data : AdS3BosonicSpectralFlowData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS3BosonicSpectralFlow
      (AdS3BosonicSpectralFlowPackage data)) :
    AdS3BosonicSpectralFlowPackage data :=
  h_source.discharge

/-- Bosonic `SL(2,R)` spectral-flow data in operator form on a CFT state space. -/
structure AdS3BosonicSpectralFlowOperatorData
    (H : Type*) [AddCommGroup H] [Module ℂ H] where
  levelK : ScalingDimension
  flowW : ℤ
  j3Mode : ℤ → ModeEndomorphism H
  virasoroMode : ℤ → ModeEndomorphism H
  flowedJ3Mode : ℤ → ModeEndomorphism H
  flowedVirasoroMode : ℤ → ModeEndomorphism H

/-- Operator-valued bosonic spectral-flow package:
`J_n^3 -> J_n^3 - (k/2) w δ_{n,0} 1`,
`L_n -> L_n + w J_n^3 - (k/4) w^2 δ_{n,0} 1`. -/
def AdS3BosonicSpectralFlowOperatorPackage
    {H : Type*} [AddCommGroup H] [Module ℂ H]
    (data : AdS3BosonicSpectralFlowOperatorData H) : Prop :=
  data.levelK > 2 ∧
  (∀ n : ℤ,
    data.flowedJ3Mode n =
      data.j3Mode n -
        ((((data.levelK / 2) * (data.flowW : ℝ) * (if n = 0 then 1 else 0) : ℝ) : ℂ) •
          (1 : ModeEndomorphism H))) ∧
  (∀ n : ℤ,
    data.flowedVirasoroMode n =
      data.virasoroMode n + ((data.flowW : ℂ) • data.j3Mode n) -
        ((((data.levelK / 4) * (data.flowW : ℝ) ^ (2 : ℕ) * (if n = 0 then 1 else 0) : ℝ) : ℂ) •
          (1 : ModeEndomorphism H)))

/-- Source-claim discharge definition for bosonic AdS3 spectral-flow automorphism package in operator form. -/
def ads3_bosonic_spectral_flow_operator_package_via_source_claim
    {H : Type*} [AddCommGroup H] [Module ℂ H]
    (data : AdS3BosonicSpectralFlowOperatorData H)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS3BosonicSpectralFlow
      (AdS3BosonicSpectralFlowOperatorPackage data)) :
    AdS3BosonicSpectralFlowOperatorPackage data :=
  h_source.discharge

/-- AdS3 bosonic-string representation-space data. -/
structure AdS3BosonicPhysicalSpectrumData where
  levelK : ScalingDimension
  jDiscrete : ScalingDimension
  jContinuousRealPart : ScalingDimension
  continuousParameter : ScalingDimension
  includesDiscreteSpectralFlowedRepresentations : SourceClaim
  includesContinuousSpectralFlowedRepresentations : SourceClaim
/-- Allowed representation package:
discrete `1/2 < j < (k-1)/2`, continuous `j = 1/2 + i s`,
with spectral-flowed sectors included. -/
def AdS3BosonicPhysicalSpectrumPackage
    (data : AdS3BosonicPhysicalSpectrumData) : Prop :=
  data.levelK > 2 ∧
  (1 : ℝ) / 2 < data.jDiscrete ∧
  data.jDiscrete < (data.levelK - 1) / 2 ∧
  data.jContinuousRealPart = (1 : ℝ) / 2 ∧
  data.continuousParameter ≥ 0 ∧
  data.includesDiscreteSpectralFlowedRepresentations ∧
  data.includesContinuousSpectralFlowedRepresentations

/-- Source-claim discharge definition for bosonic AdS3 physical-spectrum representation package. -/
def ads3_bosonic_physical_spectrum_package_via_source_claim
    (data : AdS3BosonicPhysicalSpectrumData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS3BosonicPhysicalSpectrum
      (AdS3BosonicPhysicalSpectrumPackage data)) :
    AdS3BosonicPhysicalSpectrumPackage data :=
  h_source.discharge

/-- Bosonic AdS3 string mass-shell/spacetime-energy data. -/
structure AdS3BosonicMassShellData where
  levelK : ScalingDimension
  spinJ : ScalingDimension
  mQuantum : ScalingDimension
  flowW : ℤ
  currentDescendantLevel : ScalingDimension
  virasoroDescendantLevel : ScalingDimension
  internalWeight : ScalingDimension
  j0Three : ScalingDimension

/-- Bosonic AdS3 mass-shell package:
`-j(j-1)/(k-2) - w m - k w^2/4 + N + l + h - 1 = 0`,
`J_0^3 = m + k w/2`. -/
def AdS3BosonicMassShellPackage (data : AdS3BosonicMassShellData) : Prop :=
  data.levelK > 2 ∧
  data.currentDescendantLevel ≥ 0 ∧
  data.virasoroDescendantLevel ≥ 0 ∧
  data.j0Three = data.mQuantum + (data.levelK / 2) * (data.flowW : ℝ) ∧
  -(data.spinJ * (data.spinJ - 1)) / (data.levelK - 2) -
      (data.flowW : ℝ) * data.mQuantum -
      (data.levelK / 4) * (data.flowW : ℝ) ^ (2 : ℕ) +
      data.currentDescendantLevel + data.virasoroDescendantLevel + data.internalWeight - 1 = 0

/-- Source-claim discharge definition for bosonic AdS3 mass-shell/energy package. -/
def ads3_bosonic_mass_shell_package_via_source_claim
    (data : AdS3BosonicMassShellData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS3BosonicMassShell
      (AdS3BosonicMassShellPackage data)) :
    AdS3BosonicMassShellPackage data :=
  h_source.discharge

/-- Purely `(NS,NS)` AdS3xS3xM4 superstring background data. -/
structure AdS3NSNSSuperstringBackgroundData where
  levelK : ScalingDimension
  radius : LengthScale
  alphaPrime : StringSlope
  matterCentralCharge : CentralCharge
  worldsheetMatterFactorizationClaim : SourceClaim
/-- NSNS superstring worldsheet package:
`R^2 = k α'`, worldsheet SCFT
`hatSL(2)_k x hatSU(2)_k x M4`, and `c=15`. -/
def AdS3NSNSSuperstringBackgroundPackage
    (data : AdS3NSNSSuperstringBackgroundData) : Prop :=
  data.levelK > 0 ∧
  data.radius > 0 ∧
  data.alphaPrime > 0 ∧
  data.radius ^ (2 : ℕ) = data.levelK * data.alphaPrime ∧
  data.worldsheetMatterFactorizationClaim ∧
  data.matterCentralCharge = 15

/-- Source-claim discharge definition for purely-NSNS AdS3 superstring worldsheet package. -/
def ads3_nsns_superstring_background_package_via_source_claim
    (data : AdS3NSNSSuperstringBackgroundData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS3NsnsSuperstringWorldsheet
      (AdS3NSNSSuperstringBackgroundPackage data)) :
    AdS3NSNSSuperstringBackgroundPackage data :=
  h_source.discharge

/-- `(NS,NS)` AdS3 superstring mass-shell/BPS data. -/
structure AdS3NSNSSuperstringMassShellData where
  levelK : ScalingDimension
  spinJ : ScalingDimension
  mQuantum : ScalingDimension
  flowW : ℤ
  adsDescendantLevel : ScalingDimension
  suDescendantLevel : ScalingDimension
  internalWeight : ScalingDimension
  suSpin : ScalingDimension
  j0Three : ScalingDimension

/-- NSNS mass-shell package in the AdS3 sector:
`-j(j-1)/k - w m - k w^2/4 + N + N' + h_int = 1/2`,
`J_0^3 = m + k w/2`, and BPS lower bound `J_0^3 >= j' + h_int`. -/
def AdS3NSNSSuperstringMassShellPackage
    (data : AdS3NSNSSuperstringMassShellData) : Prop :=
  data.levelK > 0 ∧
  data.adsDescendantLevel ≥ 0 ∧
  data.suDescendantLevel ≥ 0 ∧
  data.internalWeight ≥ 0 ∧
  data.j0Three = data.mQuantum + (data.levelK / 2) * (data.flowW : ℝ) ∧
  -(data.spinJ * (data.spinJ - 1)) / data.levelK -
      (data.flowW : ℝ) * data.mQuantum -
      (data.levelK / 4) * (data.flowW : ℝ) ^ (2 : ℕ) +
      data.adsDescendantLevel + data.suDescendantLevel + data.internalWeight = (1 : ℝ) / 2 ∧
  data.j0Three ≥ data.suSpin + data.internalWeight

/-- Source-claim discharge definition for NSNS AdS3 superstring mass-shell/BPS package. -/
def ads3_nsns_superstring_mass_shell_package_via_source_claim
    (data : AdS3NSNSSuperstringMassShellData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS3NsnsSuperstringMassShell
      (AdS3NSNSSuperstringMassShellPackage data)) :
    AdS3NSNSSuperstringMassShellPackage data :=
  h_source.discharge

/-- Mixed `(NS,NS)`/`(R,R)` flux parameterization data in AdS3xS3xM4. -/
structure AdS3MixedFluxData where
  stringCoupling : DimensionlessCoupling
  alphaPrime : StringSlope
  nsFluxK5 : ℕ
  rrFluxQ5 : ℕ
  radius : LengthScale
  mu : ScalingDimension

/-- Mixed-flux package:
`R^2 = α' sqrt(K5^2 + g_B^2 Q5^2)`,
`mu = g_B Q5 / K5`. -/
def AdS3MixedFluxPackage (data : AdS3MixedFluxData) : Prop :=
  data.stringCoupling > 0 ∧
  data.alphaPrime > 0 ∧
  data.nsFluxK5 > 0 ∧
  data.radius > 0 ∧
  data.radius ^ (2 : ℕ) =
    data.alphaPrime *
      Real.sqrt
        ((data.nsFluxK5 : ℝ) ^ (2 : ℕ) +
          (data.stringCoupling * (data.rrFluxQ5 : ℝ)) ^ (2 : ℕ)) ∧
  data.mu = data.stringCoupling * (data.rrFluxQ5 : ℝ) / (data.nsFluxK5 : ℝ)

/-- Source-claim discharge definition for AdS3 mixed-flux parameterization package. -/
def ads3_mixed_flux_package_via_source_claim
    (data : AdS3MixedFluxData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS3MixedFluxParameterization
      (AdS3MixedFluxPackage data)) :
    AdS3MixedFluxPackage data :=
  h_source.discharge

/-- Long-string transition data across `(NS,NS)` and mixed `(NS,NS)/(R,R)` AdS3 fluxes. -/
structure AdS3MixedFluxLongStringTransitionData where
  nsFluxK5 : ℕ
  mu : ScalingDimension
  longStringContinuumPresent : SourceClaim
  longStringSpectrumDiscrete : SourceClaim
  shortLongDistinctionSharp : SourceClaim
  longStringsReachBoundaryAtFiniteEnergy : SourceClaim
  nsnsLongStringThresholdDimension : ScalingDimension

/-- Long-string transition package in mixed-flux AdS3:
at `mu = 0` the continuum is present with threshold `Delta = K5/2`,
while at nonzero `mu` long strings are discretized, cannot reach the AdS
boundary at finite energy, and the short/long distinction is no longer sharp. -/
def AdS3MixedFluxLongStringTransitionPackage
    (data : AdS3MixedFluxLongStringTransitionData) : Prop :=
  data.nsFluxK5 > 0 ∧
  data.mu ≥ 0 ∧
  (data.mu = 0 → data.longStringContinuumPresent) ∧
  (data.mu = 0 → ¬ data.longStringSpectrumDiscrete) ∧
  (data.mu = 0 → data.shortLongDistinctionSharp) ∧
  (data.mu = 0 → data.longStringsReachBoundaryAtFiniteEnergy) ∧
  (data.mu = 0 →
    data.nsnsLongStringThresholdDimension = (data.nsFluxK5 : ℝ) / 2) ∧
  (data.mu ≠ 0 → ¬ data.longStringContinuumPresent) ∧
  (data.mu ≠ 0 → data.longStringSpectrumDiscrete) ∧
  (data.mu ≠ 0 → ¬ data.shortLongDistinctionSharp) ∧
  (data.mu ≠ 0 → ¬ data.longStringsReachBoundaryAtFiniteEnergy)

/-- Source-claim discharge definition for mixed-flux long-string transition package in AdS3. -/
def ads3_mixed_flux_long_string_transition_package_via_source_claim
    (data : AdS3MixedFluxLongStringTransitionData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS3MixedFluxLongStringSpectrumTransition
      (AdS3MixedFluxLongStringTransitionPackage data)) :
    AdS3MixedFluxLongStringTransitionPackage data :=
  h_source.discharge

/-- Data for the mixed-flux parameter-definition block `mu = g_B Q5 / K5`, `k = K5`. -/
structure AdS3MixedFluxMuKDefinitionData where
  stringCoupling : DimensionlessCoupling
  rrFluxQ5 : ℕ
  nsFluxK5 : ℕ
  mu : ScalingDimension
  levelK : ScalingDimension

/-- Mixed-flux `mu`/`k` definition package:
`mu = g_B Q5 / K5` and `k = K5`, with positive coupling and flux data. -/
def AdS3MixedFluxMuKDefinitionPackage
    (data : AdS3MixedFluxMuKDefinitionData) : Prop :=
  data.stringCoupling > 0 ∧
  data.rrFluxQ5 > 0 ∧
  data.nsFluxK5 > 0 ∧
  data.levelK > 0 ∧
  data.levelK = (data.nsFluxK5 : ℝ) ∧
  data.mu = data.stringCoupling * (data.rrFluxQ5 : ℝ) / (data.nsFluxK5 : ℝ)

/-- Source-claim discharge definition for mixed-flux `mu`/`k` definition package in AdS3. -/
def ads3_mixed_flux_mu_k_definition_package_via_source_claim
    (data : AdS3MixedFluxMuKDefinitionData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS3MixedFluxMuKDefinition
      (AdS3MixedFluxMuKDefinitionPackage data)) :
    AdS3MixedFluxMuKDefinitionPackage data :=
  h_source.discharge

/-- Data for the mixed-flux pulsating turning-point relation in AdS3. -/
structure AdS3MixedFluxPulsatingTurningPointData where
  alphaPrime : StringSlope
  radiusSquared : StringSlope
  k5Flux : FluxQuantum
  maximalRadius : LengthScale
  turningPointScalingDimension : ScalingDimension
  radialVelocityAtTurningPoint : VelocitySquared
  maximalRadiusIsTurningPoint : SourceClaim
/-- Mixed-flux pulsating turning-point package:
`r0` is the maximal radius of oscillatory motion, with turning-point
condition `dot r = 0`, and
`Delta = (R^2/alpha') r0 sqrt(1+r0^2) - K5 r0^2`. -/
def AdS3MixedFluxPulsatingTurningPointPackage
    (data : AdS3MixedFluxPulsatingTurningPointData) : Prop :=
  data.alphaPrime > 0 ∧
  data.radiusSquared > 0 ∧
  data.k5Flux > 0 ∧
  data.maximalRadius ≥ 0 ∧
  data.maximalRadiusIsTurningPoint ∧
  data.radialVelocityAtTurningPoint = 0 ∧
  data.turningPointScalingDimension =
    (data.radiusSquared / data.alphaPrime).value * data.maximalRadius.value *
      Real.sqrt (1 + data.maximalRadius.value ^ (2 : ℕ)) -
      data.k5Flux * data.maximalRadius.value ^ (2 : ℕ)

/-- Source-claim discharge definition for mixed-flux pulsating turning-point package in AdS3. -/
def ads3_mixed_flux_pulsating_turning_point_package_via_source_claim
    (data : AdS3MixedFluxPulsatingTurningPointData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS3MixedFluxPulsatingTurningPoint
      (AdS3MixedFluxPulsatingTurningPointPackage data)) :
    AdS3MixedFluxPulsatingTurningPointPackage data :=
  h_source.discharge

/-- Data for mixed-flux pulsating integral quantization in AdS3. -/
structure AdS3MixedFluxPulsatingIntegralQuantizationData where
  alphaPrime : StringSlope
  radiusSquared : StringSlope
  excitationNumber : ℤ
  maximalRadius : LengthScale
  bohrSommerfeldPeriod : Angle
  bohrSommerfeldPeriodRepresentsTwoPi : SourceClaim
  bohrSommerfeldIntegral : Angle

/-- Mixed-flux pulsating integral-quantization package:
`2 ∮_0^{r0} dr (R^2/alpha') (dot r/(1+r^2)) = period * n`,
with `period` marked as `2pi`. -/
def AdS3MixedFluxPulsatingIntegralQuantizationPackage
    (data : AdS3MixedFluxPulsatingIntegralQuantizationData) : Prop :=
  data.alphaPrime > 0 ∧
  data.radiusSquared > 0 ∧
  data.maximalRadius ≥ 0 ∧
  (data.excitationNumber : ScalingDimension) ≥ 0 ∧
  data.bohrSommerfeldPeriod > 0 ∧
  data.bohrSommerfeldPeriodRepresentsTwoPi ∧
  data.bohrSommerfeldIntegral =
    data.bohrSommerfeldPeriod * (data.excitationNumber : ScalingDimension)

/-- Source-claim discharge definition for mixed-flux pulsating integral-quantization package in AdS3. -/
def ads3_mixed_flux_pulsating_integral_quantization_package_via_source_claim
    (data : AdS3MixedFluxPulsatingIntegralQuantizationData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS3MixedFluxPulsatingIntegralQuantization
      (AdS3MixedFluxPulsatingIntegralQuantizationPackage data)) :
    AdS3MixedFluxPulsatingIntegralQuantizationPackage data :=
  h_source.discharge

/-- Data for the mixed-flux pulsating Bohr-Sommerfeld quantization package in AdS3. -/
structure AdS3MixedFluxPulsatingBohrSommerfeldData where
  turningPoint : AdS3MixedFluxPulsatingTurningPointData
  integral : AdS3MixedFluxPulsatingIntegralQuantizationData

/-- Mixed-flux pulsating Bohr-Sommerfeld package:
compositional package combining the turning-point relation and integral
quantization unit, with shared `alpha'`, `R^2`, and `r0` data. -/
def AdS3MixedFluxPulsatingBohrSommerfeldPackage
    (data : AdS3MixedFluxPulsatingBohrSommerfeldData) : Prop :=
  AdS3MixedFluxPulsatingTurningPointPackage data.turningPoint ∧
  AdS3MixedFluxPulsatingIntegralQuantizationPackage data.integral ∧
  data.turningPoint.alphaPrime = data.integral.alphaPrime ∧
  data.turningPoint.radiusSquared = data.integral.radiusSquared ∧
  data.turningPoint.maximalRadius = data.integral.maximalRadius

/-- Source-claim discharge definition for mixed-flux pulsating Bohr-Sommerfeld package in AdS3. -/
def ads3_mixed_flux_pulsating_bohr_sommerfeld_package_via_source_claim
    (data : AdS3MixedFluxPulsatingBohrSommerfeldData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS3MixedFluxPulsatingBohrSommerfeld
      (AdS3MixedFluxPulsatingBohrSommerfeldPackage data)) :
    AdS3MixedFluxPulsatingBohrSommerfeldPackage data :=
  h_source.discharge

/-- Circular pulsating-string energy-shift data at small mixed-flux parameter `mu`. -/
structure AdS3MixedFluxPulsatingData where
  n : ScalingDimension
  k : ScalingDimension
  mu : ScalingDimension
  delta : ScalingDimension

/-- Semi-classical pulsating-string small-`mu` expansion package:
`Delta = -2n + 2sqrt(nk) + mu^2 * (...)` up to order `mu^2`. -/
def AdS3MixedFluxPulsatingPackage (data : AdS3MixedFluxPulsatingData) : Prop :=
  data.n > 0 ∧
  data.k > 0 ∧
  data.mu ≥ 0 ∧
  data.delta =
    -2 * data.n + 2 * Real.sqrt (data.n * data.k) +
      data.mu ^ (2 : ℕ) *
        (Real.sqrt (data.n * data.k) / 2 +
          (2 * data.n * data.k - 3 * data.n * Real.sqrt (data.n * data.k)) /
            (2 * (2 * Real.sqrt data.n - Real.sqrt data.k) ^ (2 : ℕ)))

/-- Source-claim discharge definition for small-`mu` mixed-flux correction package for circular pulsating strings. -/
def ads3_mixed_flux_pulsating_package_via_source_claim
    (data : AdS3MixedFluxPulsatingData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS3MixedFluxPulsatingShift
      (AdS3MixedFluxPulsatingPackage data)) :
    AdS3MixedFluxPulsatingPackage data :=
  h_source.discharge

/-- Data for compositional reconstruction of the mixed-flux small-`mu`
pulsating spectrum from the `mu`/`k` definition and Bohr-Sommerfeld units. -/
structure AdS3MixedFluxPulsatingCompositionalData where
  muK : AdS3MixedFluxMuKDefinitionData
  bohr : AdS3MixedFluxPulsatingBohrSommerfeldData
  pulsating : AdS3MixedFluxPulsatingData

/-- Compositional package for the mixed-flux small-`mu` pulsating spectrum:
combines the `mu`/`k` block, Bohr-Sommerfeld units, and the identifications
needed to recover the semiclassical spectrum law. -/
def AdS3MixedFluxPulsatingCompositionalPackage
    (data : AdS3MixedFluxPulsatingCompositionalData) : Prop :=
  AdS3MixedFluxMuKDefinitionPackage data.muK ∧
  AdS3MixedFluxPulsatingBohrSommerfeldPackage data.bohr ∧
  data.pulsating.k = data.muK.levelK ∧
  data.pulsating.mu = data.muK.mu ∧
  data.pulsating.n = (data.bohr.integral.excitationNumber : ScalingDimension) ∧
  (data.bohr.integral.excitationNumber : ScalingDimension) > 0 ∧
  data.pulsating.delta =
    -2 * data.pulsating.n + 2 * Real.sqrt (data.pulsating.n * data.pulsating.k) +
      data.pulsating.mu ^ (2 : ℕ) *
        (Real.sqrt (data.pulsating.n * data.pulsating.k) / 2 +
          (2 * data.pulsating.n * data.pulsating.k -
              3 * data.pulsating.n * Real.sqrt (data.pulsating.n * data.pulsating.k)) /
            (2 * (2 * Real.sqrt data.pulsating.n - Real.sqrt data.pulsating.k) ^ (2 : ℕ)))

/-- Reconstruct the mixed-flux small-`mu` pulsating spectrum package from the
compositional `mu`/`k` and Bohr-Sommerfeld units. -/
theorem ads3_mixed_flux_pulsating_package_from_compositional
    (data : AdS3MixedFluxPulsatingCompositionalData)
    (h_comp : AdS3MixedFluxPulsatingCompositionalPackage data) :
    AdS3MixedFluxPulsatingPackage data.pulsating := by
  rcases h_comp with ⟨h_mu_k, _, h_k, h_mu, h_n, h_n_pos, h_delta⟩
  rcases h_mu_k with ⟨h_g_pos, h_q5_pos, h_k5_pos, h_level_pos, _, h_mu_def⟩
  have h_mu_nonneg_muK : data.muK.mu ≥ 0 := by
    rw [h_mu_def]
    have h_num_pos : 0 < data.muK.stringCoupling * (data.muK.rrFluxQ5 : ℝ) := by
      exact mul_pos h_g_pos (Nat.cast_pos.mpr h_q5_pos)
    have h_den_pos : 0 < (data.muK.nsFluxK5 : ℝ) := Nat.cast_pos.mpr h_k5_pos
    exact le_of_lt (div_pos h_num_pos h_den_pos)
  have h_n_pos_pulsating : data.pulsating.n > 0 := by
    simpa [h_n] using h_n_pos
  have h_k_pos_pulsating : data.pulsating.k > 0 := by
    simpa [h_k] using h_level_pos
  have h_mu_nonneg_pulsating : data.pulsating.mu ≥ 0 := by
    simpa [h_mu] using h_mu_nonneg_muK
  exact ⟨h_n_pos_pulsating, h_k_pos_pulsating, h_mu_nonneg_pulsating, h_delta⟩

/-- Data for the mixed-flux pulsating-threshold relation in AdS3. -/
structure AdS3MixedFluxPulsatingThresholdData where
  excitationNumber : ScalingDimension
  levelK : ScalingDimension
  poleExcitationNumber : ScalingDimension
  muOrderTwoCorrectionDenominator : ScalingDimension
  shortStringScalingDimensionAtPole : ScalingDimension
  nsnsLongStringThresholdDimension : ScalingDimension

/-- Mixed-flux pulsating-threshold package:
the order-`mu^2` pulsating correction denominator vanishes at `n = k/4`,
and the `mu=0` short-string scaling dimension at that point matches the NSNS long-string
continuum threshold `Delta = k/2`. -/
def AdS3MixedFluxPulsatingThresholdPackage
    (data : AdS3MixedFluxPulsatingThresholdData) : Prop :=
  data.excitationNumber > 0 ∧
  data.levelK > 0 ∧
  data.poleExcitationNumber = data.levelK / 4 ∧
  data.muOrderTwoCorrectionDenominator =
    2 * Real.sqrt data.excitationNumber - Real.sqrt data.levelK ∧
  (data.excitationNumber = data.poleExcitationNumber →
    data.muOrderTwoCorrectionDenominator = 0) ∧
  data.shortStringScalingDimensionAtPole =
    -2 * data.poleExcitationNumber +
      2 * Real.sqrt (data.poleExcitationNumber * data.levelK) ∧
  data.nsnsLongStringThresholdDimension = data.levelK / 2 ∧
  data.shortStringScalingDimensionAtPole = data.nsnsLongStringThresholdDimension

/-- Source-claim discharge definition for mixed-flux pulsating-threshold package in AdS3. -/
def ads3_mixed_flux_pulsating_threshold_package_via_source_claim
    (data : AdS3MixedFluxPulsatingThresholdData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS3MixedFluxPulsatingThresholdPole
      (AdS3MixedFluxPulsatingThresholdPackage data)) :
    AdS3MixedFluxPulsatingThresholdPackage data :=
  h_source.discharge

/-- RR-deformation SFT recursion data in mixed-flux AdS3xS3xM4 backgrounds. -/
structure AdS3MixedFluxSftRrDeformationData where
  mu : ScalingDimension
  levelK : ScalingDimension
  firstOrderRrVertex : SourceClaim
  projectedTwoStringBracketVanishesAtFiniteK : SourceClaim
  secondOrderFieldSetToZero : SourceClaim
  secondOrderCorrectionUsesSiegelResolvent : SourceClaim
  secondOrderEquationCoefficient : ScalingDimension
  largeKNormalizationMatching : SourceClaim

/-- Mixed-flux RR-deformation SFT package:
`Q_B W^(2) = -(1/2) P^+[W^(1)⊗W^(1)]`, finite-`k` vanishing of projected
two-string bracket, and resulting order-`mu^2` Siegel-resolvent correction. -/
def AdS3MixedFluxSftRrDeformationPackage
    (data : AdS3MixedFluxSftRrDeformationData) : Prop :=
  data.mu >= 0 ∧
  data.levelK > 0 ∧
  data.firstOrderRrVertex ∧
  data.projectedTwoStringBracketVanishesAtFiniteK ∧
  data.secondOrderFieldSetToZero ∧
  data.secondOrderCorrectionUsesSiegelResolvent ∧
  data.secondOrderEquationCoefficient = (-(1 / 2 : ℝ)) ∧
  data.largeKNormalizationMatching

/-- Source-claim discharge definition for mixed-flux RR-deformation SFT package. -/
def ads3_mixed_flux_sft_rr_deformation_package_via_source_claim
    (data : AdS3MixedFluxSftRrDeformationData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS3MixedFluxSftRrDeformation
      (AdS3MixedFluxSftRrDeformationPackage data)) :
    AdS3MixedFluxSftRrDeformationPackage data :=
  h_source.discharge

/-- RR-deformation mass-shift data from four-string amplitudes in mixed-flux AdS3. -/
structure AdS3MixedFluxMassShiftFromFourPointData where
  mu : ScalingDimension
  alphaPrime : StringSlope
  scalingDimensionMu : ScalingDimension
  scalingDimensionZero : ScalingDimension
  massSquaredShift : MassSquaredScale
  fourPointAmplitude : ScalingDimension
  noZeroWeightInWOneBracket : SourceClaim
  noZeroWeightInNestedBracket : SourceClaim
/-- RR-deformation mass-shift package:
`Delta(mu) = Delta(0) - (alpha'/2) delta m^2` and
`delta m^2|_{mu^2} = mu^2 A_(0,4) / alpha'`, with no-zero-weight intermediate
states in the relevant nested brackets. -/
def AdS3MixedFluxMassShiftFromFourPointPackage
    (data : AdS3MixedFluxMassShiftFromFourPointData) : Prop :=
  data.mu >= 0 ∧
  data.alphaPrime > 0 ∧
  data.noZeroWeightInWOneBracket ∧
  data.noZeroWeightInNestedBracket ∧
  data.scalingDimensionMu =
    data.scalingDimensionZero - ((data.alphaPrime * data.massSquaredShift).value / 2) ∧
  data.massSquaredShift.value =
    data.mu ^ (2 : Nat) * data.fourPointAmplitude / data.alphaPrime.value

/-- Source-claim discharge definition for mixed-flux RR-deformation mass-shift package from four-point amplitudes. -/
def ads3_mixed_flux_mass_shift_from_four_point_package_via_source_claim
    (data : AdS3MixedFluxMassShiftFromFourPointData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS3MixedFluxMassShiftFromFourPoint
      (AdS3MixedFluxMassShiftFromFourPointPackage data)) :
    AdS3MixedFluxMassShiftFromFourPointPackage data :=
  h_source.discharge

/-- Data for consistency between semiclassical pulsating shifts and RR
four-point mass-shift relations in mixed-flux AdS3. -/
structure AdS3MixedFluxPulsatingMassShiftConsistencyData where
  pulsating : AdS3MixedFluxPulsatingData
  massShift : AdS3MixedFluxMassShiftFromFourPointData

/-- Consistency package linking semiclassical pulsating and RR mass-shift
descriptions:
`Delta(mu)` is identified across both lanes, the `mu=0` baseline is matched to
the semiclassical NSNS term, and the induced `delta m^2` is written in terms of
`Delta(mu)-Delta(0)`. -/
def AdS3MixedFluxPulsatingMassShiftConsistencyPackage
    (data : AdS3MixedFluxPulsatingMassShiftConsistencyData) : Prop :=
  AdS3MixedFluxPulsatingPackage data.pulsating ∧
  AdS3MixedFluxMassShiftFromFourPointPackage data.massShift ∧
  data.pulsating.mu = data.massShift.mu ∧
  data.pulsating.delta = data.massShift.scalingDimensionMu ∧
  data.massShift.scalingDimensionZero =
    -2 * data.pulsating.n + 2 * Real.sqrt (data.pulsating.n * data.pulsating.k) ∧
  data.massShift.massSquaredShift.value =
    -(2 / data.massShift.alphaPrime.value) *
      (data.pulsating.delta - data.massShift.scalingDimensionZero)

/-- Construct pulsating/mass-shift consistency from the two base packages plus
identification hypotheses. -/
theorem ads3_mixed_flux_pulsating_mass_shift_consistency_from_packages
    (data : AdS3MixedFluxPulsatingMassShiftConsistencyData)
    (h_pulsating : AdS3MixedFluxPulsatingPackage data.pulsating)
    (h_massShift : AdS3MixedFluxMassShiftFromFourPointPackage data.massShift)
    (h_mu : data.pulsating.mu = data.massShift.mu)
    (h_delta : data.pulsating.delta = data.massShift.scalingDimensionMu)
    (h_delta_zero :
      data.massShift.scalingDimensionZero =
        -2 * data.pulsating.n + 2 * Real.sqrt (data.pulsating.n * data.pulsating.k)) :
    AdS3MixedFluxPulsatingMassShiftConsistencyPackage data := by
  have h_mass_pkg : AdS3MixedFluxMassShiftFromFourPointPackage data.massShift := h_massShift
  rcases h_massShift with ⟨_, h_alpha_pos, _, _, h_dim_relation, _⟩
  have h_dim_delta :
      data.pulsating.delta =
        data.massShift.scalingDimensionZero -
          ((data.massShift.alphaPrime * data.massShift.massSquaredShift).value / 2) := by
    simpa [h_delta] using h_dim_relation
  have h_mul :
      ((data.massShift.alphaPrime * data.massShift.massSquaredShift).value / 2) =
        data.massShift.scalingDimensionZero - data.pulsating.delta := by
    linarith [h_dim_delta]
  have h_mul2 :
      data.massShift.alphaPrime.value * data.massShift.massSquaredShift.value =
        2 * (data.massShift.scalingDimensionZero - data.pulsating.delta) := by
    have h_mul_val :
        data.massShift.alphaPrime.value * data.massShift.massSquaredShift.value / 2 =
          data.massShift.scalingDimensionZero - data.pulsating.delta := by
      simpa using h_mul
    nlinarith [h_mul_val]
  have h_alpha_pos_real : 0 < data.massShift.alphaPrime.value := by
    change (0 : StringSlope).value < data.massShift.alphaPrime.value at h_alpha_pos
    simpa using h_alpha_pos
  have h_alpha_ne : data.massShift.alphaPrime.value ≠ 0 := ne_of_gt h_alpha_pos_real
  have h_mass_formula_pos :
      data.massShift.massSquaredShift.value =
        (2 / data.massShift.alphaPrime.value) *
          (data.massShift.scalingDimensionZero - data.pulsating.delta) := by
    field_simp [h_alpha_ne]
    simpa [mul_comm] using h_mul2
  have h_mass_formula :
      data.massShift.massSquaredShift.value =
        -(2 / data.massShift.alphaPrime.value) *
          (data.pulsating.delta - data.massShift.scalingDimensionZero) := by
    calc
      data.massShift.massSquaredShift.value =
          (2 / data.massShift.alphaPrime.value) *
            (data.massShift.scalingDimensionZero - data.pulsating.delta) := h_mass_formula_pos
      _ = -(2 / data.massShift.alphaPrime.value) *
            (data.pulsating.delta - data.massShift.scalingDimensionZero) := by ring
  have h_mass_formula_pack :
      data.massShift.massSquaredShift.value =
        -(2 / data.massShift.alphaPrime.value) *
          (data.pulsating.delta - data.massShift.scalingDimensionZero) := h_mass_formula
  exact ⟨h_pulsating, h_mass_pkg, h_mu, h_delta, h_delta_zero, h_mass_formula_pack⟩

/-- Finite-`k` WZW four-point-reduction data for mixed-flux AdS3 RR-deformation shifts. -/
structure AdS3MixedFluxFiniteKWzwFourPointReductionData where
  levelK : ScalingDimension
  mu : ScalingDimension
  slBosonicLevel : ScalingDimension
  suBosonicLevel : ScalingDimension
  usesSlFundamentalPair : SourceClaim
  usesSuFundamentalPair : SourceClaim
  usesSlGenericPair : SourceClaim
  usesSuGenericPair : SourceClaim
  reductionToSlFourPointFunctions : SourceClaim
  reductionToSuFourPointFunctions : SourceClaim
  largeKFiniteNOverKAgreementWithSemiclassical : SourceClaim
/-- Finite-`k` mixed-flux WZW reduction package:
the RR-deformation mass-shift equation reduces to bosonic
`SL(2)_{k+2}`/`SU(2)_{k-2}` four-point functions involving a pair of
fundamental primaries and a pair of generic primaries, with large-`k`
(`n/k` fixed) agreement with semiclassical pulsating-string shifts. -/
def AdS3MixedFluxFiniteKWzwFourPointReductionPackage
    (data : AdS3MixedFluxFiniteKWzwFourPointReductionData) : Prop :=
  data.levelK > 2 ∧
  data.mu >= 0 ∧
  data.slBosonicLevel = data.levelK + 2 ∧
  data.suBosonicLevel = data.levelK - 2 ∧
  data.usesSlFundamentalPair ∧
  data.usesSuFundamentalPair ∧
  data.usesSlGenericPair ∧
  data.usesSuGenericPair ∧
  data.reductionToSlFourPointFunctions ∧
  data.reductionToSuFourPointFunctions ∧
  data.largeKFiniteNOverKAgreementWithSemiclassical

/-- Source-claim discharge definition for finite-`k` WZW four-point-reduction package for mixed-flux AdS3. -/
def ads3_mixed_flux_finite_k_wzw_four_point_reduction_package_via_source_claim
    (data : AdS3MixedFluxFiniteKWzwFourPointReductionData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS3MixedFluxFiniteKWzwFourPointReduction
      (AdS3MixedFluxFiniteKWzwFourPointReductionPackage data)) :
    AdS3MixedFluxFiniteKWzwFourPointReductionPackage data :=
  h_source.discharge

/-- Finite-`k` WZW OPE-constant normalization data for mixed-flux AdS3 RR deformation. -/
structure AdS3MixedFluxWzwOpeStructureConstantData where
  levelK : ScalingDimension
  cSuHalfHalfOne : OPECoefficient
  cSlMinusHalfMinusHalfMinusOne : OPECoefficient
  suIdentityOpeCoefficient : OPECoefficient
  slIdentityOpeCoefficient : OPECoefficient
  cSuLargeKAsymptoticValue : OPECoefficient
  cSlLargeKAsymptoticValue : OPECoefficient

/-- Finite-`k` WZW OPE-constant package:
identity coefficients normalized to `1`,
`C^sl_{-1/2,-1/2,-1} = (4/3)/C^su_{1/2,1/2,1}`,
and shared large-`k` asymptotic value `2/sqrt(3)`. -/
def AdS3MixedFluxWzwOpeStructureConstantPackage
    (data : AdS3MixedFluxWzwOpeStructureConstantData) : Prop :=
  data.levelK > 3 ∧
  data.suIdentityOpeCoefficient = 1 ∧
  data.slIdentityOpeCoefficient = 1 ∧
  data.cSuHalfHalfOne > 0 ∧
  data.cSlMinusHalfMinusHalfMinusOne > 0 ∧
  data.cSlMinusHalfMinusHalfMinusOne = (4 / 3 : ℝ) / data.cSuHalfHalfOne ∧
  data.cSuLargeKAsymptoticValue = 2 / Real.sqrt 3 ∧
  data.cSlLargeKAsymptoticValue = 2 / Real.sqrt 3

/-- Source-claim discharge definition for finite-`k` WZW OPE-constant package for mixed-flux AdS3 RR deformation. -/
def ads3_mixed_flux_wzw_ope_structure_constant_package_via_source_claim
    (data : AdS3MixedFluxWzwOpeStructureConstantData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS3MixedFluxWzwOpeStructureConstants
      (AdS3MixedFluxWzwOpeStructureConstantPackage data)) :
    AdS3MixedFluxWzwOpeStructureConstantPackage data :=
  h_source.discharge

/-- Data for the explicit mixed-flux RR-deformation two-string bracket `[W^(1) ⊗ W^(1)]`. -/
structure AdS3MixedFluxRrTwoStringBracketData where
  levelK : ScalingDimension
  mu : ScalingDimension
  z0Abs : ℝ
  normalizationN1 : ℝ
  overallCoefficient : OPECoefficient
  cSlMinusHalfMinusHalfMinusOne : OPECoefficient
  cSuHalfHalfOne : OPECoefficient
  slPower : ScalingDimension
  suPower : ScalingDimension
  slRelativeSign : ℤ
  suRelativeSign : ℤ
  projectedZeroWeightVanishesAtFiniteK : SourceClaim
/-- Mixed-flux RR-deformation two-string-bracket package:
`[W^(1) ⊗ W^(1)]` splits into `SL(2)` and `SU(2)` adjoint channels with
opposite `|2 z0|^{±4/k}` scaling powers and vanishing projected zero-weight
component at finite `k`. -/
def AdS3MixedFluxRrTwoStringBracketPackage
    (data : AdS3MixedFluxRrTwoStringBracketData) : Prop :=
  data.levelK > 0 ∧
  data.mu >= 0 ∧
  data.z0Abs > 0 ∧
  data.normalizationN1 > 0 ∧
  data.cSlMinusHalfMinusHalfMinusOne > 0 ∧
  data.cSuHalfHalfOne > 0 ∧
  data.overallCoefficient = -16 * data.normalizationN1 ^ (2 : Nat) ∧
  data.slPower = -(4 / data.levelK) ∧
  data.suPower = 4 / data.levelK ∧
  data.suPower = -data.slPower ∧
  data.slRelativeSign = -1 ∧
  data.suRelativeSign = 1 ∧
  data.projectedZeroWeightVanishesAtFiniteK

/-- Source-claim discharge definition for mixed-flux RR-deformation two-string-bracket package. -/
def ads3_mixed_flux_rr_two_string_bracket_package_via_source_claim
    (data : AdS3MixedFluxRrTwoStringBracketData)
    (h_source : StringSourceClaim
      AssumptionId.stringAdS3MixedFluxRrTwoStringBracketStructure
      (AdS3MixedFluxRrTwoStringBracketPackage data)) :
    AdS3MixedFluxRrTwoStringBracketPackage data :=
  h_source.discharge

/-- Data for compositional reconstruction of the mixed-flux RR-deformation SFT
second-order block from explicit two-string-bracket data. -/
structure AdS3MixedFluxSftRrSecondOrderCompositionalData where
  bracket : AdS3MixedFluxRrTwoStringBracketData
  sft : AdS3MixedFluxSftRrDeformationData

/-- Compositional package for mixed-flux RR-deformation SFT second-order data:
the finite-`k` vanishing projected two-string bracket is tied to the SFT
second-order block (`W^(2)=0` / Siegel-resolvent correction) with aligned
`mu` and `k`. -/
def AdS3MixedFluxSftRrSecondOrderCompositionalPackage
    (data : AdS3MixedFluxSftRrSecondOrderCompositionalData) : Prop :=
  AdS3MixedFluxRrTwoStringBracketPackage data.bracket ∧
  data.sft.levelK = data.bracket.levelK ∧
  data.sft.mu = data.bracket.mu ∧
  data.sft.projectedTwoStringBracketVanishesAtFiniteK =
    data.bracket.projectedZeroWeightVanishesAtFiniteK ∧
  data.sft.firstOrderRrVertex ∧
  data.sft.secondOrderFieldSetToZero ∧
  data.sft.secondOrderCorrectionUsesSiegelResolvent ∧
  data.sft.secondOrderEquationCoefficient = (-(1 / 2 : ℝ)) ∧
  data.sft.largeKNormalizationMatching

/-- Reconstruct the mixed-flux RR-deformation SFT package from the compositional
second-order bracket block. -/
theorem ads3_mixed_flux_sft_rr_deformation_from_second_order_compositional
    (data : AdS3MixedFluxSftRrSecondOrderCompositionalData)
    (h_comp : AdS3MixedFluxSftRrSecondOrderCompositionalPackage data) :
    AdS3MixedFluxSftRrDeformationPackage data.sft := by
  rcases h_comp with ⟨h_bracket, h_k, h_mu, h_proj_id, h_first, h_second_zero,
    h_siegel, h_coeff, h_largek⟩
  rcases h_bracket with ⟨h_k_pos_br, h_mu_nonneg_br, _, _, _, _, _, _, _, _, _, _, h_proj_br⟩
  have h_k_pos : data.sft.levelK > 0 := by
    simpa [h_k] using h_k_pos_br
  have h_mu_nonneg : data.sft.mu >= 0 := by
    simpa [h_mu] using h_mu_nonneg_br
  have h_proj : data.sft.projectedTwoStringBracketVanishesAtFiniteK := by
    simpa [h_proj_id] using h_proj_br
  exact ⟨h_mu_nonneg, h_k_pos, h_first, h_proj, h_second_zero, h_siegel, h_coeff, h_largek⟩

/-- Data for compositional reconstruction of the mixed-flux RR-spectrum
correction from SFT recursion, RR two-string bracket, finite-`k` WZW reduction,
and OPE-constant units. -/
structure AdS3MixedFluxRrSpectrumCorrectionCompositionalData where
  sft : AdS3MixedFluxSftRrDeformationData
  bracket : AdS3MixedFluxRrTwoStringBracketData
  reduction : AdS3MixedFluxFiniteKWzwFourPointReductionData
  ope : AdS3MixedFluxWzwOpeStructureConstantData
  massShift : AdS3MixedFluxMassShiftFromFourPointData

/-- Compositional package for mixed-flux RR-spectrum correction:
combines SFT recursion, explicit two-string bracket structure, finite-`k`
WZW reduction, and OPE constants with the identifications needed to recover
the four-point mass-shift relation. -/
def AdS3MixedFluxRrSpectrumCorrectionCompositionalPackage
    (data : AdS3MixedFluxRrSpectrumCorrectionCompositionalData) : Prop :=
  AdS3MixedFluxSftRrDeformationPackage data.sft ∧
  AdS3MixedFluxRrTwoStringBracketPackage data.bracket ∧
  AdS3MixedFluxFiniteKWzwFourPointReductionPackage data.reduction ∧
  AdS3MixedFluxWzwOpeStructureConstantPackage data.ope ∧
  data.massShift.mu = data.sft.mu ∧
  data.sft.mu = data.bracket.mu ∧
  data.sft.mu = data.reduction.mu ∧
  data.sft.levelK = data.bracket.levelK ∧
  data.sft.levelK = data.reduction.levelK ∧
  data.sft.levelK = data.ope.levelK ∧
  data.bracket.cSlMinusHalfMinusHalfMinusOne = data.ope.cSlMinusHalfMinusHalfMinusOne ∧
  data.bracket.cSuHalfHalfOne = data.ope.cSuHalfHalfOne ∧
  data.massShift.noZeroWeightInWOneBracket =
    data.bracket.projectedZeroWeightVanishesAtFiniteK ∧
  data.massShift.noZeroWeightInNestedBracket =
    data.sft.projectedTwoStringBracketVanishesAtFiniteK ∧
  data.massShift.alphaPrime > 0 ∧
  data.massShift.scalingDimensionMu =
    data.massShift.scalingDimensionZero -
      ((data.massShift.alphaPrime * data.massShift.massSquaredShift).value / 2) ∧
  data.massShift.massSquaredShift.value =
    data.massShift.mu ^ (2 : Nat) * data.massShift.fourPointAmplitude / data.massShift.alphaPrime.value

/-- Reconstruct the mixed-flux RR-deformation four-point mass-shift package
from the compositional SFT/bracket/reduction/OPE units. -/
theorem ads3_mixed_flux_mass_shift_from_compositional
    (data : AdS3MixedFluxRrSpectrumCorrectionCompositionalData)
    (h_comp : AdS3MixedFluxRrSpectrumCorrectionCompositionalPackage data) :
    AdS3MixedFluxMassShiftFromFourPointPackage data.massShift := by
  rcases h_comp with ⟨h_sft, h_bracket, _, _, h_mu_mass, _, _, _, _, _, _, _,
    h_nozero_one, h_nozero_nested, h_alpha, h_delta, h_dm2⟩
  rcases h_sft with ⟨h_mu_nonneg_sft, _, _, h_proj_sft, _, _, _, _⟩
  rcases h_bracket with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h_proj_bracket⟩
  have h_mu_nonneg_mass : data.massShift.mu >= 0 := by
    simpa [h_mu_mass] using h_mu_nonneg_sft
  have h_nozero_one_true : data.massShift.noZeroWeightInWOneBracket := by
    simpa [h_nozero_one] using h_proj_bracket
  have h_nozero_nested_true : data.massShift.noZeroWeightInNestedBracket := by
    simpa [h_nozero_nested] using h_proj_sft
  exact ⟨h_mu_nonneg_mass, h_alpha, h_nozero_one_true, h_nozero_nested_true, h_delta, h_dm2⟩

/-- Data for reconstructing mixed-flux RR-spectrum correction from the
second-order RR-SFT compositional block plus finite-`k` WZW and OPE units. -/
structure AdS3MixedFluxRrSpectrumFromSecondOrderData where
  secondOrder : AdS3MixedFluxSftRrSecondOrderCompositionalData
  reduction : AdS3MixedFluxFiniteKWzwFourPointReductionData
  ope : AdS3MixedFluxWzwOpeStructureConstantData
  massShift : AdS3MixedFluxMassShiftFromFourPointData

/-- Package for mixed-flux RR-spectrum correction sourced from second-order
RR-SFT compositional data. -/
def AdS3MixedFluxRrSpectrumFromSecondOrderPackage
    (data : AdS3MixedFluxRrSpectrumFromSecondOrderData) : Prop :=
  AdS3MixedFluxSftRrSecondOrderCompositionalPackage data.secondOrder ∧
  AdS3MixedFluxFiniteKWzwFourPointReductionPackage data.reduction ∧
  AdS3MixedFluxWzwOpeStructureConstantPackage data.ope ∧
  data.massShift.mu = data.secondOrder.sft.mu ∧
  data.secondOrder.sft.mu = data.reduction.mu ∧
  data.secondOrder.sft.levelK = data.reduction.levelK ∧
  data.secondOrder.sft.levelK = data.ope.levelK ∧
  data.secondOrder.bracket.cSlMinusHalfMinusHalfMinusOne = data.ope.cSlMinusHalfMinusHalfMinusOne ∧
  data.secondOrder.bracket.cSuHalfHalfOne = data.ope.cSuHalfHalfOne ∧
  data.massShift.noZeroWeightInWOneBracket =
    data.secondOrder.bracket.projectedZeroWeightVanishesAtFiniteK ∧
  data.massShift.noZeroWeightInNestedBracket =
    data.secondOrder.sft.projectedTwoStringBracketVanishesAtFiniteK ∧
  data.massShift.alphaPrime > 0 ∧
  data.massShift.scalingDimensionMu =
    data.massShift.scalingDimensionZero -
      ((data.massShift.alphaPrime * data.massShift.massSquaredShift).value / 2) ∧
  data.massShift.massSquaredShift.value =
    data.massShift.mu ^ (2 : Nat) * data.massShift.fourPointAmplitude / data.massShift.alphaPrime.value

/-- Reconstruct mixed-flux RR-deformation four-point mass-shift data from the
second-order RR-SFT compositional block. -/
theorem ads3_mixed_flux_mass_shift_from_second_order_compositional
    (data : AdS3MixedFluxRrSpectrumFromSecondOrderData)
    (h_pkg : AdS3MixedFluxRrSpectrumFromSecondOrderPackage data) :
    AdS3MixedFluxMassShiftFromFourPointPackage data.massShift := by
  rcases h_pkg with
    ⟨h_second, _, _, h_mu_mass, _, _, _, _, _, h_nozero_one, h_nozero_nested, h_alpha, h_delta, h_dm2⟩
  have h_sft :
      AdS3MixedFluxSftRrDeformationPackage data.secondOrder.sft :=
    ads3_mixed_flux_sft_rr_deformation_from_second_order_compositional data.secondOrder h_second
  rcases h_second with ⟨h_bracket, _, _, _, _, _, _, _, _⟩
  rcases h_sft with ⟨h_mu_nonneg_sft, _, _, h_proj_sft, _, _, _, _⟩
  rcases h_bracket with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h_proj_bracket⟩
  have h_mu_nonneg_mass : data.massShift.mu >= 0 := by
    simpa [h_mu_mass] using h_mu_nonneg_sft
  have h_nozero_one_true : data.massShift.noZeroWeightInWOneBracket := by
    simpa [h_nozero_one] using h_proj_bracket
  have h_nozero_nested_true : data.massShift.noZeroWeightInNestedBracket := by
    simpa [h_nozero_nested] using h_proj_sft
  exact ⟨h_mu_nonneg_mass, h_alpha, h_nozero_one_true, h_nozero_nested_true, h_delta, h_dm2⟩

/-- Convert the second-order-sourced RR-spectrum package into the generic
RR-spectrum compositional package. -/
theorem ads3_mixed_flux_rr_spectrum_compositional_from_second_order
    (data : AdS3MixedFluxRrSpectrumFromSecondOrderData)
    (h_pkg : AdS3MixedFluxRrSpectrumFromSecondOrderPackage data) :
    AdS3MixedFluxRrSpectrumCorrectionCompositionalPackage
      { sft := data.secondOrder.sft
        bracket := data.secondOrder.bracket
        reduction := data.reduction
        ope := data.ope
        massShift := data.massShift } := by
  rcases h_pkg with
    ⟨h_second, h_reduction, h_ope, h_mu_mass, h_mu_reduction, h_k_reduction, h_k_ope,
      h_c_sl, h_c_su, h_nozero_one, h_nozero_nested, h_alpha, h_delta, h_dm2⟩
  have h_sft : AdS3MixedFluxSftRrDeformationPackage data.secondOrder.sft :=
    ads3_mixed_flux_sft_rr_deformation_from_second_order_compositional data.secondOrder h_second
  rcases h_second with ⟨h_bracket, h_k_bracket, h_mu_bracket, _, _, _, _, _, _⟩
  exact ⟨h_sft, h_bracket, h_reduction, h_ope, h_mu_mass, h_mu_bracket, h_mu_reduction,
    h_k_bracket, h_k_reduction, h_k_ope, h_c_sl, h_c_su, h_nozero_one, h_nozero_nested,
    h_alpha, h_delta, h_dm2⟩

/-- Data for end-to-end matching of semiclassical pulsating shifts with quantum
RR four-point mass-shift corrections in mixed-flux AdS3. -/
structure AdS3MixedFluxSemiclassicalQuantumMatchData where
  pulsatingCompositional : AdS3MixedFluxPulsatingCompositionalData
  rrCompositional : AdS3MixedFluxRrSpectrumCorrectionCompositionalData
  consistency : AdS3MixedFluxPulsatingMassShiftConsistencyData

/-- End-to-end match package:
semiclassical pulsating compositional data and quantum RR-spectrum
compositional data are assembled and identified on shared `mu` and `Delta`
observables, with NSNS baseline relation specified. -/
def AdS3MixedFluxSemiclassicalQuantumMatchPackage
    (data : AdS3MixedFluxSemiclassicalQuantumMatchData) : Prop :=
  AdS3MixedFluxPulsatingCompositionalPackage data.pulsatingCompositional ∧
  AdS3MixedFluxRrSpectrumCorrectionCompositionalPackage data.rrCompositional ∧
  data.consistency.pulsating = data.pulsatingCompositional.pulsating ∧
  data.consistency.massShift = data.rrCompositional.massShift ∧
  data.consistency.pulsating.mu = data.consistency.massShift.mu ∧
  data.consistency.pulsating.delta = data.consistency.massShift.scalingDimensionMu ∧
  data.consistency.massShift.scalingDimensionZero =
    -2 * data.consistency.pulsating.n +
      2 * Real.sqrt (data.consistency.pulsating.n * data.consistency.pulsating.k)

/-- Build the pulsating/mass-shift consistency package from end-to-end
semiclassical+quantum compositional match data. -/
theorem ads3_mixed_flux_semiclassical_quantum_match_consistency_from_compositional
    (data : AdS3MixedFluxSemiclassicalQuantumMatchData)
    (h_match : AdS3MixedFluxSemiclassicalQuantumMatchPackage data) :
    AdS3MixedFluxPulsatingMassShiftConsistencyPackage data.consistency := by
  rcases h_match with ⟨h_puls_comp, h_rr_comp, h_puls_eq, h_mass_eq, h_mu, h_delta, h_delta_zero⟩
  have h_puls_base :
      AdS3MixedFluxPulsatingPackage data.pulsatingCompositional.pulsating :=
    ads3_mixed_flux_pulsating_package_from_compositional data.pulsatingCompositional h_puls_comp
  have h_mass_base :
      AdS3MixedFluxMassShiftFromFourPointPackage data.rrCompositional.massShift :=
    ads3_mixed_flux_mass_shift_from_compositional data.rrCompositional h_rr_comp
  have h_puls :
      AdS3MixedFluxPulsatingPackage data.consistency.pulsating := by
    simpa [h_puls_eq] using h_puls_base
  have h_mass :
      AdS3MixedFluxMassShiftFromFourPointPackage data.consistency.massShift := by
    simpa [h_mass_eq] using h_mass_base
  exact ads3_mixed_flux_pulsating_mass_shift_consistency_from_packages
    data.consistency h_puls h_mass h_mu h_delta h_delta_zero

/-- Data for end-to-end matching of semiclassical pulsating shifts with quantum
RR four-point mass-shift corrections, using the second-order RR-SFT-derived
spectrum package. -/
structure AdS3MixedFluxSemiclassicalQuantumMatchFromSecondOrderData where
  pulsatingCompositional : AdS3MixedFluxPulsatingCompositionalData
  rrFromSecondOrder : AdS3MixedFluxRrSpectrumFromSecondOrderData
  consistency : AdS3MixedFluxPulsatingMassShiftConsistencyData

/-- End-to-end match package sourced from second-order RR-SFT data:
semiclassical pulsating compositional data and RR-spectrum-from-second-order
data are assembled and identified on shared `mu` and `Delta` observables, with
NSNS baseline relation specified. -/
def AdS3MixedFluxSemiclassicalQuantumMatchFromSecondOrderPackage
    (data : AdS3MixedFluxSemiclassicalQuantumMatchFromSecondOrderData) : Prop :=
  AdS3MixedFluxPulsatingCompositionalPackage data.pulsatingCompositional ∧
  AdS3MixedFluxRrSpectrumFromSecondOrderPackage data.rrFromSecondOrder ∧
  data.consistency.pulsating = data.pulsatingCompositional.pulsating ∧
  data.consistency.massShift = data.rrFromSecondOrder.massShift ∧
  data.consistency.pulsating.mu = data.consistency.massShift.mu ∧
  data.consistency.pulsating.delta = data.consistency.massShift.scalingDimensionMu ∧
  data.consistency.massShift.scalingDimensionZero =
    -2 * data.consistency.pulsating.n +
      2 * Real.sqrt (data.consistency.pulsating.n * data.consistency.pulsating.k)

/-- Convert end-to-end mixed-flux semiclassical/quantum match data sourced
from second-order RR-SFT blocks into the generic compositional match package. -/
theorem ads3_mixed_flux_semiclassical_quantum_match_compositional_from_second_order
    (data : AdS3MixedFluxSemiclassicalQuantumMatchFromSecondOrderData)
    (h_match : AdS3MixedFluxSemiclassicalQuantumMatchFromSecondOrderPackage data) :
    AdS3MixedFluxSemiclassicalQuantumMatchPackage
      { pulsatingCompositional := data.pulsatingCompositional
        rrCompositional :=
          { sft := data.rrFromSecondOrder.secondOrder.sft
            bracket := data.rrFromSecondOrder.secondOrder.bracket
            reduction := data.rrFromSecondOrder.reduction
            ope := data.rrFromSecondOrder.ope
            massShift := data.rrFromSecondOrder.massShift }
        consistency := data.consistency } := by
  rcases h_match with
    ⟨h_puls_comp, h_rr_second, h_puls_eq, h_mass_eq, h_mu, h_delta, h_delta_zero⟩
  have h_rr_comp :
      AdS3MixedFluxRrSpectrumCorrectionCompositionalPackage
        { sft := data.rrFromSecondOrder.secondOrder.sft
          bracket := data.rrFromSecondOrder.secondOrder.bracket
          reduction := data.rrFromSecondOrder.reduction
          ope := data.rrFromSecondOrder.ope
          massShift := data.rrFromSecondOrder.massShift } :=
    ads3_mixed_flux_rr_spectrum_compositional_from_second_order
      data.rrFromSecondOrder h_rr_second
  exact ⟨h_puls_comp, h_rr_comp, h_puls_eq, h_mass_eq, h_mu, h_delta, h_delta_zero⟩

/-- Build the pulsating/mass-shift consistency package from end-to-end
semiclassical+quantum match data sourced from second-order RR-SFT units. -/
theorem ads3_mixed_flux_semiclassical_quantum_match_consistency_from_second_order
    (data : AdS3MixedFluxSemiclassicalQuantumMatchFromSecondOrderData)
    (h_match : AdS3MixedFluxSemiclassicalQuantumMatchFromSecondOrderPackage data) :
    AdS3MixedFluxPulsatingMassShiftConsistencyPackage data.consistency := by
  rcases h_match with
    ⟨h_puls_comp, h_rr_second, h_puls_eq, h_mass_eq, h_mu, h_delta, h_delta_zero⟩
  have h_puls_base :
      AdS3MixedFluxPulsatingPackage data.pulsatingCompositional.pulsating :=
    ads3_mixed_flux_pulsating_package_from_compositional data.pulsatingCompositional h_puls_comp
  have h_mass_base :
      AdS3MixedFluxMassShiftFromFourPointPackage data.rrFromSecondOrder.massShift :=
    ads3_mixed_flux_mass_shift_from_second_order_compositional data.rrFromSecondOrder h_rr_second
  have h_puls :
      AdS3MixedFluxPulsatingPackage data.consistency.pulsating := by
    simpa [h_puls_eq] using h_puls_base
  have h_mass :
      AdS3MixedFluxMassShiftFromFourPointPackage data.consistency.massShift := by
    simpa [h_mass_eq] using h_mass_base
  exact ads3_mixed_flux_pulsating_mass_shift_consistency_from_packages
    data.consistency h_puls h_mass h_mu h_delta h_delta_zero

end PhysicsLogic.StringTheory
