import PhysicsLogic.StringTheory.SourceClaims
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace PhysicsLogic.StringTheory

set_option autoImplicit false

/-- Spin-structure parity on the reduced worldsheet. -/
inductive WorldsheetSpinParity
  | even
  | odd
  deriving DecidableEq, Repr

/-- Superstring supermoduli gauge-fixing data.
`action` is a configuration-space functional (not a single number). -/
structure SupermoduliGaugeFixingData where
  Configuration : Type
  action : Configuration → ComplexActionValue
  pathIntegralWeight : Configuration → ComplexAmplitude
  genus : ℕ
  nsPunctures : ℕ
  evenModuliRealDim : ℤ
  oddModuliRealDim : ℤ
  fpSuperJacobian : ComplexAmplitude
  reducedCorrelator : ComplexAmplitude
  connectedAmplitude : ComplexAmplitude

/-- Supermoduli gauge-fixing package:
oscillatory weight `exp(i S)`, real supermoduli dimensions, and FP-reduced amplitude. -/
def SupermoduliGaugeFixingPackage (data : SupermoduliGaugeFixingData) : Prop :=
  (∀ Φ : data.Configuration,
      data.pathIntegralWeight Φ = Complex.exp (Complex.I * data.action Φ)) ∧
  data.evenModuliRealDim = 6 * (data.genus : ℤ) - 6 + 2 * (data.nsPunctures : ℤ) ∧
  data.oddModuliRealDim = 4 * (data.genus : ℤ) - 4 + 2 * (data.nsPunctures : ℤ) ∧
  data.connectedAmplitude = data.fpSuperJacobian * data.reducedCorrelator

/-- Source-claim discharge definition for supermoduli gauge-fixing/FP package from Section 7.1. -/
def supermoduli_gauge_fixing_package_via_source_claim
    (data : SupermoduliGaugeFixingData)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperPerturbativeGaugeFixingSupermoduli
      (SupermoduliGaugeFixingPackage data)) :
    SupermoduliGaugeFixingPackage data :=
  h_source.discharge

/-- Coordinate-change data for the super Riemann-surface formulation. -/
structure SuperRiemannSurfaceTransitionData where
  distributionEvenRank : ℕ
  distributionOddRank : ℕ
  spinParity : WorldsheetSpinParity
  nonIntegrabilityBracketGeneratesEvenTangent : SourceClaim
  preservesSuperconformalDistribution : SourceClaim
  worldsheetDiffeomorphismInvariant : SourceClaim
  worldsheetReparameterizationInvariant : SourceClaim
  splitModelTransitionCompatible : SourceClaim
/-- SRS transition package:
superconformal distribution and worldsheet gauge symmetries are preserved. -/
def SuperRiemannSurfaceTransitionPackage
    (data : SuperRiemannSurfaceTransitionData) : Prop :=
  data.distributionEvenRank = 0 ∧
  data.distributionOddRank = 1 ∧
  data.nonIntegrabilityBracketGeneratesEvenTangent ∧
  data.preservesSuperconformalDistribution ∧
  data.worldsheetDiffeomorphismInvariant ∧
  data.worldsheetReparameterizationInvariant ∧
  data.splitModelTransitionCompatible

/-- Source-claim discharge definition for SRS/reparameterization package from Section 7.2. -/
def super_riemann_surface_transition_package_via_source_claim
    (data : SuperRiemannSurfaceTransitionData)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperPerturbativeSrsReparameterization
      (SuperRiemannSurfaceTransitionPackage data)) :
    SuperRiemannSurfaceTransitionPackage data :=
  h_source.discharge

/-- Odd-supermoduli counting data for NS punctures. -/
structure SupermoduliOddDirectionsData where
  genus : ℕ
  nsPunctures : ℕ
  oddComplexDimension : ℤ
  oddBeltramiInsertions : ℤ
  pcoInsertions : ℤ

/-- Odd-moduli counting package:
`dim_odd = 2g-2+n_NS`, and odd Beltrami/PCO insertions match this dimension. -/
def SupermoduliOddDirectionsPackage
    (data : SupermoduliOddDirectionsData) : Prop :=
  data.oddComplexDimension = 2 * (data.genus : ℤ) - 2 + (data.nsPunctures : ℤ) ∧
  data.oddBeltramiInsertions = data.oddComplexDimension ∧
  data.pcoInsertions = data.oddComplexDimension

/-- Source-claim discharge definition for odd-supermoduli counting package from Sections 7.3-7.4. -/
def supermoduli_odd_directions_package_via_source_claim
    (data : SupermoduliOddDirectionsData)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperPerturbativeOddModuliCounting
      (SupermoduliOddDirectionsPackage data)) :
    SupermoduliOddDirectionsPackage data :=
  h_source.discharge

/-- Berezinian integration data on supermoduli space. -/
structure SupermoduliBerezinianIntegrationData where
  genus : ℕ
  nsPunctures : ℕ
  berezinianEvenDegree : ℤ
  berezinianOddDegree : ℤ
  localPatchContribution : ComplexAmplitude
  codimensionOneCorrection : ComplexAmplitude
  integratedAmplitude : ComplexAmplitude

/-- Supermoduli integration package:
Berezinian degree bookkeeping and codimension-one corrected global integral. -/
def SupermoduliBerezinianIntegrationPackage
    (data : SupermoduliBerezinianIntegrationData) : Prop :=
  data.berezinianEvenDegree = 3 * (data.genus : ℤ) - 3 + (data.nsPunctures : ℤ) ∧
  data.berezinianOddDegree = 2 * (data.genus : ℤ) - 2 + (data.nsPunctures : ℤ) ∧
  data.integratedAmplitude =
    data.localPatchContribution + data.codimensionOneCorrection

/-- Source-claim discharge definition for supermoduli Berezinian integration package from Section 7.4.2. -/
def supermoduli_berezinian_integration_package_via_source_claim
    (data : SupermoduliBerezinianIntegrationData)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperPerturbativeBerezinianIntegration
      (SupermoduliBerezinianIntegrationPackage data)) :
    SupermoduliBerezinianIntegrationPackage data :=
  h_source.discharge

/-- Superstring plumbing-fixture and unitarity-factorization data. -/
structure SuperstringPlumbingFactorizationData where
  sewingParameter : ComplexDimensionless
  localCoordinate : ComplexDimensionless
  dualLocalCoordinate : ComplexDimensionless
  channelMomentumSq : ComplexMomentumSquaredInvariant
  intermediateMassSq : ComplexMassSquaredInvariant
  iEpsilon : Dimless
  propagatorKernel : ComplexMomentumSquaredInvariant → ComplexAmplitude
  propagatorAtChannel : ComplexAmplitude
  leftReducedAmplitude : ComplexAmplitude
  rightReducedAmplitude : ComplexAmplitude
  fullReducedAmplitude : ComplexAmplitude

/-- Superstring plumbing/unitarity package:
`w' = q/w`, `|q|<1`, and one-particle channel factorization of reduced amplitudes. -/
def SuperstringPlumbingFactorizationPackage
    (data : SuperstringPlumbingFactorizationData) : Prop :=
  data.sewingParameter ≠ 0 ∧
  ‖data.sewingParameter‖ < 1 ∧
  data.localCoordinate ≠ 0 ∧
  data.dualLocalCoordinate = data.sewingParameter / data.localCoordinate ∧
  data.iEpsilon > 0 ∧
  data.propagatorAtChannel = data.propagatorKernel data.channelMomentumSq ∧
  data.propagatorKernel data.channelMomentumSq =
    1 / (data.channelMomentumSq + data.intermediateMassSq - Complex.I * data.iEpsilon) ∧
  data.fullReducedAmplitude =
    data.leftReducedAmplitude * data.propagatorAtChannel * data.rightReducedAmplitude

/-- Source-claim discharge definition for superstring plumbing/factorization package from Section 7.5. -/
def superstring_plumbing_factorization_package_via_source_claim
    (data : SuperstringPlumbingFactorizationData)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperPerturbativePlumbingFactorization
      (SuperstringPlumbingFactorizationPackage data)) :
    SuperstringPlumbingFactorizationPackage data :=
  h_source.discharge

/-- Picture-changing-operator formalism data. -/
structure PictureChangingFormalismData where
  oddComplexDimension : ℤ
  insertedPcos : ℤ
  derivedFromXiBracket : SourceClaim
  brstClosedIntegrand : SourceClaim
  pcoPositionShiftBrstExact : SourceClaim
/-- PCO formalism package:
PCO count matches odd-moduli dimension, with BRST-closed integrand and
BRST-exact response to PCO-position shifts. -/
def PictureChangingFormalismPackage
    (data : PictureChangingFormalismData) : Prop :=
  data.insertedPcos = data.oddComplexDimension ∧
  data.derivedFromXiBracket ∧
  data.brstClosedIntegrand ∧
  data.pcoPositionShiftBrstExact

/-- Source-claim discharge definition for PCO formalism package from Section 7.6. -/
def picture_changing_formalism_package_via_source_claim
    (data : PictureChangingFormalismData)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperPerturbativePcoFormalism
      (PictureChangingFormalismPackage data)) :
    PictureChangingFormalismPackage data :=
  h_source.discharge

/-- Spurious-singularity control data for the PCO description. -/
structure SpuriousSingularityControlData where
  betaGammaDeterminant : ComplexAmplitude
  thetaDenominatorSection : ComplexAmplitude
  numeratorCorrection : ComplexAmplitude
  regularizedIntegrand : ComplexAmplitude
  spuriousPolesCanceled : SourceClaim
/-- Spurious-singularity package:
determinant/`theta`-section corrected integrand and cancellation of unphysical poles. -/
def SpuriousSingularityControlPackage
    (data : SpuriousSingularityControlData) : Prop :=
  data.thetaDenominatorSection ≠ 0 ∧
  data.regularizedIntegrand =
    data.betaGammaDeterminant * data.numeratorCorrection / data.thetaDenominatorSection ∧
  data.spuriousPolesCanceled

/-- Source-claim discharge definition for spurious-singularity control package from Section 7.7. -/
def spurious_singularity_control_package_via_source_claim
    (data : SpuriousSingularityControlData)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperPerturbativeSpuriousSingularityControl
      (SpuriousSingularityControlPackage data)) :
    SpuriousSingularityControlPackage data :=
  h_source.discharge

/-- Vertical-integration data for globally compatible PCO contours. -/
structure VerticalIntegrationCompatibilityData where
  horizontalContourContribution : ComplexAmplitude
  verticalContourContribution : ComplexAmplitude
  boundaryJump : ComplexAmplitude
  brstExactBridge : ComplexAmplitude
  totalAmplitude : ComplexAmplitude
  compatibleWithPlumbing : SourceClaim
/-- Vertical-integration package:
horizontal and vertical contour pieces combine to a global amplitude, with
patch-boundary jumps represented by BRST-exact bridges. -/
def VerticalIntegrationCompatibilityPackage
    (data : VerticalIntegrationCompatibilityData) : Prop :=
  data.totalAmplitude =
    data.horizontalContourContribution +
    data.verticalContourContribution +
    data.boundaryJump ∧
  data.boundaryJump = data.brstExactBridge ∧
  data.compatibleWithPlumbing

/-- Source-claim discharge definition for vertical-integration compatibility package from Section 7.8. -/
def vertical_integration_compatibility_package_via_source_claim
    (data : VerticalIntegrationCompatibilityData)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperPerturbativeVerticalIntegration
      (VerticalIntegrationCompatibilityPackage data)) :
    VerticalIntegrationCompatibilityPackage data :=
  h_source.discharge

end PhysicsLogic.StringTheory
