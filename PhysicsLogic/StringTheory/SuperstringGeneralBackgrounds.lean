import PhysicsLogic.StringTheory.SourceClaims
import PhysicsLogic.QFT.PathIntegral.ActionAndMeasure
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic

namespace PhysicsLogic.StringTheory

set_option autoImplicit false


/-- NSR-sector state-space and GSO decomposition data in general superstring backgrounds. -/
structure NsrSectorGsoData where
  totalMatterCentralChargeLeft : CentralCharge
  totalMatterCentralChargeRight : CentralCharge
  pictureNumberNS : PictureNumber
  pictureNumberR : PictureNumber
  hilbertSpaceDecompositionBySectors : SourceClaim
  chiralGsoProjectionModularInvariant : SourceClaim
/-- NSR/GSO package:
`c_m = c~_m = 15`, NS and R canonical pictures `-1` and `-1/2`,
and modular-invariant chiral GSO projection. -/
def NsrSectorGsoPackage (data : NsrSectorGsoData) : Prop :=
  data.totalMatterCentralChargeLeft = 15 ∧
  data.totalMatterCentralChargeRight = 15 ∧
  data.pictureNumberNS = -1 ∧
  data.pictureNumberR = (-1 / 2 : PictureNumber) ∧
  data.hilbertSpaceDecompositionBySectors ∧
  data.chiralGsoProjectionModularInvariant

/-- Source-claim discharge definition for NSR/GSO sector package from Section 9.1. -/
def nsr_sector_gso_package_via_source_claim
    (data : NsrSectorGsoData)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperBackgroundNsrHilbertGsoDecomposition
      (NsrSectorGsoPackage data)) :
    NsrSectorGsoPackage data :=
  h_source.discharge

/-- NSNS worldsheet deformation data by integrated `(1,1)` superprimary insertions. -/
structure NsnsScftDeformationData where
  Configuration : Type
  actionFunctional : QFT.PathIntegral.ComplexActionFunctional Configuration
  deformedActionFunctional : QFT.PathIntegral.ComplexActionFunctional Configuration
  matterWeightLeft : ScalingDimension
  matterWeightRight : ScalingDimension
  preservesSuperconformalAtFirstOrder : SourceClaim
  higherOrderCountertermsNeeded : SourceClaim
/-- NSNS SCFT-deformation package:
deformation by integrated superfield descendant with matter weight `(1/2,1/2)`,
first-order superconformal preservation, and higher-order counterterm requirement. -/
def NsnsScftDeformationPackage (data : NsnsScftDeformationData) : Prop :=
  data.matterWeightLeft = (1 / 2 : ScalingDimension) ∧
  data.matterWeightRight = (1 / 2 : ScalingDimension) ∧
  data.preservesSuperconformalAtFirstOrder ∧
  data.higherOrderCountertermsNeeded

/-- Source-claim discharge definition for NSNS SCFT deformation package from Section 9.1. -/
def nsns_scft_deformation_package_via_source_claim
    (data : NsnsScftDeformationData)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperBackgroundNsnsScftDeformation
      (NsnsScftDeformationPackage data)) :
    NsnsScftDeformationPackage data :=
  h_source.discharge

/-- Supersymmetric NSNS sigma-model background data. -/
structure SupersymmetricNsnsNlsmData where
  Configuration : Type
  actionFunctional : QFT.PathIntegral.ComplexActionFunctional Configuration
  alphaPrime : StringSlope
  hasMetricBackground : SourceClaim
  hasBFieldBackground : SourceClaim
  hasDilatonBackground : SourceClaim
  hFieldIsExteriorDerivativeOfB : SourceClaim
  worldsheet11Supersymmetry : SourceClaim
  classicalWeylInvariance : SourceClaim
/-- Supersymmetric NSNS sigma-model package:
worldsheet `(1,1)` supersymmetry, NSNS background fields `(G,B,Φ)`,
`H=dB`, and classical Weyl invariance. -/
def SupersymmetricNsnsNlsmPackage (data : SupersymmetricNsnsNlsmData) : Prop :=
  data.alphaPrime > 0 ∧
  data.hasMetricBackground ∧
  data.hasBFieldBackground ∧
  data.hasDilatonBackground ∧
  data.hFieldIsExteriorDerivativeOfB ∧
  data.worldsheet11Supersymmetry ∧
  data.classicalWeylInvariance

/-- Source-claim discharge definition for supersymmetric NSNS NLSM package from Section 9.1. -/
def supersymmetric_nsns_nlsm_package_via_source_claim
    (data : SupersymmetricNsnsNlsmData)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperBackgroundNsnsNlsmSuperspaceAction
      (SupersymmetricNsnsNlsmPackage data)) :
    SupersymmetricNsnsNlsmPackage data :=
  h_source.discharge

/-- Tree-level massless NSNS spacetime effective-action data in string frame. -/
structure NsnsTreeEffectiveActionData where
  alphaPrime : StringSlope
  einsteinTermCoefficient : ℚ
  hSquaredCoefficient : ℚ
  dilatonKineticCoefficient : ℚ
  dilatonExponentialWeight : ℤ
  noAlphaPrimeOrAlphaPrimeSqCorrections : SourceClaim
  hasAlphaPrimeCubeCorrection : SourceClaim
/-- Tree-level NSNS effective-action package:
`e^{-2Φ}(R - H^2/12 + 4(∂Φ)^2)` structure with expected correction pattern. -/
def NsnsTreeEffectiveActionPackage (data : NsnsTreeEffectiveActionData) : Prop :=
  data.alphaPrime > 0 ∧
  data.einsteinTermCoefficient = 1 ∧
  data.hSquaredCoefficient = (-1 : ℚ) / 12 ∧
  data.dilatonKineticCoefficient = 4 ∧
  data.dilatonExponentialWeight = -2 ∧
  data.noAlphaPrimeOrAlphaPrimeSqCorrections ∧
  data.hasAlphaPrimeCubeCorrection

/-- Source-claim discharge definition for NSNS tree-level effective-action package from Section 9.1. -/
def nsns_tree_effective_action_package_via_source_claim
    (data : NsnsTreeEffectiveActionData)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperBackgroundNsnsTreeEffectiveAction
      (NsnsTreeEffectiveActionPackage data)) :
    NsnsTreeEffectiveActionPackage data :=
  h_source.discharge

/-- Calabi-Yau `(2,2)` superconformal NLSM data. -/
structure CalabiYauNlsmData where
  complexDimension : ℕ
  targetIsKahler : SourceClaim
  kahlerMetricFromPotential : SourceClaim
  has22SuperconformalSymmetry : SourceClaim
  hasU1TimesU1RSymmetry : SourceClaim
  rCurrentSplittingHolomorphicAntiholomorphic : SourceClaim
/-- Calabi-Yau `(2,2)` package:
Kahler-target NLSM admits `(2,2)` superconformal structure and `U(1)×U(1)` R symmetry. -/
def CalabiYauNlsmPackage (data : CalabiYauNlsmData) : Prop :=
  data.complexDimension > 0 ∧
  data.targetIsKahler ∧
  data.kahlerMetricFromPotential ∧
  data.has22SuperconformalSymmetry ∧
  data.hasU1TimesU1RSymmetry ∧
  data.rCurrentSplittingHolomorphicAntiholomorphic

/-- Source-claim discharge definition for Calabi-Yau `(2,2)` NLSM package from Section 9.2. -/
def calabi_yau_nlsm_package_via_source_claim
    (data : CalabiYauNlsmData)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperBackgroundCalabiYau22Structure
      (CalabiYauNlsmPackage data)) :
    CalabiYauNlsmPackage data :=
  h_source.discharge

/-- Calabi-Yau Ricci-flat/top-form data. -/
structure CalabiYauRicciFlatData where
  ricciFlatCondition : SourceClaim
  logDetMetricLocalForm : SourceClaim
  nowhereVanishingHolomorphicTopForm : SourceClaim
  firstChernClassVanishing : SourceClaim
  yauExistenceUniquenessInKahlerClass : SourceClaim
  suHolonomyCovariantlyConstantSpinors : SourceClaim
/-- Calabi-Yau Ricci-flat package:
Ricci-flat Kahler condition, holomorphic top form, `c1=0`, and Yau/holonomy consequences. -/
def CalabiYauRicciFlatPackage (data : CalabiYauRicciFlatData) : Prop :=
  data.ricciFlatCondition ∧
  data.logDetMetricLocalForm ∧
  data.nowhereVanishingHolomorphicTopForm ∧
  data.firstChernClassVanishing ∧
  data.yauExistenceUniquenessInKahlerClass ∧
  data.suHolonomyCovariantlyConstantSpinors

/-- Source-claim discharge definition for Calabi-Yau Ricci-flat/top-form package from Section 9.2. -/
def calabi_yau_ricci_flat_package_via_source_claim
    (data : CalabiYauRicciFlatData)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperBackgroundCalabiYauRicciFlatTopForm
      (CalabiYauRicciFlatPackage data)) :
    CalabiYauRicciFlatPackage data :=
  h_source.discharge

/-- Flat-`B` worldsheet-instanton phase data in Calabi-Yau sigma models. -/
structure CalabiYauInstantonBFieldData where
  hFieldStrengthVanishes : SourceClaim
  bFieldCouplingTopological : SourceClaim
  doesNotAffectPerturbativeAlphaPrimeExpansion : SourceClaim
  modifiesWorldsheetInstantonPhases : SourceClaim
/-- Calabi-Yau flat-`B` package:
`H=0` makes the `B` coupling topological; perturbative `α'` dynamics unchanged
while non-perturbative worldsheet-instanton phases shift. -/
def CalabiYauInstantonBFieldPackage
    (data : CalabiYauInstantonBFieldData) : Prop :=
  data.hFieldStrengthVanishes ∧
  data.bFieldCouplingTopological ∧
  data.doesNotAffectPerturbativeAlphaPrimeExpansion ∧
  data.modifiesWorldsheetInstantonPhases

/-- Source-claim discharge definition for Calabi-Yau flat-`B`/instanton-phase package from Section 9.2. -/
def calabi_yau_instanton_b_field_package_via_source_claim
    (data : CalabiYauInstantonBFieldData)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperBackgroundCalabiYauInstantonBFieldPhase
      (CalabiYauInstantonBFieldPackage data)) :
    CalabiYauInstantonBFieldPackage data :=
  h_source.discharge

/-- Green-Schwarz flat-background action and symmetry data. -/
structure GreenSchwarzFlatActionData where
  Configuration : Type
  actionFunctional : QFT.PathIntegral.ComplexActionFunctional Configuration
  decomposesAsSOnePlusSTwo : SourceClaim
  spacetimeSupersymmetryInvariant : SourceClaim
  kappaSymmetryInvariant : SourceClaim
  kappaProjectsHalfFermions : SourceClaim
/-- Green-Schwarz flat-background package:
`S = S1 + S2`, spacetime supersymmetry, and kappa symmetry removing half fermions. -/
def GreenSchwarzFlatActionPackage (data : GreenSchwarzFlatActionData) : Prop :=
  data.decomposesAsSOnePlusSTwo ∧
  data.spacetimeSupersymmetryInvariant ∧
  data.kappaSymmetryInvariant ∧
  data.kappaProjectsHalfFermions

/-- Source-claim discharge definition for Green-Schwarz flat-action/kappa package from Section 9.3. -/
def green_schwarz_flat_action_package_via_source_claim
    (data : GreenSchwarzFlatActionData)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperBackgroundGreenSchwarzKappaSymmetry
      (GreenSchwarzFlatActionPackage data)) :
    GreenSchwarzFlatActionPackage data :=
  h_source.discharge

/-- Light-cone gauge-fixed Green-Schwarz spectrum data. -/
structure GreenSchwarzLightConeGaugeData where
  kappaGaugeGammaPlusThetaZero : SourceClaim
  lightConeGaugeFixed : SourceClaim
  freeTransverseBosonCount : ℕ
  freeLeftMovingFermionCount : ℕ
  freeRightMovingFermionCount : ℕ

/-- Light-cone Green-Schwarz package:
in kappa/light-cone gauge the action reduces to free transverse fields with 8+8 fermions. -/
def GreenSchwarzLightConeGaugePackage
    (data : GreenSchwarzLightConeGaugeData) : Prop :=
  data.kappaGaugeGammaPlusThetaZero ∧
  data.lightConeGaugeFixed ∧
  data.freeTransverseBosonCount = 8 ∧
  data.freeLeftMovingFermionCount = 8 ∧
  data.freeRightMovingFermionCount = 8

/-- Source-claim discharge definition for Green-Schwarz light-cone gauge package from Section 9.3. -/
def green_schwarz_light_cone_gauge_package_via_source_claim
    (data : GreenSchwarzLightConeGaugeData)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperBackgroundLightConeGaugeSpectrum
      (GreenSchwarzLightConeGaugePackage data)) :
    GreenSchwarzLightConeGaugePackage data :=
  h_source.discharge

/-- Green-Schwarz superspace background-constraint data in general massless backgrounds. -/
structure GreenSchwarzSuperspaceConstraintData where
  superspaceCoordinatesInclude1032 : SourceClaim
  supermetricFromVielbein : SourceClaim
  superBFieldStrengthDefined : SourceClaim
  torsionConstraintsSatisfied : SourceClaim
  hFieldConstraintsSatisfied : SourceClaim
  kappaVariationCancelsInAction : SourceClaim
  describesOnShellTypeIISupergravityBackground : SourceClaim
/-- Green-Schwarz superspace package:
super-vielbein metric relation, torsion/`H` constraint set, and resulting kappa invariance
for on-shell type-II supergravity backgrounds. -/
def GreenSchwarzSuperspaceConstraintPackage
    (data : GreenSchwarzSuperspaceConstraintData) : Prop :=
  data.superspaceCoordinatesInclude1032 ∧
  data.supermetricFromVielbein ∧
  data.superBFieldStrengthDefined ∧
  data.torsionConstraintsSatisfied ∧
  data.hFieldConstraintsSatisfied ∧
  data.kappaVariationCancelsInAction ∧
  data.describesOnShellTypeIISupergravityBackground

/-- Source-claim discharge definition for Green-Schwarz superspace-constraint package from Section 9.4. -/
def green_schwarz_superspace_constraint_package_via_source_claim
    (data : GreenSchwarzSuperspaceConstraintData)
    (h_source : StringSourceClaim
      AssumptionId.stringSuperBackgroundSuperspaceTorsionHConstraints
      (GreenSchwarzSuperspaceConstraintPackage data)) :
    GreenSchwarzSuperspaceConstraintPackage data :=
  h_source.discharge

end PhysicsLogic.StringTheory
