import PhysicsLogic.ClassicalFieldTheory.GaugeTheory.Holonomy
import PhysicsLogic.MathSupport.Groups

/-!
# Gauge-Group Global Forms And Flux Labels

The same Lie algebra can support different global gauge groups. Physics papers
often rely on this distinction through center fluxes, line operators, and
almost-commuting holonomies.
-/

set_option autoImplicit false

namespace PhysicsLogic.QFT.GaugeTheory

open PhysicsLogic.PaperLogic
open PhysicsLogic.ClassicalFieldTheory.GaugeTheory

universe u v w x y z s

inductive TwistedSectorStatus where
  | absent
  | included
  | sourceDependent
deriving DecidableEq, Repr

structure TwistedSectorSupport where
  status : TwistedSectorStatus
  support : SupportId
  notes : String := ""
deriving Repr

structure GaugeGlobalFormData where
  id : String
  gaugeGroup : GaugeGroupData.{u, v, w, x}
  SimplyConnectedCover : Type y
  [coverGroupStructure : Group SimplyConnectedCover]
  QuotientCenter : Type z
  [quotientCenterGroupStructure : Group QuotientCenter]
  /-- The subgroup of the simply connected cover that is quotiented out. -/
  kernelEmbedding : QuotientCenter -> SimplyConnectedCover
  kernelEmbedding_one :
    letI := coverGroupStructure
    letI := quotientCenterGroupStructure
    kernelEmbedding 1 = 1
  kernelEmbedding_mul :
    letI := coverGroupStructure
    letI := quotientCenterGroupStructure
    ∀ z₁ z₂ : QuotientCenter,
      kernelEmbedding (z₁ * z₂) = kernelEmbedding z₁ * kernelEmbedding z₂
  /-- The quotient subgroup lies in the center of the simply connected cover. -/
  kernelEmbedding_central :
    letI := coverGroupStructure
    ∀ z : QuotientCenter, ∀ g : SimplyConnectedCover,
      kernelEmbedding z * g = g * kernelEmbedding z
  coverProjection : SimplyConnectedCover -> gaugeGroup.Carrier
  coverProjection_one :
    letI := gaugeGroup.groupStructure
    letI := coverGroupStructure
    coverProjection 1 = 1
  coverProjection_mul :
    letI := gaugeGroup.groupStructure
    letI := coverGroupStructure
    ∀ g h : SimplyConnectedCover,
      coverProjection (g * h) = coverProjection g * coverProjection h
  coverProjection_surjective :
    ∀ g : gaugeGroup.Carrier, ∃ lift : SimplyConnectedCover, coverProjection lift = g
  /-- Exactness: the projection kernel is precisely the center subgroup being
      quotiented. This is the technically correct global-form relation. -/
  coverProjection_kernel_exact :
    letI := gaugeGroup.groupStructure
    letI := coverGroupStructure
    ∀ g : SimplyConnectedCover,
      coverProjection g = 1 ↔ ∃ z : QuotientCenter, kernelEmbedding z = g
  /-- Compatibility map retained for existing metadata that wants a named
      center object on the quotient group. The kernel relation above is the
      preferred semantic field. -/
  quotientCenterEmbedding : QuotientCenter -> gaugeGroup.Center
  quotientCenterEmbedding_one :
    letI := gaugeGroup.centerGroupStructure
    letI := quotientCenterGroupStructure
    quotientCenterEmbedding 1 = 1
  quotientCenterEmbedding_mul :
    letI := gaugeGroup.centerGroupStructure
    letI := quotientCenterGroupStructure
    ∀ z₁ z₂ : QuotientCenter,
      quotientCenterEmbedding (z₁ * z₂) =
        quotientCenterEmbedding z₁ * quotientCenterEmbedding z₂
  quotientCenterKernelSupport : SupportId
  simplyConnectedCoverLabel : String
  quotientCenterLabel : String
  globalFormSupport : SupportId
  lineOperatorCaveats : List String
  notes : String := ""

attribute [instance] GaugeGlobalFormData.coverGroupStructure
attribute [instance] GaugeGlobalFormData.quotientCenterGroupStructure

structure CenterFluxData (FluxLabel : Type u) where
  id : String
  globalForm : GaugeGlobalFormData.{v, w, x, y, z}
  fluxLabel : FluxLabel
  classificationSupport : SupportId
  notes : String := ""

structure FlatTorusGaugeSector (G : Type u) [Group G] where
  id : String
  ordinaryHolonomy : FlatThreeTorusHolonomy G
  SectorLabel : Type v
  label : SectorLabel
  classificationSupport : SupportId
  notes : String := ""

structure TwistedTorusGaugeSector (G Z : Type u) [Group G] [Group Z] where
  id : String
  twistedHolonomy : TwistedThreeTorusHolonomy G Z
  FluxLabel : Type v
  fluxLabel : FluxLabel
  centerFluxSupport : SupportId
  notes : String := ""

structure GaugeSectorFamily where
  id : String
  globalForm : GaugeGlobalFormData.{u, v, w, x, y, z}
  Sector : Type s
  sectorSupport : Sector -> SupportId
  twistedSectorSupport : TwistedSectorSupport
  classificationSupport : SupportId
  notes : String := ""

end PhysicsLogic.QFT.GaugeTheory
