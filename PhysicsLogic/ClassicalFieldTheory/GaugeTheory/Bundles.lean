import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Lie.Basic
import Mathlib.Data.Real.Basic
import PhysicsLogic.PaperLogic

/-!
# Gauge Bundles

Typed gauge-group and principal-bundle metadata. The fields here are deliberately
minimal: they let physics modules state which gauge object is being used without
pretending to classify all bundles internally.
-/

set_option autoImplicit false

namespace PhysicsLogic.ClassicalFieldTheory.GaugeTheory

open PhysicsLogic.PaperLogic

universe u v w x

structure GaugeGroupData where
  Carrier : Type u
  groupStructure : Group Carrier
  LieAlgebra : Type v
  [lieAddCommGroup : AddCommGroup LieAlgebra]
  [lieModule : Module ℝ LieAlgebra]
  [lieRing : LieRing LieAlgebra]
  [lieAlgebraStructure : _root_.LieAlgebra ℝ LieAlgebra]
  GlobalForm : Type w
  [globalFormGroupStructure : Group GlobalForm]
  globalFormToCarrier : GlobalForm -> Carrier
  globalFormToCarrier_one :
    letI := groupStructure
    letI := globalFormGroupStructure
    globalFormToCarrier 1 = 1
  globalFormToCarrier_mul :
    letI := groupStructure
    letI := globalFormGroupStructure
    ∀ g h : GlobalForm,
      globalFormToCarrier (g * h) = globalFormToCarrier g * globalFormToCarrier h
  /-- The named global form is exactly the group being used, not an unrelated label. -/
  globalFormToCarrier_bijective : Function.Bijective globalFormToCarrier
  Center : Type x
  [centerGroupStructure : Group Center]
  lieBracket : LieAlgebra -> LieAlgebra -> LieAlgebra
  lieBracket_eq_mathlib :
    letI := lieAddCommGroup
    letI := lieRing
    ∀ X Y : LieAlgebra, lieBracket X Y = ⁅X, Y⁆
  centerEmbedding : Center -> Carrier
  centerEmbedding_one :
    letI := groupStructure
    letI := centerGroupStructure
    centerEmbedding 1 = 1
  centerEmbedding_mul :
    letI := groupStructure
    letI := centerGroupStructure
    ∀ z₁ z₂ : Center,
      centerEmbedding (z₁ * z₂) = centerEmbedding z₁ * centerEmbedding z₂
  centerEmbedding_injective : Function.Injective centerEmbedding
  centerEmbeddingCentral :
    letI := groupStructure
    ∀ z : Center, ∀ g : Carrier, centerEmbedding z * g = g * centerEmbedding z
  lieAlgebraLabel : String
  globalFormLabel : String
  centerLabel : String
  supports : List SupportId
  supportsNonempty : supports ≠ []
  notes : String := ""

attribute [instance] GaugeGroupData.lieAddCommGroup
attribute [instance] GaugeGroupData.lieModule
attribute [instance] GaugeGroupData.lieRing
attribute [instance] GaugeGroupData.lieAlgebraStructure
attribute [instance] GaugeGroupData.globalFormGroupStructure
attribute [instance] GaugeGroupData.centerGroupStructure

structure GaugeGroupPropertySupport (G : GaugeGroupData.{u, v, w, x}) where
  propertyName : String
  statement : Prop
  evidence : statement
  support : SupportId
  notes : String := ""

structure GaugeGroupSupport (G : GaugeGroupData.{u, v, w, x}) where
  groupLaws : SupportId
  lieAlgebraSupport : SupportId
  centerSupport : SupportId
  globalFormSupport : SupportId
  propertySupports : List (GaugeGroupPropertySupport G)
  notes : String := ""

structure PrincipalBundleData (Base : Type u) (G : GaugeGroupData.{v, w, x, v}) where
  TotalSpace : Type u
  projection : TotalSpace -> Base
  rightAction : TotalSpace -> G.Carrier -> TotalSpace
  action_one :
    letI := G.groupStructure
    ∀ p : TotalSpace, rightAction p 1 = p
  action_mul :
    letI := G.groupStructure
    ∀ (p : TotalSpace) (g h : G.Carrier),
      rightAction (rightAction p g) h = rightAction p (g * h)
  actionLawsSupport : SupportId
  localTrivializationSupport : SupportId
  topologySupport : SupportId
  notes : String := ""

structure GaugeTransformationData
    {Base : Type u} {G : GaugeGroupData.{v, w, x, v}}
    (bundle : PrincipalBundleData Base G) where
  transform : bundle.TotalSpace -> bundle.TotalSpace
  coversIdentity :
    ∀ p : bundle.TotalSpace, bundle.projection (transform p) = bundle.projection p
  equivariant :
    letI := G.groupStructure
    ∀ (p : bundle.TotalSpace) (g : G.Carrier),
      transform (bundle.rightAction p g) = bundle.rightAction (transform p) g
  support : SupportId
  notes : String := ""

end PhysicsLogic.ClassicalFieldTheory.GaugeTheory
