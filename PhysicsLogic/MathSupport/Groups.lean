import PhysicsLogic.MathSupport.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Real.Basic

/-!
# Group-Theoretic Support

Support records for group facts that physics arguments routinely cite:
centers, global forms, maximal tori, commuting tuples, and representation data.
-/

set_option autoImplicit false

namespace PhysicsLogic.MathSupport

open PhysicsLogic.PaperLogic

universe u v

structure GroupPropertySupport (G : Type u) where
  propertyName : String
  statement : Prop
  evidence : statement
  support : SupportId
  notes : String := ""

structure GroupSupport (G : Type u) where
  id : SupportId
  [group : Group G]
  groupStructure : SupportId
  propertySupports : List (GroupPropertySupport G)
  source : Option SourceLocator := none
  notes : String := ""

attribute [instance] GroupSupport.group

structure CenterSupport (G Z : Type u) where
  [groupG : Group G]
  [groupZ : Group Z]
  centerEmbedding : Z -> G
  centerEmbedding_one : centerEmbedding 1 = 1
  centerEmbedding_mul :
    ∀ z₁ z₂ : Z, centerEmbedding (z₁ * z₂) = centerEmbedding z₁ * centerEmbedding z₂
  centerEmbedding_injective : Function.Injective centerEmbedding
  centrality : ∀ z : Z, ∀ g : G, centerEmbedding z * g = g * centerEmbedding z
  support : SupportId
  source : Option SourceLocator := none
  notes : String := ""

attribute [instance] CenterSupport.groupG
attribute [instance] CenterSupport.groupZ

structure GlobalFormSupport (LieAlgebra GlobalForm Center : Type u) where
  [globalFormGroup : Group GlobalForm]
  [centerGroup : Group Center]
  lieAlgebra : LieAlgebra
  globalForm : GlobalForm
  center : Center
  centerEmbedding : Center -> GlobalForm
  centerEmbedding_one : centerEmbedding 1 = 1
  centerEmbedding_mul :
    ∀ z₁ z₂ : Center,
      centerEmbedding (z₁ * z₂) = centerEmbedding z₁ * centerEmbedding z₂
  centerCentral :
    ∀ z : Center, ∀ g : GlobalForm, centerEmbedding z * g = g * centerEmbedding z
  quotientSupport : SupportId
  source : Option SourceLocator := none
  notes : String := ""

attribute [instance] GlobalFormSupport.globalFormGroup
attribute [instance] GlobalFormSupport.centerGroup

structure MaximalTorusSupport (G T : Type u) where
  [groupG : Group G]
  [groupT : Group T]
  inclusion : T -> G
  inclusion_one : inclusion 1 = 1
  inclusion_mul : ∀ t₁ t₂ : T, inclusion (t₁ * t₂) = inclusion t₁ * inclusion t₂
  elements_commute : ∀ t₁ t₂ : T, inclusion t₁ * inclusion t₂ = inclusion t₂ * inclusion t₁
  maximal :
    ∀ (H : Type u) [Group H] (embedH : H -> G),
      embedH 1 = 1 ->
      (∀ h₁ h₂ : H, embedH (h₁ * h₂) = embedH h₁ * embedH h₂) ->
      (∀ h₁ h₂ : H, embedH h₁ * embedH h₂ = embedH h₂ * embedH h₁) ->
      (∀ h : H, ∃ t : T, embedH h = inclusion t)
  conjugacySupport : SupportId
  source : Option SourceLocator := none
  notes : String := ""

attribute [instance] MaximalTorusSupport.groupG
attribute [instance] MaximalTorusSupport.groupT

structure CommutingTupleSupport (G : Type u) (n : Nat) where
  [groupG : Group G]
  tuple : Fin n -> G
  pairwiseCommute : ∀ i j : Fin n, tuple i * tuple j = tuple j * tuple i
  classificationSupport : SupportId
  quotientByConjugationSupport : SupportId
  source : Option SourceLocator := none
  notes : String := ""

attribute [instance] CommutingTupleSupport.groupG

structure RepresentationSupport (G V : Type u) where
  [groupG : Group G]
  [addV : AddCommGroup V]
  [moduleV : Module ℝ V]
  action : G -> V -> V
  action_one : ∀ v : V, action 1 v = v
  action_mul : ∀ (g h : G) (v : V), action (g * h) v = action g (action h v)
  action_add : ∀ (g : G) (v w : V), action g (v + w) = action g v + action g w
  action_smul : ∀ (g : G) (a : ℝ) (v : V), action g (a • v) = a • action g v
  support : SupportId
  source : Option SourceLocator := none
  notes : String := ""

attribute [instance] RepresentationSupport.groupG
attribute [instance] RepresentationSupport.addV
attribute [instance] RepresentationSupport.moduleV

end PhysicsLogic.MathSupport
