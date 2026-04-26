import PhysicsLogic.ClassicalFieldTheory.GaugeTheory.FlatConnections

/-!
# Holonomy Data

Flat bundles on tori are often represented by commuting or almost-commuting
holonomy tuples. This module keeps those cases distinct.
-/

set_option autoImplicit false

namespace PhysicsLogic.ClassicalFieldTheory.GaugeTheory

open PhysicsLogic.PaperLogic

universe u v

def PairwiseCommute {G : Type u} [Group G] {n : Nat} (U : Fin n -> G) : Prop :=
  ∀ i j, U i * U j = U j * U i

def CentralEmbedding {G Z : Type u} [Group G] [Group Z] (ι : Z -> G) : Prop :=
  ∀ z g, ι z * g = g * ι z

structure CommutingHolonomyTuple (G : Type u) [Group G] (n : Nat) where
  holonomy : Fin n -> G
  pairwiseCommute : PairwiseCommute holonomy
  quotientByConjugationSupport : SupportId
  notes : String := ""

abbrev FlatThreeTorusHolonomy (G : Type u) [Group G] :=
  CommutingHolonomyTuple G 3

structure TwistedHolonomyTuple (G Z : Type u) [Group G] [Group Z] (n : Nat) where
  holonomy : Fin n -> G
  centralEmbedding : Z -> G
  twist : Fin n -> Fin n -> Z
  twistCentral : CentralEmbedding centralEmbedding
  almostCommuting :
    ∀ i j,
      holonomy i * holonomy j * (holonomy i)⁻¹ * (holonomy j)⁻¹ =
        centralEmbedding (twist i j)
  cocycleSupport : SupportId
  quotientByConjugationSupport : SupportId
  notes : String := ""

abbrev TwistedThreeTorusHolonomy (G Z : Type u) [Group G] [Group Z] :=
  TwistedHolonomyTuple G Z 3

structure HolonomySectorData (G : Type u) [Group G] where
  SectorLabel : Type v
  holonomyAt : SectorLabel -> Fin 3 -> G
  ordinarySectors : SectorLabel -> Prop
  twistedSectors : SectorLabel -> Prop
  classificationSupport : SupportId
  notes : String := ""

end PhysicsLogic.ClassicalFieldTheory.GaugeTheory
