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

structure PairwiseCommute {G : Type u} [Group G] {n : Nat} (U : Fin n -> G) : Prop where
  commute_law : ∀ i j, U i * U j = U j * U i

structure CentralEmbedding {G Z : Type u} [Group G] [Group Z] (ι : Z -> G) : Prop where
  central_law : ∀ z g, ι z * g = g * ι z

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

/-- A labeled `T^3` holonomy sector is either an ordinary commuting triple or
an almost-commuting triple with a central twist. -/
inductive ThreeTorusHolonomySector (G Z : Type u) [Group G] [Group Z] where
  | ordinary : FlatThreeTorusHolonomy G -> ThreeTorusHolonomySector G Z
  | twisted : TwistedThreeTorusHolonomy G Z -> ThreeTorusHolonomySector G Z

namespace ThreeTorusHolonomySector

/-- Underlying holonomy triple for either ordinary or twisted sectors. -/
def holonomyAt {G Z : Type u} [Group G] [Group Z]
    (sector : ThreeTorusHolonomySector G Z) : Fin 3 -> G :=
  match sector with
  | .ordinary tuple => tuple.holonomy
  | .twisted tuple => tuple.holonomy

end ThreeTorusHolonomySector

structure HolonomySectorData (G Z : Type u) [Group G] [Group Z] where
  SectorLabel : Type v
  sector : SectorLabel -> ThreeTorusHolonomySector G Z
  classificationSupport : SupportId
  notes : String := ""

end PhysicsLogic.ClassicalFieldTheory.GaugeTheory
