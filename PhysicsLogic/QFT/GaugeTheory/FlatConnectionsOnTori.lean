import PhysicsLogic.Assumptions
import PhysicsLogic.ClassicalFieldTheory.GaugeTheory.Bundles
import PhysicsLogic.SpaceTime.Tori
import Mathlib.Tactic.Group

/-!
# Flat Connections on Tori

Flat `G`-bundles on an `n`-torus are represented at the holonomy level by
commuting `n`-tuples in `G`, modulo simultaneous conjugation.  This is the
classical moduli carrier; quantized vacuum-sector counts must be separate data
or theorems, not silently identified with this quotient.
-/

set_option autoImplicit false

namespace PhysicsLogic.QFT.GaugeTheory

open PhysicsLogic.ClassicalFieldTheory.GaugeTheory

universe u v w x

/-- Holonomy data for a flat connection on `Tⁿ`: one group element for each
fundamental cycle, with all holonomies commuting. -/
structure CommutingTuple (G : Type u) [Group G] (n : ℕ) where
  generator : Fin n -> G
  commutes : ∀ i j, generator i * generator j = generator j * generator i

namespace CommutingTuple

/-- The trivial flat holonomy tuple. -/
def trivial (G : Type u) [Group G] (n : ℕ) : CommutingTuple G n where
  generator := fun _ => 1
  commutes := by
    intro i j
    simp

/-- Simultaneous conjugation of all torus holonomies. -/
def SimultaneouslyConjugate (G : Type u) [Group G] (n : ℕ)
    (left right : CommutingTuple G n) : Prop :=
  ∃ g : G, ∀ i, right.generator i = g * left.generator i * g⁻¹

theorem simultaneouslyConjugate_refl (G : Type u) [Group G] (n : ℕ)
    (tuple : CommutingTuple G n) :
    SimultaneouslyConjugate G n tuple tuple := by
  refine ⟨1, ?_⟩
  intro i
  simp

theorem simultaneouslyConjugate_symm (G : Type u) [Group G] (n : ℕ)
    {left right : CommutingTuple G n}
    (h : SimultaneouslyConjugate G n left right) :
    SimultaneouslyConjugate G n right left := by
  rcases h with ⟨g, hg⟩
  refine ⟨g⁻¹, ?_⟩
  intro i
  rw [hg i]
  group

theorem simultaneouslyConjugate_trans (G : Type u) [Group G] (n : ℕ)
    {a b c : CommutingTuple G n}
    (hab : SimultaneouslyConjugate G n a b)
    (hbc : SimultaneouslyConjugate G n b c) :
    SimultaneouslyConjugate G n a c := by
  rcases hab with ⟨g₁, hg₁⟩
  rcases hbc with ⟨g₂, hg₂⟩
  refine ⟨g₂ * g₁, ?_⟩
  intro i
  rw [hg₂ i, hg₁ i]
  group

/-- Setoid quotienting commuting holonomy tuples by simultaneous conjugation. -/
def conjugationSetoid (G : Type u) [Group G] (n : ℕ) :
    Setoid (CommutingTuple G n) where
  r := SimultaneouslyConjugate G n
  iseqv :=
    ⟨ simultaneouslyConjugate_refl G n,
      by
        intro left right h
        exact simultaneouslyConjugate_symm G n h,
      by
        intro a b c hab hbc
        exact simultaneouslyConjugate_trans G n hab hbc ⟩

end CommutingTuple

/-- Classical flat-connection moduli on `Tⁿ` at the holonomy level. -/
def FlatModuli (G : Type u) [Group G] (n : ℕ) : Type u :=
  Quotient (CommutingTuple.conjugationSetoid G n)

/-- Classical flat-connection moduli on the spatial three-torus. -/
abbrev FlatModuliT3 (G : Type u) [Group G] : Type u :=
  FlatModuli G 3

/-- Bridge from project gauge-group records to the flat-torus moduli carrier. -/
def FlatModuli.fromGaugeGroup (gaugeGroup : GaugeGroupData.{u, v, w, x})
    (n : ℕ) : Type u :=
  letI : Group gaugeGroup.Carrier := gaugeGroup.groupStructure
  FlatModuli gaugeGroup.Carrier n

/-- Quantized vacuum sectors associated to flat torus moduli.

This is deliberately separate from the raw classical quotient `FlatModuli`.
Witten's SU(N) index count concerns the relevant quantized low-energy sector
after the T3 regulator and semiclassical analysis, not the bare cardinality of
the classical commuting-triple moduli space. -/
structure QuantizedVacuumSector (G : Type u) [Group G] (n : ℕ) where
  Sector : Type v
  classicalFlatConnection : Sector -> FlatModuli G n
  support : PhysicsLogic.PaperLogic.SupportId

namespace QuantizedVacuumSector

/-- Cardinality statement for a quantized flat-sector carrier. -/
def CardinalityEquals {G : Type u} [Group G] {n : ℕ}
    (sector : QuantizedVacuumSector.{u, v} G n) (N : ℕ) : Prop :=
  ∃ inst : Fintype sector.Sector, @Fintype.card sector.Sector inst = N

/-- Deferred support boundary for Witten's SU(N) T3 vacuum-sector count.

This packages the count as imported mathematical-physics support until the
Lie-theoretic/semi-classical derivation is formalized locally.  The statement
is about `QuantizedVacuumSector`, not raw `FlatModuli`. -/
def SUN_card_eq_N_claim {G : Type u} [Group G]
    (sector : QuantizedVacuumSector.{u, v} G 3) (N : ℕ) (_hN : 0 < N)
    (support :
      MathSupportAssumption
        AssumptionId.wittenSUNQuantizedVacuumSectorCardEqN
        (CardinalityEquals sector N)) :
    CardinalityEquals sector N :=
  support.proof

end QuantizedVacuumSector

end PhysicsLogic.QFT.GaugeTheory
