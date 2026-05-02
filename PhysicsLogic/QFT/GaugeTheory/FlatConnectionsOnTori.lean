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

/-- A displayed simultaneous conjugation between two commuting holonomy tuples. -/
structure SimultaneousConjugation (G : Type u) [Group G] (n : ℕ)
    (left right : CommutingTuple G n) where
  conjugator : G
  conjugates : ∀ i, right.generator i = conjugator * left.generator i * conjugator⁻¹

theorem simultaneouslyConjugate_refl (G : Type u) [Group G] (n : ℕ)
    (tuple : CommutingTuple G n) :
    Nonempty (SimultaneousConjugation G n tuple tuple) := by
  refine ⟨⟨1, ?_⟩⟩
  intro i
  simp

theorem simultaneouslyConjugate_symm (G : Type u) [Group G] (n : ℕ)
    {left right : CommutingTuple G n}
    (h : Nonempty (SimultaneousConjugation G n left right)) :
    Nonempty (SimultaneousConjugation G n right left) := by
  rcases h with ⟨h⟩
  refine ⟨⟨h.conjugator⁻¹, ?_⟩⟩
  intro i
  rw [h.conjugates i]
  group

theorem simultaneouslyConjugate_trans (G : Type u) [Group G] (n : ℕ)
    {a b c : CommutingTuple G n}
    (hab : Nonempty (SimultaneousConjugation G n a b))
    (hbc : Nonempty (SimultaneousConjugation G n b c)) :
    Nonempty (SimultaneousConjugation G n a c) := by
  rcases hab with ⟨hab⟩
  rcases hbc with ⟨hbc⟩
  refine ⟨⟨hbc.conjugator * hab.conjugator, ?_⟩⟩
  intro i
  rw [hbc.conjugates i, hab.conjugates i]
  group

/-- Setoid quotienting commuting holonomy tuples by simultaneous conjugation. -/
def conjugationSetoid (G : Type u) [Group G] (n : ℕ) :
    Setoid (CommutingTuple G n) where
  r := fun left right => Nonempty (SimultaneousConjugation G n left right)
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

/-- A finite cardinality certificate for a quantized vacuum-sector carrier.

The positive count is part of the certificate, so nonzero-index arguments can
derive sector nonemptiness from the displayed cardinality law rather than from
an unrelated witness. -/
structure QuantizedVacuumSectorCount {G : Type u} [Group G] {n : ℕ}
    (sector : QuantizedVacuumSector.{u, v} G n) where
  sectorFintype : Fintype sector.Sector
  count : ℕ
  count_positive : 0 < count
  card_eq_count :
    letI : Fintype sector.Sector := sectorFintype
    Fintype.card sector.Sector = count
  support : PhysicsLogic.PaperLogic.SupportId

namespace QuantizedVacuumSectorCount

theorem card_pos {G : Type u} [Group G] {n : ℕ}
    {sector : QuantizedVacuumSector.{u, v} G n}
    (certificate : QuantizedVacuumSectorCount sector) :
    letI : Fintype sector.Sector := certificate.sectorFintype
    0 < Fintype.card sector.Sector := by
  letI : Fintype sector.Sector := certificate.sectorFintype
  rw [certificate.card_eq_count]
  exact certificate.count_positive

theorem sector_nonempty {G : Type u} [Group G] {n : ℕ}
    {sector : QuantizedVacuumSector.{u, v} G n}
    (certificate : QuantizedVacuumSectorCount sector) :
    Nonempty sector.Sector := by
  letI : Fintype sector.Sector := certificate.sectorFintype
  exact Fintype.card_pos_iff.mp certificate.card_pos

end QuantizedVacuumSectorCount

end PhysicsLogic.QFT.GaugeTheory
