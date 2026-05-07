import PhysicsLogic.Assumptions
import PhysicsLogic.ClassicalFieldTheory.GaugeTheory.Bundles
import PhysicsLogic.SpaceTime.Tori
import Mathlib.Data.Fintype.BigOperators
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

@[ext]
theorem generator_ext {G : Type u} [Group G] {n : ℕ}
    {left right : CommutingTuple G n}
    (h : ∀ i, left.generator i = right.generator i) :
    left = right := by
  cases left with
  | mk leftGenerator leftCommutes =>
    cases right with
    | mk rightGenerator rightCommutes =>
      simp only at h
      have hgenerator : leftGenerator = rightGenerator := funext h
      subst hgenerator
      rfl

/-- In an abelian gauge group every tuple of holonomies is a commuting tuple. -/
def ofGenerators {G : Type u} [CommGroup G] {n : ℕ}
    (generator : Fin n -> G) : CommutingTuple G n where
  generator := generator
  commutes := by
    intro i j
    exact mul_comm _ _

/-- For an abelian gauge group, commuting holonomy tuples are just `n` group
elements. -/
noncomputable def abelianTupleEquiv (G : Type u) [CommGroup G] (n : ℕ) :
    CommutingTuple G n ≃ (Fin n -> G) where
  toFun := fun tuple => tuple.generator
  invFun := fun generator => ofGenerators generator
  left_inv := by
    intro tuple
    apply generator_ext
    intro i
    rfl
  right_inv := by
    intro generator
    rfl

/-- For abelian gauge groups, simultaneous conjugation does not identify
distinct holonomy tuples. -/
theorem simultaneouslyConjugate_eq_of_commGroup {G : Type u} [CommGroup G]
    {n : ℕ} {left right : CommutingTuple G n}
    (h : Nonempty (SimultaneousConjugation G n left right)) :
    left = right := by
  rcases h with ⟨h⟩
  apply generator_ext
  intro i
  symm
  rw [h.conjugates i]
  calc
    h.conjugator * left.generator i * h.conjugator⁻¹ =
        left.generator i * h.conjugator * h.conjugator⁻¹ := by
      rw [mul_comm h.conjugator (left.generator i)]
    _ = left.generator i := by
      rw [mul_assoc, mul_inv_cancel, mul_one]

end CommutingTuple

/-- Displayed holonomy data for a flat connection on the spatial three-torus.

This is the nonabelian raw input before simultaneous conjugation: three
holonomies, one for each fundamental cycle of `T³`, with explicit pairwise
commutation laws. -/
structure CommutingTriple (G : Type u) [Group G] where
  first : G
  second : G
  third : G
  first_second_commutes : first * second = second * first
  first_third_commutes : first * third = third * first
  second_third_commutes : second * third = third * second

namespace CommutingTriple

/-- Forget the displayed names of the three `T³` cycles and recover the
uniform `Fin 3` commuting-tuple carrier. -/
def toTuple {G : Type u} [Group G]
    (triple : CommutingTriple G) : CommutingTuple G 3 where
  generator := fun i : Fin 3 =>
    if i = (0 : Fin 3) then triple.first
    else if i = (1 : Fin 3) then triple.second
    else triple.third
  commutes := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [triple.first_second_commutes, triple.first_third_commutes,
        triple.second_third_commutes]

/-- Display the three generators of a `Fin 3` commuting holonomy tuple. -/
def ofTuple {G : Type u} [Group G]
    (tuple : CommutingTuple G 3) : CommutingTriple G where
  first := tuple.generator 0
  second := tuple.generator 1
  third := tuple.generator 2
  first_second_commutes := tuple.commutes 0 1
  first_third_commutes := tuple.commutes 0 2
  second_third_commutes := tuple.commutes 1 2

@[simp] theorem toTuple_generator_zero {G : Type u} [Group G]
    (triple : CommutingTriple G) :
    (toTuple triple).generator 0 = triple.first := by
  simp [toTuple]

@[simp] theorem toTuple_generator_one {G : Type u} [Group G]
    (triple : CommutingTriple G) :
    (toTuple triple).generator 1 = triple.second := by
  simp [toTuple]

@[simp] theorem toTuple_generator_two {G : Type u} [Group G]
    (triple : CommutingTriple G) :
    (toTuple triple).generator 2 = triple.third := by
  simp [toTuple]

@[simp] theorem ofTuple_toTuple {G : Type u} [Group G]
    (triple : CommutingTriple G) :
    ofTuple (toTuple triple) = triple := by
  cases triple
  simp [ofTuple, toTuple]

@[simp] theorem toTuple_ofTuple {G : Type u} [Group G]
    (tuple : CommutingTuple G 3) :
    toTuple (ofTuple tuple) = tuple := by
  apply CommutingTuple.generator_ext
  intro i
  fin_cases i <;> simp [ofTuple, toTuple]

/-- The spatial three-torus tuple carrier is exactly a displayed commuting
holonomy triple. -/
noncomputable def equivCommutingTuple (G : Type u) [Group G] :
    CommutingTriple G ≃ CommutingTuple G 3 where
  toFun := toTuple
  invFun := ofTuple
  left_inv := ofTuple_toTuple
  right_inv := toTuple_ofTuple

/-- A displayed simultaneous conjugation between two three-torus holonomy
triples. -/
structure SimultaneousConjugation (G : Type u) [Group G]
    (left right : CommutingTriple G) where
  conjugator : G
  conjugates_first : right.first = conjugator * left.first * conjugator⁻¹
  conjugates_second : right.second = conjugator * left.second * conjugator⁻¹
  conjugates_third : right.third = conjugator * left.third * conjugator⁻¹

/-- Convert displayed triple conjugation into the uniform `Fin 3` tuple
conjugation relation. -/
def SimultaneousConjugation.toTuple {G : Type u} [Group G]
    {left right : CommutingTriple G}
    (h : SimultaneousConjugation G left right) :
    CommutingTuple.SimultaneousConjugation G 3 (toTuple left) (toTuple right) where
  conjugator := h.conjugator
  conjugates := by
    intro i
    fin_cases i <;>
      simp [CommutingTriple.toTuple, h.conjugates_first, h.conjugates_second,
        h.conjugates_third]

/-- Convert a uniform `Fin 3` tuple conjugation into displayed triple
conjugation. -/
def SimultaneousConjugation.ofTuple {G : Type u} [Group G]
    {left right : CommutingTuple G 3}
    (h : CommutingTuple.SimultaneousConjugation G 3 left right) :
    SimultaneousConjugation G (ofTuple left) (ofTuple right) where
  conjugator := h.conjugator
  conjugates_first := by
    simpa [CommutingTriple.ofTuple] using h.conjugates 0
  conjugates_second := by
    simpa [CommutingTriple.ofTuple] using h.conjugates 1
  conjugates_third := by
    simpa [CommutingTriple.ofTuple] using h.conjugates 2

/-- Displayed triple conjugation and uniform `Fin 3` tuple conjugation carry the
same nonabelian gauge equivalence relation. -/
theorem simultaneousConjugation_toTuple_nonempty_iff {G : Type u} [Group G]
    (left right : CommutingTriple G) :
    Nonempty (SimultaneousConjugation G left right) ↔
      Nonempty
        (CommutingTuple.SimultaneousConjugation G 3 (toTuple left) (toTuple right)) := by
  constructor
  · intro h
    rcases h with ⟨h⟩
    exact ⟨h.toTuple⟩
  · intro h
    rcases h with ⟨h⟩
    exact ⟨by
      simpa using SimultaneousConjugation.ofTuple h⟩

theorem simultaneouslyConjugate_refl (G : Type u) [Group G]
    (triple : CommutingTriple G) :
    Nonempty (SimultaneousConjugation G triple triple) := by
  refine ⟨⟨1, ?_, ?_, ?_⟩⟩ <;> simp

theorem simultaneouslyConjugate_symm (G : Type u) [Group G]
    {left right : CommutingTriple G}
    (h : Nonempty (SimultaneousConjugation G left right)) :
    Nonempty (SimultaneousConjugation G right left) := by
  rcases h with ⟨h⟩
  refine ⟨⟨h.conjugator⁻¹, ?_, ?_, ?_⟩⟩
  · rw [h.conjugates_first]
    group
  · rw [h.conjugates_second]
    group
  · rw [h.conjugates_third]
    group

theorem simultaneouslyConjugate_trans (G : Type u) [Group G]
    {a b c : CommutingTriple G}
    (hab : Nonempty (SimultaneousConjugation G a b))
    (hbc : Nonempty (SimultaneousConjugation G b c)) :
    Nonempty (SimultaneousConjugation G a c) := by
  rcases hab with ⟨hab⟩
  rcases hbc with ⟨hbc⟩
  refine ⟨⟨hbc.conjugator * hab.conjugator, ?_, ?_, ?_⟩⟩
  · rw [hbc.conjugates_first, hab.conjugates_first]
    group
  · rw [hbc.conjugates_second, hab.conjugates_second]
    group
  · rw [hbc.conjugates_third, hab.conjugates_third]
    group

/-- Setoid quotienting displayed three-torus holonomy triples by simultaneous
conjugation. -/
def conjugationSetoid (G : Type u) [Group G] :
    Setoid (CommutingTriple G) where
  r := fun left right => Nonempty (SimultaneousConjugation G left right)
  iseqv :=
    ⟨ simultaneouslyConjugate_refl G,
      by
        intro left right h
        exact simultaneouslyConjugate_symm G h,
      by
        intro a b c hab hbc
        exact simultaneouslyConjugate_trans G hab hbc ⟩

end CommutingTriple

namespace CommutingTuple

/-- Equivalence from uniform `Fin 3` commuting tuples to displayed holonomy
triples for the three spatial cycles of `T³`. -/
noncomputable def t3EquivCommutingTriple (G : Type u) [Group G] :
    CommutingTuple G 3 ≃ CommutingTriple G :=
  (CommutingTriple.equivCommutingTuple G).symm

theorem t3EquivCommutingTriple_apply {G : Type u} [Group G]
    (tuple : CommutingTuple G 3) :
    let triple := (t3EquivCommutingTriple G) tuple
    triple.first = tuple.generator 0 ∧
      triple.second = tuple.generator 1 ∧
        triple.third = tuple.generator 2 := by
  simp [t3EquivCommutingTriple, CommutingTriple.equivCommutingTuple,
    CommutingTriple.ofTuple]

end CommutingTuple

/-- Classical flat-connection moduli on `Tⁿ` at the holonomy level. -/
def FlatModuli (G : Type u) [Group G] (n : ℕ) : Type u :=
  Quotient (CommutingTuple.conjugationSetoid G n)

/-- Classical flat-connection moduli on the spatial three-torus. -/
abbrev FlatModuliT3 (G : Type u) [Group G] : Type u :=
  FlatModuli G 3

/-- Classical flat-connection moduli on `T³`, presented with displayed
holonomy triples before quotienting by simultaneous conjugation. -/
def FlatModuliT3Triple (G : Type u) [Group G] : Type u :=
  Quotient (CommutingTriple.conjugationSetoid G)

namespace FlatModuliT3Triple

/-- The quotient map from a displayed commuting holonomy triple to the
three-torus flat-moduli carrier. -/
def ofCommutingTriple {G : Type u} [Group G]
    (triple : CommutingTriple G) : FlatModuliT3Triple G :=
  Quotient.mk (CommutingTriple.conjugationSetoid G) triple

end FlatModuliT3Triple

/-- Bridge from project gauge-group records to the flat-torus moduli carrier. -/
def FlatModuli.fromGaugeGroup (gaugeGroup : GaugeGroupData.{u, v, w, x})
    (n : ℕ) : Type u :=
  letI : Group gaugeGroup.Carrier := gaugeGroup.groupStructure
  FlatModuli gaugeGroup.Carrier n

namespace FlatModuli

/-- The quotient map from a commuting holonomy tuple to the classical
flat-connection moduli carrier. -/
def ofCommutingTuple {G : Type u} [Group G] {n : ℕ}
    (tuple : CommutingTuple G n) : FlatModuli G n :=
  Quotient.mk (CommutingTuple.conjugationSetoid G n) tuple

/-- The displayed `T³` triple quotient is equivalent to the uniform `Fin 3`
flat-moduli quotient. -/
noncomputable def t3TripleQuotientEquiv (G : Type u) [Group G] :
    FlatModuliT3Triple G ≃ FlatModuliT3 G where
  toFun :=
    Quotient.map CommutingTriple.toTuple (by
      intro left right h
      rcases h with ⟨h⟩
      exact ⟨h.toTuple⟩)
  invFun :=
    Quotient.map CommutingTriple.ofTuple (by
      intro left right h
      rcases h with ⟨h⟩
      exact ⟨CommutingTriple.SimultaneousConjugation.ofTuple h⟩)
  left_inv := by
    intro moduli
    refine Quotient.inductionOn moduli ?_
    intro triple
    change
      Quotient.mk (CommutingTriple.conjugationSetoid G)
          (CommutingTriple.ofTuple (CommutingTriple.toTuple triple)) =
        Quotient.mk (CommutingTriple.conjugationSetoid G) triple
    simp
  right_inv := by
    intro moduli
    refine Quotient.inductionOn moduli ?_
    intro tuple
    change
      Quotient.mk (CommutingTuple.conjugationSetoid G 3)
          (CommutingTriple.toTuple (CommutingTriple.ofTuple tuple)) =
        Quotient.mk (CommutingTuple.conjugationSetoid G 3) tuple
    simp

/-- For abelian gauge groups, a flat-moduli point has a canonical holonomy
tuple representative because the simultaneous-conjugation relation is equality. -/
noncomputable def abelianRepresentative (G : Type u) [CommGroup G] (n : ℕ) :
    FlatModuli G n -> CommutingTuple G n :=
  Quotient.lift id (by
    intro left right h
    exact CommutingTuple.simultaneouslyConjugate_eq_of_commGroup h)

/-- For abelian gauge groups, classical flat connections on `Tⁿ` are equivalent
to commuting holonomy tuples without any further quotient identification. -/
noncomputable def abelianEquiv (G : Type u) [CommGroup G] (n : ℕ) :
    FlatModuli G n ≃ CommutingTuple G n where
  toFun := abelianRepresentative G n
  invFun := ofCommutingTuple
  left_inv := by
    intro moduli
    refine Quotient.inductionOn moduli ?_
    intro tuple
    rfl
  right_inv := by
    intro tuple
    rfl

/-- For abelian gauge groups, the classical `Tⁿ` flat-moduli carrier is
equivalent to one group element per fundamental cycle. -/
noncomputable def abelianHolonomyEquiv (G : Type u) [CommGroup G] (n : ℕ) :
    FlatModuli G n ≃ (Fin n -> G) :=
  (abelianEquiv G n).trans (CommutingTuple.abelianTupleEquiv G n)

theorem abelianHolonomyEquiv_ofGenerators {G : Type u} [CommGroup G] {n : ℕ}
    (generators : Fin n -> G) :
    abelianHolonomyEquiv G n
        (ofCommutingTuple (CommutingTuple.ofGenerators generators)) =
      generators :=
  rfl

/-- Fintype instance for finite abelian flat-torus moduli, transported from
one holonomy label per torus cycle. -/
noncomputable def abelianFintype (G : Type u) [CommGroup G] [Fintype G]
    (n : ℕ) : Fintype (FlatModuli G n) :=
  Fintype.ofEquiv (Fin n -> G) (abelianHolonomyEquiv G n).symm

/-- For a finite abelian gauge group, raw classical flat connections on `Tⁿ`
are counted by one group element per fundamental cycle. -/
theorem card_abelian (G : Type u) [CommGroup G] [Fintype G] (n : ℕ) :
    letI : Fintype (FlatModuli G n) := abelianFintype G n
    Fintype.card (FlatModuli G n) = Fintype.card G ^ n := by
  letI : Fintype (FlatModuli G n) := abelianFintype G n
  calc
    Fintype.card (FlatModuli G n) = Fintype.card (Fin n -> G) :=
      Fintype.card_congr (abelianHolonomyEquiv G n)
    _ = Fintype.card G ^ Fintype.card (Fin n) := Fintype.card_fun
    _ = Fintype.card G ^ n := by rw [Fintype.card_fin]

/-- Three-torus specialization of the finite abelian flat-moduli count. -/
theorem card_abelianT3 (G : Type u) [CommGroup G] [Fintype G] :
    letI : Fintype (FlatModuliT3 G) := abelianFintype G 3
    Fintype.card (FlatModuliT3 G) = Fintype.card G ^ 3 := by
  letI : Fintype (FlatModuliT3 G) := abelianFintype G 3
  calc
    Fintype.card (FlatModuliT3 G) = Fintype.card (Fin 3 -> G) :=
      Fintype.card_congr (abelianHolonomyEquiv G 3)
    _ = Fintype.card G ^ Fintype.card (Fin 3) := Fintype.card_fun
    _ = Fintype.card G ^ 3 := by rw [Fintype.card_fin]

/-- Functions from the three torus cycles are equivalent to displayed
holonomy triples. -/
noncomputable def fin3FunctionEquivTriple (G : Type u) :
    (Fin 3 -> G) ≃ G × G × G where
  toFun := fun holonomy => (holonomy 0, holonomy 1, holonomy 2)
  invFun := fun triple i =>
    if i = (0 : Fin 3) then triple.1
    else if i = (1 : Fin 3) then triple.2.1
    else triple.2.2
  left_inv := by
    intro holonomy
    funext i
    fin_cases i <;> simp
  right_inv := by
    intro triple
    rcases triple with ⟨g0, g1, g2⟩
    simp

/-- For abelian gauge groups, raw flat moduli on `T³` are equivalent to a
displayed triple of commuting holonomies. -/
noncomputable def abelianT3HolonomyTripleEquiv (G : Type u) [CommGroup G] :
    FlatModuliT3 G ≃ G × G × G :=
  (abelianHolonomyEquiv G 3).trans (fin3FunctionEquivTriple G)

/-- The displayed abelian `T³` holonomy tuple maps to its three generators. -/
theorem abelianT3HolonomyTripleEquiv_ofGenerators {G : Type u} [CommGroup G]
    (g0 g1 g2 : G) :
    abelianT3HolonomyTripleEquiv G
        (ofCommutingTuple
          (CommutingTuple.ofGenerators
            (fun i : Fin 3 =>
              if i = (0 : Fin 3) then g0
              else if i = (1 : Fin 3) then g1
              else g2))) =
      (g0, g1, g2) := by
  simp [abelianT3HolonomyTripleEquiv, fin3FunctionEquivTriple,
    abelianHolonomyEquiv_ofGenerators]

theorem ofCommutingTuple_eq_iff_eq_of_commGroup {G : Type u} [CommGroup G]
    {n : ℕ} {left right : CommutingTuple G n} :
    ofCommutingTuple left = ofCommutingTuple right ↔ left = right := by
  constructor
  · intro h
    have hrepresentatives :=
      congrArg (abelianRepresentative G n) h
    simpa [ofCommutingTuple, abelianRepresentative] using hrepresentatives
  · intro h
    rw [h]

end FlatModuli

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

/-- A concrete rank-labeled quantum sector carrier over one classical flat
connection.

This construction is deliberately modest: it supplies the finite quantum label
set `Fin gaugeRank` and records that every such quantum label projects to the
same displayed classical flat-connection point.  A paper-specific source
boundary must still justify that this is the physically relevant sector model. -/
def rankLabeledAt {G : Type u} [Group G] {n : ℕ}
    (classicalBase : FlatModuli G n) (gaugeRank : ℕ)
    (support : PhysicsLogic.PaperLogic.SupportId) :
    QuantizedVacuumSector.{u, 0} G n where
  Sector := Fin gaugeRank
  classicalFlatConnection := fun _ => classicalBase
  support := support

theorem rankLabeledAt_support {G : Type u} [Group G] {n : ℕ}
    (classicalBase : FlatModuli G n) (gaugeRank : ℕ)
    (support : PhysicsLogic.PaperLogic.SupportId) :
    (rankLabeledAt (G := G) (n := n) classicalBase gaugeRank support).support =
      support :=
  rfl

theorem rankLabeledAt_classicalFlatConnection {G : Type u} [Group G] {n : ℕ}
    (classicalBase : FlatModuli G n) (gaugeRank : ℕ)
    (support : PhysicsLogic.PaperLogic.SupportId)
    (sector : Fin gaugeRank) :
    (rankLabeledAt (G := G) (n := n) classicalBase gaugeRank support).classicalFlatConnection
        sector =
      classicalBase :=
  rfl

/-- A rank-labeled sector whose classical projection is supplied by displayed
`T³` triple-quotient representatives.

Unlike `rankLabeledAt`, this construction does not collapse every quantum
sector to one classical point.  It is still a boundary-facing construction:
the representative list and its physical interpretation must be justified by a
paper-specific sector-count or quantization theorem. -/
noncomputable def rankLabeledByT3TripleModuli {G : Type u} [Group G]
    {gaugeRank : ℕ}
    (representative : Fin gaugeRank -> FlatModuliT3Triple G)
    (support : PhysicsLogic.PaperLogic.SupportId) :
    QuantizedVacuumSector.{u, 0} G 3 where
  Sector := Fin gaugeRank
  classicalFlatConnection :=
    fun label => FlatModuli.t3TripleQuotientEquiv G (representative label)
  support := support

theorem rankLabeledByT3TripleModuli_support {G : Type u} [Group G]
    {gaugeRank : ℕ}
    (representative : Fin gaugeRank -> FlatModuliT3Triple G)
    (support : PhysicsLogic.PaperLogic.SupportId) :
    (rankLabeledByT3TripleModuli
      (G := G) representative support).support = support :=
  rfl

theorem rankLabeledByT3TripleModuli_classicalFlatConnection
    {G : Type u} [Group G] {gaugeRank : ℕ}
    (representative : Fin gaugeRank -> FlatModuliT3Triple G)
    (support : PhysicsLogic.PaperLogic.SupportId)
    (sector : Fin gaugeRank) :
    (rankLabeledByT3TripleModuli
      (G := G) representative support).classicalFlatConnection sector =
      FlatModuli.t3TripleQuotientEquiv G (representative sector) :=
  rfl

end QuantizedVacuumSector

/-- Gauge-rank labels for a finite quantized flat-torus vacuum sector.

The equivalence records the paper-facing assertion that the relevant quantum
sector carrier is indexed by the `N` labels of an `SU(N)`-type rank count.  It
is intentionally separate from the raw classical flat-connection quotient. -/
structure GaugeRankSectorLabeling {G : Type u} [Group G] {n : ℕ}
    (sector : QuantizedVacuumSector.{u, v} G n) (gaugeRank : ℕ) where
  sectorEquivGaugeLabels : sector.Sector ≃ Fin gaugeRank
  gaugeRank_positive : 0 < gaugeRank
  support : PhysicsLogic.PaperLogic.SupportId

namespace GaugeRankSectorLabeling

noncomputable def sectorFintype {G : Type u} [Group G] {n gaugeRank : ℕ}
    {sector : QuantizedVacuumSector.{u, v} G n}
    (labeling : GaugeRankSectorLabeling sector gaugeRank) :
    Fintype sector.Sector :=
  Fintype.ofEquiv (Fin gaugeRank) labeling.sectorEquivGaugeLabels.symm

theorem card_eq_gaugeRank {G : Type u} [Group G] {n gaugeRank : ℕ}
    {sector : QuantizedVacuumSector.{u, v} G n}
    (labeling : GaugeRankSectorLabeling sector gaugeRank) :
    letI : Fintype sector.Sector := labeling.sectorFintype
    Fintype.card sector.Sector = gaugeRank := by
  letI : Fintype sector.Sector := labeling.sectorFintype
  calc
    Fintype.card sector.Sector = Fintype.card (Fin gaugeRank) :=
      Fintype.card_congr labeling.sectorEquivGaugeLabels
    _ = gaugeRank := Fintype.card_fin gaugeRank

end GaugeRankSectorLabeling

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

namespace GaugeRankSectorLabeling

noncomputable def toCount {G : Type u} [Group G] {n gaugeRank : ℕ}
    {sector : QuantizedVacuumSector.{u, v} G n}
    (labeling : GaugeRankSectorLabeling sector gaugeRank) :
    QuantizedVacuumSectorCount sector where
  sectorFintype := labeling.sectorFintype
  count := gaugeRank
  count_positive := labeling.gaugeRank_positive
  card_eq_count := labeling.card_eq_gaugeRank
  support := labeling.support

end GaugeRankSectorLabeling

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

/-- A rank-indexed model for a quantized torus vacuum-sector carrier.

This records the paper-facing situation in which a finite quantum sector is
identified with `Fin gaugeRank`, while all quantum sectors may project to the
same classical flat-connection point.  The classical projection law prevents a
rank count from being confused with a cardinality statement about the raw
classical flat-moduli quotient. -/
structure GaugeRankQuantizedVacuumSectorModel {G : Type u} [Group G] {n : ℕ}
    (sector : QuantizedVacuumSector.{u, v} G n) (gaugeRank : ℕ) where
  labeling : GaugeRankSectorLabeling sector gaugeRank
  classicalBase : FlatModuli G n
  classicalProjection_eq_base :
    ∀ sectorLabel : sector.Sector,
      sector.classicalFlatConnection sectorLabel = classicalBase
  support : PhysicsLogic.PaperLogic.SupportId
  labelingSupportMatches : labeling.support = support

namespace GaugeRankQuantizedVacuumSectorModel

def rankLabeledAt {G : Type u} [Group G] {n gaugeRank : ℕ}
    (classicalBase : FlatModuli G n)
    (support : PhysicsLogic.PaperLogic.SupportId)
    (h_rank : 0 < gaugeRank) :
    GaugeRankQuantizedVacuumSectorModel
      (QuantizedVacuumSector.rankLabeledAt
        (G := G) (n := n) classicalBase gaugeRank support)
      gaugeRank where
  labeling :=
    { sectorEquivGaugeLabels := Equiv.refl (Fin gaugeRank)
      gaugeRank_positive := h_rank
      support := support }
  classicalBase := classicalBase
  classicalProjection_eq_base := by
    intro sector
    exact QuantizedVacuumSector.rankLabeledAt_classicalFlatConnection
      classicalBase gaugeRank support sector
  support := support
  labelingSupportMatches := rfl

noncomputable def toCount {G : Type u} [Group G] {n gaugeRank : ℕ}
    {sector : QuantizedVacuumSector.{u, v} G n}
    (model : GaugeRankQuantizedVacuumSectorModel sector gaugeRank) :
    QuantizedVacuumSectorCount sector :=
  model.labeling.toCount

theorem rank_positive {G : Type u} [Group G] {n gaugeRank : ℕ}
    {sector : QuantizedVacuumSector.{u, v} G n}
    (model : GaugeRankQuantizedVacuumSectorModel sector gaugeRank) :
    0 < gaugeRank :=
  model.labeling.gaugeRank_positive

theorem card_eq_gaugeRank {G : Type u} [Group G] {n gaugeRank : ℕ}
    {sector : QuantizedVacuumSector.{u, v} G n}
    (model : GaugeRankQuantizedVacuumSectorModel sector gaugeRank) :
    letI : Fintype sector.Sector := model.toCount.sectorFintype
    Fintype.card sector.Sector = gaugeRank := by
  letI : Fintype sector.Sector := model.toCount.sectorFintype
  exact model.labeling.card_eq_gaugeRank

theorem count_eq_gaugeRank {G : Type u} [Group G] {n gaugeRank : ℕ}
    {sector : QuantizedVacuumSector.{u, v} G n}
    (model : GaugeRankQuantizedVacuumSectorModel sector gaugeRank) :
    model.toCount.count = gaugeRank :=
  rfl

theorem count_support_eq_model {G : Type u} [Group G] {n gaugeRank : ℕ}
    {sector : QuantizedVacuumSector.{u, v} G n}
    (model : GaugeRankQuantizedVacuumSectorModel sector gaugeRank) :
    model.toCount.support = model.support :=
  model.labelingSupportMatches

theorem sector_nonempty {G : Type u} [Group G] {n gaugeRank : ℕ}
    {sector : QuantizedVacuumSector.{u, v} G n}
    (model : GaugeRankQuantizedVacuumSectorModel sector gaugeRank) :
    Nonempty sector.Sector :=
  model.toCount.sector_nonempty

end GaugeRankQuantizedVacuumSectorModel

/-- A rank-indexed `T³` sector model with displayed representatives in the raw
commuting-triple quotient.

This is the interface needed before a Witten-style `SU(N)` count can become
contentful: labels are tied to points of `FlatModuliT3Triple`, rather than only
to a bare cardinality or a constant classical projection. -/
structure GaugeRankT3ClassicalRepresentativeModel {G : Type u} [Group G]
    (sector : QuantizedVacuumSector.{u, v} G 3) (gaugeRank : ℕ) where
  labeling : GaugeRankSectorLabeling sector gaugeRank
  representative : Fin gaugeRank -> FlatModuliT3Triple G
  classicalProjection_eq_representative :
    ∀ sectorLabel : sector.Sector,
      sector.classicalFlatConnection sectorLabel =
        FlatModuli.t3TripleQuotientEquiv G
          (representative (labeling.sectorEquivGaugeLabels sectorLabel))
  support : PhysicsLogic.PaperLogic.SupportId
  labelingSupportMatches : labeling.support = support

namespace GaugeRankT3ClassicalRepresentativeModel

noncomputable def ofRepresentatives {G : Type u} [Group G] {gaugeRank : ℕ}
    (representative : Fin gaugeRank -> FlatModuliT3Triple G)
    (support : PhysicsLogic.PaperLogic.SupportId)
    (h_rank : 0 < gaugeRank) :
    GaugeRankT3ClassicalRepresentativeModel
      (QuantizedVacuumSector.rankLabeledByT3TripleModuli
        (G := G) representative support)
      gaugeRank where
  labeling :=
    { sectorEquivGaugeLabels := Equiv.refl (Fin gaugeRank)
      gaugeRank_positive := h_rank
      support := support }
  representative := representative
  classicalProjection_eq_representative := by
    intro sector
    exact QuantizedVacuumSector.rankLabeledByT3TripleModuli_classicalFlatConnection
      representative support sector
  support := support
  labelingSupportMatches := rfl

noncomputable def toCount {G : Type u} [Group G] {gaugeRank : ℕ}
    {sector : QuantizedVacuumSector.{u, v} G 3}
    (model : GaugeRankT3ClassicalRepresentativeModel sector gaugeRank) :
    QuantizedVacuumSectorCount sector :=
  model.labeling.toCount

theorem rank_positive {G : Type u} [Group G] {gaugeRank : ℕ}
    {sector : QuantizedVacuumSector.{u, v} G 3}
    (model : GaugeRankT3ClassicalRepresentativeModel sector gaugeRank) :
    0 < gaugeRank :=
  model.labeling.gaugeRank_positive

theorem card_eq_gaugeRank {G : Type u} [Group G] {gaugeRank : ℕ}
    {sector : QuantizedVacuumSector.{u, v} G 3}
    (model : GaugeRankT3ClassicalRepresentativeModel sector gaugeRank) :
    letI : Fintype sector.Sector := model.toCount.sectorFintype
    Fintype.card sector.Sector = gaugeRank := by
  letI : Fintype sector.Sector := model.toCount.sectorFintype
  exact model.labeling.card_eq_gaugeRank

theorem count_support_eq_model {G : Type u} [Group G] {gaugeRank : ℕ}
    {sector : QuantizedVacuumSector.{u, v} G 3}
    (model : GaugeRankT3ClassicalRepresentativeModel sector gaugeRank) :
    model.toCount.support = model.support :=
  model.labelingSupportMatches

theorem classicalProjection_eq_tripleRepresentative {G : Type u} [Group G]
    {gaugeRank : ℕ} {sector : QuantizedVacuumSector.{u, v} G 3}
    (model : GaugeRankT3ClassicalRepresentativeModel sector gaugeRank)
    (sectorLabel : sector.Sector) :
    sector.classicalFlatConnection sectorLabel =
      FlatModuli.t3TripleQuotientEquiv G
        (model.representative
          (model.labeling.sectorEquivGaugeLabels sectorLabel)) :=
  model.classicalProjection_eq_representative sectorLabel

end GaugeRankT3ClassicalRepresentativeModel

/-- A refined sector model for paper arguments that explicitly claim the
quantum labels are resolved by distinct classical flat-connection supports.

This is intentionally separate from `QuantizedVacuumSector` and from the
rank-labeled constant-projection helper: many legitimate quantum sector
models have degeneracies or supplied labels over the same classical point. -/
structure ClassicallyResolvedQuantizedVacuumSectorModel
    {G : Type u} [Group G] {n : ℕ}
    (sector : QuantizedVacuumSector.{u, v} G n) (gaugeRank : ℕ) where
  labeling : GaugeRankSectorLabeling sector gaugeRank
  representative : Fin gaugeRank -> FlatModuli G n
  classicalProjection_eq_representative :
    ∀ sectorLabel : sector.Sector,
      sector.classicalFlatConnection sectorLabel =
        representative (labeling.sectorEquivGaugeLabels sectorLabel)
  representative_injective : Function.Injective representative
  support : PhysicsLogic.PaperLogic.SupportId
  labelingSupportMatches : labeling.support = support

namespace ClassicallyResolvedQuantizedVacuumSectorModel

noncomputable def toCount {G : Type u} [Group G] {n gaugeRank : ℕ}
    {sector : QuantizedVacuumSector.{u, v} G n}
    (model : ClassicallyResolvedQuantizedVacuumSectorModel sector gaugeRank) :
    QuantizedVacuumSectorCount sector :=
  model.labeling.toCount

theorem card_eq_gaugeRank {G : Type u} [Group G] {n gaugeRank : ℕ}
    {sector : QuantizedVacuumSector.{u, v} G n}
    (model : ClassicallyResolvedQuantizedVacuumSectorModel sector gaugeRank) :
    letI : Fintype sector.Sector := model.toCount.sectorFintype
    Fintype.card sector.Sector = gaugeRank := by
  letI : Fintype sector.Sector := model.toCount.sectorFintype
  exact model.labeling.card_eq_gaugeRank

theorem classicalProjection_eq_representative_label
    {G : Type u} [Group G] {n gaugeRank : ℕ}
    {sector : QuantizedVacuumSector.{u, v} G n}
    (model : ClassicallyResolvedQuantizedVacuumSectorModel sector gaugeRank)
    (sectorLabel : sector.Sector) :
    sector.classicalFlatConnection sectorLabel =
      model.representative
        (model.labeling.sectorEquivGaugeLabels sectorLabel) :=
  model.classicalProjection_eq_representative sectorLabel

theorem label_eq_of_classicalProjection_eq
    {G : Type u} [Group G] {n gaugeRank : ℕ}
    {sector : QuantizedVacuumSector.{u, v} G n}
    (model : ClassicallyResolvedQuantizedVacuumSectorModel sector gaugeRank)
    {left right : sector.Sector}
    (h :
      sector.classicalFlatConnection left =
        sector.classicalFlatConnection right) :
    model.labeling.sectorEquivGaugeLabels left =
      model.labeling.sectorEquivGaugeLabels right := by
  apply model.representative_injective
  calc
    model.representative (model.labeling.sectorEquivGaugeLabels left) =
        sector.classicalFlatConnection left :=
      (model.classicalProjection_eq_representative left).symm
    _ = sector.classicalFlatConnection right := h
    _ = model.representative (model.labeling.sectorEquivGaugeLabels right) :=
      model.classicalProjection_eq_representative right

theorem sector_eq_of_classicalProjection_eq
    {G : Type u} [Group G] {n gaugeRank : ℕ}
    {sector : QuantizedVacuumSector.{u, v} G n}
    (model : ClassicallyResolvedQuantizedVacuumSectorModel sector gaugeRank)
    {left right : sector.Sector}
    (h :
      sector.classicalFlatConnection left =
        sector.classicalFlatConnection right) :
    left = right :=
  model.labeling.sectorEquivGaugeLabels.injective
    (model.label_eq_of_classicalProjection_eq h)

end ClassicallyResolvedQuantizedVacuumSectorModel

/-- Boundary between raw flat-torus holonomy moduli and a finite quantized
vacuum-sector rank model.

The raw classical carrier is the quotient of commuting holonomy tuples by
simultaneous conjugation.  The finite `gaugeRank` count belongs to the
quantized sector model and must be supported by a separate quantization/count
boundary. -/
structure FlatTorusQuantizedVacuumSectorBoundary {G : Type u} [Group G] {n : ℕ}
    (sector : QuantizedVacuumSector.{u, v} G n) (gaugeRank : ℕ) where
  classicalHolonomyCarrier : Type u
  classicalHolonomyCarrier_eq :
    classicalHolonomyCarrier = CommutingTuple G n
  classicalModuliCarrier : Type u
  classicalModuliCarrier_eq :
    classicalModuliCarrier = FlatModuli G n
  rankModel : GaugeRankQuantizedVacuumSectorModel sector gaugeRank
  rawClassicalModuliSupport : PhysicsLogic.PaperLogic.SupportId
  quantizationSupport : PhysicsLogic.PaperLogic.SupportId
  rankCountSupport : PhysicsLogic.PaperLogic.SupportId
  supportDependencies : List PhysicsLogic.PaperLogic.SupportId
  supportDependencies_eq :
    supportDependencies =
      [rawClassicalModuliSupport, quantizationSupport, rankCountSupport]

namespace FlatTorusQuantizedVacuumSectorBoundary

theorem classicalHolonomyCarrier_eq_commutingTuple
    {G : Type u} [Group G] {n gaugeRank : ℕ}
    {sector : QuantizedVacuumSector.{u, v} G n}
    (boundary : FlatTorusQuantizedVacuumSectorBoundary sector gaugeRank) :
    boundary.classicalHolonomyCarrier = CommutingTuple G n :=
  boundary.classicalHolonomyCarrier_eq

theorem classicalModuliCarrier_eq_flatModuli
    {G : Type u} [Group G] {n gaugeRank : ℕ}
    {sector : QuantizedVacuumSector.{u, v} G n}
    (boundary : FlatTorusQuantizedVacuumSectorBoundary sector gaugeRank) :
    boundary.classicalModuliCarrier = FlatModuli G n :=
  boundary.classicalModuliCarrier_eq

theorem rankModel_card_eq_gaugeRank
    {G : Type u} [Group G] {n gaugeRank : ℕ}
    {sector : QuantizedVacuumSector.{u, v} G n}
    (boundary : FlatTorusQuantizedVacuumSectorBoundary sector gaugeRank) :
    letI : Fintype sector.Sector := boundary.rankModel.toCount.sectorFintype
    Fintype.card sector.Sector = gaugeRank :=
  boundary.rankModel.card_eq_gaugeRank

theorem rankModel_classicalProjection_eq_base
    {G : Type u} [Group G] {n gaugeRank : ℕ}
    {sector : QuantizedVacuumSector.{u, v} G n}
    (boundary : FlatTorusQuantizedVacuumSectorBoundary sector gaugeRank) :
    ∀ sectorLabel : sector.Sector,
      sector.classicalFlatConnection sectorLabel =
        boundary.rankModel.classicalBase :=
  boundary.rankModel.classicalProjection_eq_base

theorem supportDependencies_eq_declared
    {G : Type u} [Group G] {n gaugeRank : ℕ}
    {sector : QuantizedVacuumSector.{u, v} G n}
    (boundary : FlatTorusQuantizedVacuumSectorBoundary sector gaugeRank) :
    boundary.supportDependencies =
      [ boundary.rawClassicalModuliSupport,
        boundary.quantizationSupport,
        boundary.rankCountSupport ] :=
  boundary.supportDependencies_eq

end FlatTorusQuantizedVacuumSectorBoundary

end PhysicsLogic.QFT.GaugeTheory
