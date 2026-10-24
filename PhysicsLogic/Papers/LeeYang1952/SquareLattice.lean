import PhysicsLogic.Papers.LeeYang1952.Coexistence
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Square-Lattice Applicability of the Exact Input

Part II, p. 412, section III and footnote 4. Coordinates determine actual
nearest-neighbor bonds, not merely a coordination number or a lattice label.
Finite rectangular representatives may have free or periodic boundaries in
either direction. Both lengths must grow in the thermodynamic limit.
These representatives specify the imported calculation's domain; neither
boundary independence nor the exact solution is proved by the geometry.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace PhysicsLogic.Papers.LeeYang1952.SquareLattice

open SpinGasDictionary Filter Topology

universe u

structure Geometry (Site : Type u) where
  rows : ℕ
  columns : ℕ
  periodicRows : Bool
  periodicColumns : Bool
  coordinate : Site ≃ Fin rows × Fin columns

def axisAdjacent {length : ℕ} (periodic : Bool) (first second : Fin length) : Prop :=
  first.val + 1 = second.val ∨ second.val + 1 = first.val ∨
    (periodic = true ∧
      ((first.val = 0 ∧ second.val + 1 = length) ∨
       (second.val = 0 ∧ first.val + 1 = length)))

instance {length : ℕ} (periodic : Bool) (first second : Fin length) :
    Decidable (axisAdjacent periodic first second) := by
  unfold axisAdjacent
  infer_instance

theorem axis_adjacency_is_symmetric {length : ℕ} (periodic : Bool)
    (first second : Fin length) :
    axisAdjacent periodic first second ↔ axisAdjacent periodic second first := by
  unfold axisAdjacent
  tauto

theorem axis_adjacency_has_distinct_endpoints {length : ℕ} (periodic : Bool)
    (nondegenerate : periodic = true → 3 ≤ length) (first second : Fin length)
    (adjacent : axisAdjacent periodic first second) : first ≠ second := by
  intro equal
  subst second
  rcases adjacent with forward | backward | ⟨periodic, wrap⟩
  · omega
  · omega
  · have bound := nondegenerate periodic
    rcases wrap with firstEnd | secondEnd <;> omega

namespace Geometry

variable {Site : Type u} (geometry : Geometry Site)

def LengthsValid : Prop :=
  0 < geometry.rows ∧ 0 < geometry.columns ∧
  (geometry.periodicRows = true → 3 ≤ geometry.rows) ∧
  (geometry.periodicColumns = true → 3 ≤ geometry.columns)

def Adjacent (first second : Site) : Prop :=
  ((geometry.coordinate first).1 = (geometry.coordinate second).1 ∧
    axisAdjacent geometry.periodicColumns (geometry.coordinate first).2 (geometry.coordinate second).2) ∨
  ((geometry.coordinate first).2 = (geometry.coordinate second).2 ∧
    axisAdjacent geometry.periodicRows (geometry.coordinate first).1 (geometry.coordinate second).1)

instance (first second : Site) : Decidable (geometry.Adjacent first second) := by
  unfold Adjacent
  infer_instance

theorem adjacency_is_symmetric (first second : Site) :
    geometry.Adjacent first second ↔ geometry.Adjacent second first := by
  unfold Adjacent
  rw [axis_adjacency_is_symmetric geometry.periodicColumns,
    axis_adjacency_is_symmetric geometry.periodicRows]
  tauto

theorem adjacency_has_distinct_endpoints (valid : geometry.LengthsValid)
    (first second : Site) (adjacent : geometry.Adjacent first second) : first ≠ second := by
  intro equal
  subst second
  rcases adjacent with horizontal | vertical
  · exact axis_adjacency_has_distinct_endpoints _ valid.2.2.2 _ _ horizontal.2 rfl
  · exact axis_adjacency_has_distinct_endpoints _ valid.2.2.1 _ _ vertical.2 rfl

def MatchesBonds (model : FiniteModel Site) : Prop :=
  geometry.LengthsValid ∧ ∀ first second,
    ((first, second) ∈ model.bonds ∨ (second, first) ∈ model.bonds) ↔
      geometry.Adjacent first second

theorem site_count_is_the_coordinate_product [Fintype Site] :
    Fintype.card Site = geometry.rows * geometry.columns := by
  simpa using Fintype.card_congr geometry.coordinate

variable [Fintype Site] [LinearOrder Site]

def orientedBonds : Finset (Site × Site) :=
  Finset.univ.filter (fun bond => bond.1 < bond.2 ∧ geometry.Adjacent bond.1 bond.2)

def buildModel (energy field thermal : ℝ) : FiniteModel Site where
  bonds := geometry.orientedBonds
  bondEnergy := fun _ => energy
  field := field
  thermalEnergy := thermal

theorem the_constructed_model_has_exactly_the_selected_square_bonds
    (valid : geometry.LengthsValid) (energy field thermal : ℝ) :
    geometry.MatchesBonds (geometry.buildModel energy field thermal) := by
  refine ⟨valid, ?_⟩
  intro first second
  simp only [buildModel, orientedBonds, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (forward | backward)
    · exact forward.2
    · exact (geometry.adjacency_is_symmetric _ _).mp backward.2
  · intro adjacent
    rcases lt_or_gt_of_ne (geometry.adjacency_has_distinct_endpoints valid first second adjacent) with forward | backward
    · exact Or.inl ⟨forward, adjacent⟩
    · exact Or.inr ⟨backward, (geometry.adjacency_is_symmetric _ _).mp adjacent⟩

theorem the_constructed_model_is_physical (valid : geometry.LengthsValid)
    (energy field thermal : ℝ) (positive : 0 < thermal) :
    (geometry.buildModel energy field thermal).PhysicalDomain := by
  refine ⟨?_, positive, ?_⟩
  · rw [geometry.site_count_is_the_coordinate_product]
    exact Nat.mul_pos valid.1 valid.2.1
  · intro bond member
    have ordered := (Finset.mem_filter.mp member).2.1
    refine ⟨ne_of_lt ordered, ?_⟩
    intro reversed
    exact (lt_asymm ordered) (Finset.mem_filter.mp reversed).2.1

end Geometry

def canonicalGeometry (rows columns : ℕ) (periodicRows periodicColumns : Bool) :
    Geometry (Fin (rows * columns)) where
  rows := rows
  columns := columns
  periodicRows := periodicRows
  periodicColumns := periodicColumns
  coordinate := finProdFinEquiv.symm

def TwoDimensionalExhaustion {Size : Type*} (family : ThermodynamicFamily Size)
    (geometryAt : (size : Size) → Geometry (Fin (family.siteCount size))) : Prop :=
  (∀ᶠ size in family.sizeFilter, (geometryAt size).MatchesBonds (family.baseModel size)) ∧
  Tendsto (fun size => (geometryAt size).rows) family.sizeFilter atTop ∧
  Tendsto (fun size => (geometryAt size).columns) family.sizeFilter atTop

theorem growth_in_both_coordinate_directions_gives_unbounded_volume {Size : Type*}
    (family : ThermodynamicFamily Size)
    (geometryAt : (size : Size) → Geometry (Fin (family.siteCount size)))
    (exhaustion : TwoDimensionalExhaustion family geometryAt) :
    Tendsto family.siteCount family.sizeFilter atTop := by
  apply tendsto_atTop.mpr
  intro bound
  filter_upwards [(tendsto_atTop.mp exhaustion.2.1) bound,
    (tendsto_atTop.mp exhaustion.2.2) 1] with size rowsBound columnsBound
  have cardinal : family.siteCount size = (geometryAt size).rows * (geometryAt size).columns := by
    simpa using (geometryAt size).site_count_is_the_coordinate_product
  rw [cardinal]
  nlinarith [Nat.mul_le_mul_left (geometryAt size).rows columnsBound]

namespace Countermodels

def threeByThree : Geometry (Fin 9) := canonicalGeometry 3 3 true true

def extraDiagonal : FiniteModel (Fin 9) :=
  { threeByThree.buildModel 1 0 2 with
    bonds := insert (0, 4) threeByThree.orientedBonds }

theorem uniform_positive_interactions_do_not_supply_square_adjacency :
    extraDiagonal.PhysicalDomain ∧ (∀ bond ∈ extraDiagonal.bonds, extraDiagonal.bondEnergy bond = 1) ∧
    ¬threeByThree.MatchesBonds extraDiagonal := by
  refine ⟨?_, by intro bond _; rfl, ?_⟩
  · refine ⟨by norm_num, by norm_num [extraDiagonal, Geometry.buildModel], ?_⟩
    intro bond member
    have ordered : bond.1 < bond.2 := by
      rcases Finset.mem_insert.mp member with equal | normal
      · subst bond
        decide
      · exact (Finset.mem_filter.mp normal).2.1
    refine ⟨ne_of_lt ordered, ?_⟩
    intro reversed
    rcases Finset.mem_insert.mp reversed with equal | normal
    · have first : bond.2 = 0 := congrArg Prod.fst equal
      have second : bond.1 = 4 := congrArg Prod.snd equal
      rw [first, second] at ordered
      exact (by decide : ¬(4 : Fin 9) < 0) ordered
    · exact (lt_asymm ordered) (Finset.mem_filter.mp normal).2.1
  · intro matching
    have adjacent := (matching.2 0 4).mp (Or.inl (by simp [extraDiagonal]))
    exact (by decide : ¬threeByThree.Adjacent 0 4) adjacent

def stripFamily : ThermodynamicFamily ℕ where
  siteCount := fun size => 3 * (size + 3)
  baseModel := fun size => (canonicalGeometry 3 (size + 3) true true).buildModel 1 0 2
  sizeFilter := atTop
  thermalEnergy := 2
  freeEnergyLimit := fun _ => 0

def stripGeometry (size : ℕ) : Geometry (Fin (stripFamily.siteCount size)) :=
  canonicalGeometry 3 (size + 3) true true

theorem strip_is_physical_with_actual_square_bonds :
    stripFamily.PhysicalDomain ∧
    (∀ size, (stripGeometry size).MatchesBonds (stripFamily.baseModel size)) := by
  have lengths : ∀ size, (stripGeometry size).LengthsValid := by
    intro size
    simp [Geometry.LengthsValid, stripGeometry, canonicalGeometry]
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · change (atTop : Filter ℕ).NeBot
      infer_instance
    · apply tendsto_atTop.mpr
      intro bound
      filter_upwards [eventually_ge_atTop bound] with size large
      change bound ≤ 3 * (size + 3)
      omega
    · intro size
      exact ⟨(stripGeometry size).the_constructed_model_is_physical (lengths size) 1 0 2 (by norm_num), rfl⟩
  · intro size
    exact (stripGeometry size).the_constructed_model_has_exactly_the_selected_square_bonds (lengths size) 1 0 2

theorem unbounded_strip_volume_is_not_a_two_dimensional_limit :
    stripFamily.PhysicalDomain ∧
    (∀ size, (stripGeometry size).MatchesBonds (stripFamily.baseModel size)) ∧
    ¬TwoDimensionalExhaustion stripFamily stripGeometry := by
  refine ⟨strip_is_physical_with_actual_square_bonds.1,
    strip_is_physical_with_actual_square_bonds.2, ?_⟩
  intro exhaustion
  letI : stripFamily.sizeFilter.NeBot := strip_is_physical_with_actual_square_bonds.1.1
  have eventual := (tendsto_atTop.mp exhaustion.2.1) 4
  obtain ⟨size, bound⟩ := eventual.exists
  norm_num [stripGeometry, canonicalGeometry] at bound

def squareFamily : ThermodynamicFamily ℕ where
  siteCount := fun size => (size + 3) * (size + 4)
  baseModel := fun size => (canonicalGeometry (size + 3) (size + 4) true true).buildModel 1 0 2
  sizeFilter := atTop
  thermalEnergy := 2
  freeEnergyLimit := fun _ => 0

def squareGeometry (size : ℕ) : Geometry (Fin (squareFamily.siteCount size)) :=
  canonicalGeometry (size + 3) (size + 4) true true

theorem the_growing_rectangles_realize_the_square_lattice_domain :
    squareFamily.PhysicalDomain ∧ TwoDimensionalExhaustion squareFamily squareGeometry := by
  have lengths : ∀ size, (squareGeometry size).LengthsValid := by
    intro size
    simp [Geometry.LengthsValid, squareGeometry, canonicalGeometry]
  have exhaustion : TwoDimensionalExhaustion squareFamily squareGeometry := by
    refine ⟨Eventually.of_forall (fun size =>
      (squareGeometry size).the_constructed_model_has_exactly_the_selected_square_bonds
        (lengths size) 1 0 2), ?_, ?_⟩
    · exact tendsto_add_atTop_nat 3
    · exact tendsto_add_atTop_nat 4
  refine ⟨⟨?_, growth_in_both_coordinate_directions_gives_unbounded_volume
    squareFamily squareGeometry exhaustion, ?_⟩, exhaustion⟩
  · change (atTop : Filter ℕ).NeBot
    infer_instance
  · intro size
    exact ⟨(squareGeometry size).the_constructed_model_is_physical
      (lengths size) 1 0 2 (by norm_num), rfl⟩

def unmatchedMagnetization : Coexistence.MagneticData where
  magnetization := fun _ => 1
  spontaneous := 1
  angularRootDensity := fun _ => 0

theorem square_geometry_does_not_supply_an_unmatched_thermodynamic_readout :
    squareFamily.PhysicalDomain ∧ TwoDimensionalExhaustion squareFamily squareGeometry ∧
    ¬Coexistence.ThermodynamicMagnetizationCalculation squareFamily unmatchedMagnetization := by
  refine ⟨the_growing_rectangles_realize_the_square_lattice_domain.1,
    the_growing_rectangles_realize_the_square_lattice_domain.2, ?_⟩
  intro calculation
  have odd := Coexistence.microscopic_spin_reversal_transports_to_the_nonzero_field_limit
    squareFamily unmatchedMagnetization the_growing_rectangles_realize_the_square_lattice_domain.1 calculation
  have contradiction := odd 1 (by norm_num)
  norm_num [unmatchedMagnetization] at contradiction

end Countermodels

end PhysicsLogic.Papers.LeeYang1952.SquareLattice
