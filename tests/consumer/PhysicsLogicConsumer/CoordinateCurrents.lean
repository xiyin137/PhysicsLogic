import PhysicsLogic.Framework.Conservation
import Mathlib.Tactic

/-!
A one-space, one-time transport example, independent of either paper's
variational or gravitational construction. The density 1+(x-2t)^2 travels
with velocity 2. A second profile includes uniform production. These tests
use only the shared current API, not paper modules or canned witnesses.
-/

set_option autoImplicit false

namespace PhysicsLogicConsumer.CoordinateCurrents

open PhysicsLogic.Framework.CoordinateCurrent
open scoped BigOperators

noncomputable def density (point : Point 2) : ℝ := 1 + (point 0 - 2 * point 1) ^ 2
noncomputable def transport : Current 2 := fun point => ![2 * density point, density point]
def future : Set (Point 2) := {point | 0 ≤ point 1}

theorem density_is_positive (point : Point 2) : 0 < density point := by
  dsimp [density]
  positivity

theorem transport_is_regular (point : Point 2) : RegularAt transport point := by
  intro axis
  fin_cases axis
  · change DifferentiableAt ℝ (fun value : ℝ => 2 * (1 + (value - 2 * point 1) ^ 2)) (point 0)
    fun_prop
  · change DifferentiableAt ℝ (fun value : ℝ => 1 + (point 0 - 2 * value) ^ 2) (point 1)
    fun_prop

theorem transport_has_zero_source (point : Point 2) : divergence transport point = 0 := by
  simp only [divergence, Fin.sum_univ_two]
  change deriv (fun value : ℝ => 2 * (1 + (value - 2 * point 1) ^ 2)) (point 0) +
    deriv (fun value : ℝ => 1 + (point 0 - 2 * value) ^ 2) (point 1) = 0
  have spatial : HasDerivAt (fun value : ℝ => 2 * (1 + (value - 2 * point 1) ^ 2))
      (4 * (point 0 - 2 * point 1)) (point 0) := by
    convert ((((hasDerivAt_id (point 0)).sub_const (2 * point 1)).pow 2).const_add 1).const_mul 2 using 1
    simp
    ring
  have temporal : HasDerivAt (fun value : ℝ => 1 + (point 0 - 2 * value) ^ 2)
      (-4 * (point 0 - 2 * point 1)) (point 1) := by
    convert ((((hasDerivAt_id (point 1)).const_mul 2).const_sub (point 0)).pow 2).const_add 1 using 1
    simp
    ring
  rw [spatial.deriv, temporal.deriv]
  ring

theorem library_derives_local_transport_balance : NonvacuousLocalBalance transport Set.univ :=
  nonvacuous_balance_of_vanishing_source transport (fun _ => 0) Set.univ (by decide)
    Set.univ_nonempty (fun point _ => ⟨transport_is_regular point, transport_has_zero_source point⟩)
    (fun _ _ => rfl)

theorem library_restricts_the_same_transport_to_future : NonvacuousLocalBalance transport future :=
  nonvacuous_balance_restricts_to_inhabited_domain transport Set.univ future
    library_derives_local_transport_balance (Set.subset_univ _)
    ⟨![0, 0], by norm_num [future]⟩

theorem local_transport_balance_does_not_fix_density_at_a_location :
    NonvacuousLocalBalance transport future ∧
      transport ![0, 0] 1 = 1 ∧ transport ![0, 1] 1 = 5 := by
  refine ⟨library_restricts_the_same_transport_to_future, ?_, ?_⟩ <;>
    norm_num [transport, density]

noncomputable def producedDensity (point : Point 2) : ℝ := density point + point 1
noncomputable def producing : Current 2 := fun point => ![2 * producedDensity point, producedDensity point]

theorem produced_density_is_positive_in_future (point : Point 2) (inside : point ∈ future) :
    0 < producedDensity point := by
  exact add_pos_of_pos_of_nonneg (density_is_positive point) inside

theorem producing_is_regular (point : Point 2) : RegularAt producing point := by
  intro axis
  fin_cases axis
  · change DifferentiableAt ℝ
      (fun value : ℝ => 2 * (1 + (value - 2 * point 1) ^ 2 + point 1)) (point 0)
    fun_prop
  · change DifferentiableAt ℝ
      (fun value : ℝ => 1 + (point 0 - 2 * value) ^ 2 + value) (point 1)
    fun_prop

theorem producing_has_unit_source (point : Point 2) : divergence producing point = 1 := by
  simp only [divergence, Fin.sum_univ_two]
  change deriv (fun value : ℝ => 2 * (1 + (value - 2 * point 1) ^ 2 + point 1)) (point 0) +
    deriv (fun value : ℝ => 1 + (point 0 - 2 * value) ^ 2 + value) (point 1) = 1
  have spatial : HasDerivAt (fun value : ℝ => 2 * (1 + (value - 2 * point 1) ^ 2 + point 1))
      (4 * (point 0 - 2 * point 1)) (point 0) := by
    have base := (((hasDerivAt_id (point 0)).sub_const (2 * point 1)).pow 2).const_add 1
    convert (base.add_const (point 1)).const_mul 2 using 1
    simp
    ring
  have temporal : HasDerivAt (fun value : ℝ => 1 + (point 0 - 2 * value) ^ 2 + value)
      (-4 * (point 0 - 2 * point 1) + 1) (point 1) := by
    have base := ((((hasDerivAt_id (point 1)).const_mul 2).const_sub (point 0)).pow 2).const_add 1
    convert base.add (hasDerivAt_id (point 1)) using 1
    simp
    ring
  rw [spatial.deriv, temporal.deriv]
  ring

theorem library_separates_uniform_production_from_conservation :
    SourceBalanceOn producing (fun _ => 1) future ∧ ¬LocalBalanceOn producing future := by
  have balance : SourceBalanceOn producing (fun _ => 1) future :=
    fun point _ => ⟨producing_is_regular point, producing_has_unit_source point⟩
  refine ⟨balance, ?_⟩
  exact nonzero_source_excludes_local_balance producing (fun _ => 1) future balance
    ![0, 0] (by norm_num [future]) (by norm_num)

noncomputable def background : Current 2 := fun _ => ![2, 1]
noncomputable def pulse : Current 2 := fun point axis => transport point axis - background point axis

theorem background_is_regular (point : Point 2) : RegularAt background point := by
  intro axis
  exact differentiableAt_const _

theorem background_has_zero_divergence (point : Point 2) : divergence background point = 0 := by
  simp [divergence, coordinateDerivative, background]

theorem library_subtracts_the_background_current (point : Point 2) :
    RegularAt pulse point ∧ divergence pulse point = 0 := by
  refine ⟨regular_sub transport background point (transport_is_regular point) (background_is_regular point), ?_⟩
  rw [show pulse = (fun point axis => transport point axis - background point axis) from rfl]
  rw [divergence_sub transport background point (transport_is_regular point) (background_is_regular point),
    transport_has_zero_source, background_has_zero_divergence, sub_self]

theorem library_derives_pulse_balance : NonvacuousLocalBalance pulse future :=
  nonvacuous_balance_of_local_balance pulse future (by decide) ⟨![0, 0], by norm_num [future]⟩
    (fun point _ => library_subtracts_the_background_current point)

end PhysicsLogicConsumer.CoordinateCurrents
