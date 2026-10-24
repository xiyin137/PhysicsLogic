import PhysicsLogic.Framework.ReciprocalTransport
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Formal Logic of Onsager's 1931 Reciprocal Relations, Part I

This module parses the logic of the original Part I paper. It separates
thermodynamic positivity from reciprocal coefficients, chemical equilibrium
from detailed balance, microscopic reversibility from the physical regression
assumption and correlation calculation, and the proved anisotropic heat-conduction result
from the general transport theorem deferred to Part II.

The regression principle occurs as an explicit physical assumption. The
correlation, linearization, transport, dissipation, and variational
calculations occur as named proposition-valued hypotheses with exact outputs.
Lean checks the deductions from those outputs without claiming to reproduce
the calculations.
A source-sensitive shared adapter retains the zero-field heat-fluctuation
derivation rather than only the reciprocal coefficient output.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Onsager1931

open PhysicsLogic.Paradigm.ScaleAndRegime
open PhysicsLogic.Framework.ReciprocalTransport

universe u

/-!
## Actual Dissipation And Variation

Original Part I, pp. 420-425, equations (5.1)-(6.7). The temperature-weighted
resistance pairing is bilinear in admissible heat flows; entropy supply at
fixed temperature is linear. Their difference gives the actual variational
functional. The identity between entropy supply and twice the dissipation
is derived at a constitutive flow, not assumed identically during variation.

Strict dissipation is a separate input from nonnegativity. Spatial integral
representations, regularity, and Green's identity remain explicit mathematical
obligations; no maximum or least-dissipation conclusion is supplied by them.
These variational semantics remain paper-local pending a second independent
primary-paper need for the same inference.
-/

noncomputable section

namespace DissipationFunctional

structure Data (Flow : Type u) [AddCommGroup Flow] [Module Real Flow] where
  resistancePairing : Flow →ₗ[Real] Flow →ₗ[Real] Real
  entropySupply : Flow →ₗ[Real] Real

namespace Data

variable {Flow : Type u} [AddCommGroup Flow] [Module Real Flow]

def ReciprocalAt (data : Data Flow) : Prop :=
  ∀ first second, data.resistancePairing first second = data.resistancePairing second first

def dissipation (data : Data Flow) (flow : Flow) : Real :=
  data.resistancePairing flow flow / 2

def functional (data : Data Flow) (flow : Flow) : Real :=
  data.entropySupply flow - data.dissipation flow

def NonnegativeDissipationAt (data : Data Flow) : Prop :=
  ∀ flow, 0 ≤ data.dissipation flow

def StrictDissipationAt (data : Data Flow) : Prop :=
  ∀ flow, flow ≠ 0 -> 0 < data.dissipation flow

def ConstitutiveAt (data : Data Flow) (physical : Flow) : Prop :=
  ∀ variation, data.entropySupply variation = data.resistancePairing variation physical

def MaximumAt (data : Data Flow) (physical : Flow) : Prop :=
  ∀ trial, data.functional trial ≤ data.functional physical

def UniqueMaximumAt (data : Data Flow) (physical : Flow) : Prop :=
  ∀ trial, trial ≠ physical -> data.functional trial < data.functional physical

def NonvacuousDissipationMaximumAt (data : Data Flow) (physical : Flow) : Prop :=
  physical ≠ 0 ∧ 0 < data.dissipation physical ∧ data.ConstitutiveAt physical ∧
    data.MaximumAt physical ∧ data.UniqueMaximumAt physical ∧
      data.entropySupply physical = 2 * data.dissipation physical

/-- A finite-component realization of the local temperature-weighted pairing.
The physical temperature domain is positive; no extremum is stored. -/
def ofResistance {Axis : Type u} [Fintype Axis] [DecidableEq Axis]
    (temperature : Real) (resistance : Matrix Axis Axis Real) (force : Axis -> Real) :
    Data (Axis -> Real) where
  resistancePairing := temperature⁻¹ • Matrix.toBilin' resistance
  entropySupply := temperature⁻¹ • Matrix.toBilin' (1 : Matrix Axis Axis Real) force

theorem the_finite_pairing_retains_the_resistance_and_temperature
    {Axis : Type u} [Fintype Axis] [DecidableEq Axis]
    (temperature : Real) (resistance : Matrix Axis Axis Real) (force first second : Axis -> Real) :
    (ofResistance temperature resistance force).resistancePairing first second =
      (∑ firstAxis, ∑ secondAxis, first firstAxis * resistance firstAxis secondAxis * second secondAxis) /
        temperature := by
  simp [ofResistance, Matrix.toBilin'_apply, inv_mul_eq_div]

theorem the_finite_entropy_supply_is_the_actual_force_flux_pairing
    {Axis : Type u} [Fintype Axis] [DecidableEq Axis]
    (temperature : Real) (resistance : Matrix Axis Axis Real) (force flow : Axis -> Real) :
    (ofResistance temperature resistance force).entropySupply flow =
      (∑ axis, force axis * flow axis) / temperature := by
  simp [ofResistance, Matrix.toBilin'_apply', dotProduct, inv_mul_eq_div]

theorem the_actual_dissipation_is_quadratic (data : Data Flow) (scale : Real) (flow : Flow) :
    data.dissipation (scale • flow) = scale ^ 2 * data.dissipation flow := by
  simp [dissipation]
  ring

theorem the_actual_functional_variation_retains_both_resistance_orders
    (data : Data Flow) (physical variation : Flow) :
    data.functional (physical + variation) - data.functional physical =
      data.entropySupply variation -
        (data.resistancePairing physical variation + data.resistancePairing variation physical) / 2 -
          data.dissipation variation := by
  simp [functional, dissipation]
  ring

theorem the_dissipation_directional_derivative_uses_the_symmetric_part
    (data : Data Flow) (physical variation : Flow) :
    HasDerivAt (fun scale : Real => data.dissipation (physical + scale • variation))
      ((data.resistancePairing physical variation + data.resistancePairing variation physical) / 2) 0 := by
  have expansion : (fun scale : Real => data.dissipation (physical + scale • variation)) =
      (fun scale => data.dissipation physical +
        scale * ((data.resistancePairing physical variation + data.resistancePairing variation physical) / 2) +
          scale ^ 2 * data.dissipation variation) := by
    funext scale
    simp [dissipation]
    ring
  rw [expansion]
  convert ((hasDerivAt_const 0 (data.dissipation physical)).add
    ((hasDerivAt_id (0 : Real)).mul_const _)).add
      (((hasDerivAt_id (0 : Real)).pow 2).mul_const _) using 1
  simp

theorem reciprocal_constitutive_forces_are_actual_dissipation_derivatives
    (data : Data Flow) (reciprocal : data.ReciprocalAt) (physical : Flow)
    (constitutive : data.ConstitutiveAt physical) (variation : Flow) :
    HasDerivAt (fun scale : Real => data.dissipation (physical + scale • variation))
      (data.entropySupply variation) 0 := by
  convert data.the_dissipation_directional_derivative_uses_the_symmetric_part physical variation using 1
  rw [reciprocal physical variation, constitutive variation]
  ring

theorem reciprocal_resistance_gives_the_actual_potential_gradient
    (data : Data Flow) (reciprocal : data.ReciprocalAt) (flow variation : Flow) :
    HasDerivAt (fun scale : Real => data.dissipation (flow + scale • variation))
      (data.resistancePairing variation flow) 0 := by
  convert data.the_dissipation_directional_derivative_uses_the_symmetric_part flow variation using 1
  rw [reciprocal flow variation]
  ring

theorem the_entropy_identity_holds_at_the_constitutive_flow
    (data : Data Flow) (physical : Flow) (constitutive : data.ConstitutiveAt physical) :
    data.entropySupply physical = 2 * data.dissipation physical := by
  rw [constitutive physical, dissipation]
  ring

theorem reciprocity_and_the_constitutive_equation_give_the_exact_variation_gap
    (data : Data Flow) (reciprocal : data.ReciprocalAt) (physical : Flow)
    (constitutive : data.ConstitutiveAt physical) (variation : Flow) :
    data.functional (physical + variation) = data.functional physical - data.dissipation variation := by
  have expansion := data.the_actual_functional_variation_retains_both_resistance_orders physical variation
  rw [reciprocal physical variation, constitutive variation] at expansion
  linarith

theorem nonnegative_dissipation_makes_the_constitutive_flow_a_maximum
    (data : Data Flow) (reciprocal : data.ReciprocalAt)
    (nonnegative : data.NonnegativeDissipationAt) (physical : Flow)
    (constitutive : data.ConstitutiveAt physical) : data.MaximumAt physical := by
  intro trial
  have gap := data.reciprocity_and_the_constitutive_equation_give_the_exact_variation_gap
    reciprocal physical constitutive (trial - physical)
  rw [add_comm physical, sub_add_cancel] at gap
  linarith [nonnegative (trial - physical)]

theorem strict_dissipation_also_gives_uniqueness
    (data : Data Flow) (reciprocal : data.ReciprocalAt)
    (strict : data.StrictDissipationAt) (physical : Flow)
    (constitutive : data.ConstitutiveAt physical) : data.UniqueMaximumAt physical := by
  intro trial different
  have gap := data.reciprocity_and_the_constitutive_equation_give_the_exact_variation_gap
    reciprocal physical constitutive (trial - physical)
  rw [add_comm physical, sub_add_cancel] at gap
  have positive := strict (trial - physical) (sub_ne_zero.mpr different)
  linarith

theorem strict_dissipation_is_nonnegative (data : Data Flow) (strict : data.StrictDissipationAt) :
    data.NonnegativeDissipationAt := by
  intro flow
  by_cases zero : flow = 0
  · simp [zero, dissipation]
  · exact (strict flow zero).le

theorem an_active_constitutive_flow_has_a_nonvacuous_variational_maximum
    (data : Data Flow) (reciprocal : data.ReciprocalAt)
    (strict : data.StrictDissipationAt) (physical : Flow) (active : physical ≠ 0)
    (constitutive : data.ConstitutiveAt physical) : data.NonvacuousDissipationMaximumAt physical :=
  ⟨active, strict physical active, constitutive,
    data.nonnegative_dissipation_makes_the_constitutive_flow_a_maximum
      reciprocal (data.strict_dissipation_is_nonnegative strict) physical constitutive,
    data.strict_dissipation_also_gives_uniqueness reciprocal strict physical constitutive,
    data.the_entropy_identity_holds_at_the_constitutive_flow physical constitutive⟩

theorem the_physical_entropy_identity_is_not_an_identity_in_varied_flow
    (data : Data Flow) (physical : Flow) (constitutive : data.ConstitutiveAt physical)
    (active : 0 < data.dissipation physical) :
    data.entropySupply physical = 2 * data.dissipation physical ∧
      data.entropySupply ((2 : Real) • physical) ≠ 2 * data.dissipation ((2 : Real) • physical) := by
  have physicalIdentity := data.the_entropy_identity_holds_at_the_constitutive_flow physical constitutive
  refine ⟨physicalIdentity, ?_⟩
  simp only [map_smul, smul_eq_mul, data.the_actual_dissipation_is_quadratic, physicalIdentity]
  nlinarith

theorem substituting_the_physical_identity_before_variation_loses_the_maximum
    (data : Data Flow) (physical : Flow) (active : 0 < data.dissipation physical) :
    data.dissipation physical < data.dissipation ((2 : Real) • physical) := by
  rw [data.the_actual_dissipation_is_quadratic]
  nlinarith

end Data

/-!
Finite-component controls of the source's variational logic. The coupled,
nonsymmetric, and degenerate resistance matrices are constructed diagnostics,
not fitted crystals or continuum realizations of Green's identity. They use
actual force-flux pairings and quadratic functionals, with no extremum flags.
-/
namespace Countermodels

def reciprocal : Data (Fin 2 -> Real) :=
  Data.ofResistance 2 !![2, 1; 1, 2] ![4, 5]

def physical : Fin 2 -> Real := ![1, 2]

theorem the_coupled_resistance_has_an_actual_temperature_weighted_pairing
    (first second : Fin 2 -> Real) :
    reciprocal.resistancePairing first second =
      (2 * first 0 * second 0 + first 0 * second 1 + first 1 * second 0 +
        2 * first 1 * second 1) / 2 := by
  rw [reciprocal, Data.the_finite_pairing_retains_the_resistance_and_temperature]
  simp [Fin.sum_univ_two]
  ring

theorem the_coupled_dissipation_and_entropy_supply_are_computed (flow : Fin 2 -> Real) :
    reciprocal.dissipation flow = ((flow 0 + flow 1) ^ 2 + flow 0 ^ 2 + flow 1 ^ 2) / 4 ∧
      reciprocal.entropySupply flow = (4 * flow 0 + 5 * flow 1) / 2 := by
  constructor
  · rw [Data.dissipation, the_coupled_resistance_has_an_actual_temperature_weighted_pairing]
    ring
  · rw [reciprocal, Data.the_finite_entropy_supply_is_the_actual_force_flux_pairing]
    simp [Fin.sum_univ_two]

theorem the_coupled_resistance_is_reciprocal_and_strictly_dissipative :
    reciprocal.ReciprocalAt ∧ reciprocal.StrictDissipationAt := by
  constructor
  · intro first second
    rw [the_coupled_resistance_has_an_actual_temperature_weighted_pairing,
      the_coupled_resistance_has_an_actual_temperature_weighted_pairing]
    ring
  · intro flow active
    rw [(the_coupled_dissipation_and_entropy_supply_are_computed flow).1]
    have nonzero : flow 0 ≠ 0 ∨ flow 1 ≠ 0 := by
      by_contra none
      push_neg at none
      apply active
      funext axis
      fin_cases axis <;> simp [none.1, none.2]
    rcases nonzero with first | second
    · nlinarith [sq_pos_of_ne_zero first, sq_nonneg (flow 1), sq_nonneg (flow 0 + flow 1)]
    · nlinarith [sq_pos_of_ne_zero second, sq_nonneg (flow 0), sq_nonneg (flow 0 + flow 1)]

theorem the_selected_coupled_flow_satisfies_the_actual_constitutive_equation :
    reciprocal.ConstitutiveAt physical := by
  intro variation
  rw [(the_coupled_dissipation_and_entropy_supply_are_computed variation).2,
    the_coupled_resistance_has_an_actual_temperature_weighted_pairing]
  simp [physical]
  ring

theorem the_computed_coupled_flow_has_a_nonvacuous_unique_maximum :
    reciprocal.NonvacuousDissipationMaximumAt physical := by
  apply reciprocal.an_active_constitutive_flow_has_a_nonvacuous_variational_maximum
    the_coupled_resistance_is_reciprocal_and_strictly_dissipative.1
    the_coupled_resistance_is_reciprocal_and_strictly_dissipative.2 physical
    (by intro zero; have coordinate := congrFun zero 0; norm_num [physical] at coordinate)
    the_selected_coupled_flow_satisfies_the_actual_constitutive_equation

theorem a_constitutive_entropy_identity_does_not_hold_for_all_trials :
    reciprocal.entropySupply physical = 2 * reciprocal.dissipation physical ∧
      ¬∀ flow, reciprocal.entropySupply flow = 2 * reciprocal.dissipation flow := by
  have boundary := reciprocal.the_physical_entropy_identity_is_not_an_identity_in_varied_flow
    physical the_selected_coupled_flow_satisfies_the_actual_constitutive_equation
    the_computed_coupled_flow_has_a_nonvacuous_unique_maximum.2.1
  exact ⟨boundary.1, fun identical => boundary.2 (identical ((2 : Real) • physical))⟩

theorem replacing_the_linear_entropy_supply_by_twice_dissipation_changes_the_extremum :
    reciprocal.MaximumAt physical ∧
      ¬∀ flow, reciprocal.dissipation flow ≤ reciprocal.dissipation physical := by
  refine ⟨the_computed_coupled_flow_has_a_nonvacuous_unique_maximum.2.2.2.1, ?_⟩
  intro incorrect
  have increased := reciprocal.substituting_the_physical_identity_before_variation_loses_the_maximum
    physical the_computed_coupled_flow_has_a_nonvacuous_unique_maximum.2.1
  exact not_lt_of_ge (incorrect ((2 : Real) • physical)) increased

theorem the_variational_maximum_is_not_an_unconstrained_entropy_maximum :
    reciprocal.MaximumAt physical ∧
      ¬∀ flow, reciprocal.entropySupply flow ≤ reciprocal.entropySupply physical := by
  refine ⟨the_computed_coupled_flow_has_a_nonvacuous_unique_maximum.2.2.2.1, ?_⟩
  intro entropyMaximum
  have comparison := entropyMaximum ((2 : Real) • physical)
  rw [map_smul] at comparison
  have positive : 0 < reciprocal.entropySupply physical := by
    rw [the_computed_coupled_flow_has_a_nonvacuous_unique_maximum.2.2.2.2.2]
    exact mul_pos (by norm_num) the_computed_coupled_flow_has_a_nonvacuous_unique_maximum.2.1
  change 2 * reciprocal.entropySupply physical ≤ reciprocal.entropySupply physical at comparison
  linarith

def skew : Data (Fin 2 -> Real) :=
  Data.ofResistance 1 !![1, 1; -1, 1] ![1, -1]

def skewPhysical : Fin 2 -> Real := ![1, 0]

theorem the_nonsymmetric_resistance_and_its_entropy_are_actual_functions
    (first second : Fin 2 -> Real) :
    skew.resistancePairing first second =
      first 0 * second 0 + first 0 * second 1 - first 1 * second 0 + first 1 * second 1 ∧
      skew.dissipation first = (first 0 ^ 2 + first 1 ^ 2) / 2 ∧
      skew.entropySupply first = first 0 - first 1 := by
  have pairing (a b : Fin 2 -> Real) : skew.resistancePairing a b =
      a 0 * b 0 + a 0 * b 1 - a 1 * b 0 + a 1 * b 1 := by
    rw [skew, Data.the_finite_pairing_retains_the_resistance_and_temperature]
    simp [Fin.sum_univ_two]
    ring
  refine ⟨pairing first second, ?_, ?_⟩
  · rw [Data.dissipation, pairing first first]
    ring
  · rw [skew, Data.the_finite_entropy_supply_is_the_actual_force_flux_pairing]
    simp [Fin.sum_univ_two]
    ring

theorem the_nonsymmetric_resistance_is_strictly_dissipative :
    skew.StrictDissipationAt := by
  intro flow active
  rw [(the_nonsymmetric_resistance_and_its_entropy_are_actual_functions flow flow).2.1]
  have nonzero : flow 0 ≠ 0 ∨ flow 1 ≠ 0 := by
    by_contra none
    push_neg at none
    apply active
    funext axis
    fin_cases axis <;> simp [none.1, none.2]
  rcases nonzero with first | second
  · nlinarith [sq_pos_of_ne_zero first, sq_nonneg (flow 1)]
  · nlinarith [sq_pos_of_ne_zero second, sq_nonneg (flow 0)]

theorem the_nonsymmetric_physical_flow_satisfies_its_constitutive_equation :
    skew.ConstitutiveAt skewPhysical := by
  intro variation
  rw [(the_nonsymmetric_resistance_and_its_entropy_are_actual_functions variation variation).2.2,
    (the_nonsymmetric_resistance_and_its_entropy_are_actual_functions variation skewPhysical).1]
  simp [skewPhysical]

theorem positive_dissipation_and_a_constitutive_flow_do_not_supply_reciprocity :
    skew.StrictDissipationAt ∧ skew.ConstitutiveAt skewPhysical ∧ ¬skew.ReciprocalAt := by
  refine ⟨the_nonsymmetric_resistance_is_strictly_dissipative,
    the_nonsymmetric_physical_flow_satisfies_its_constitutive_equation, ?_⟩
  intro reciprocal
  have contradicted := reciprocal (![1, 0] : Fin 2 -> Real) ![0, 1]
  rw [(the_nonsymmetric_resistance_and_its_entropy_are_actual_functions _ _).1,
    (the_nonsymmetric_resistance_and_its_entropy_are_actual_functions _ _).1] at contradicted
  norm_num at contradicted

theorem positive_dissipation_and_a_constitutive_flow_do_not_supply_a_variational_maximum :
    skew.StrictDissipationAt ∧ skew.ConstitutiveAt skewPhysical ∧ ¬skew.MaximumAt skewPhysical := by
  refine ⟨the_nonsymmetric_resistance_is_strictly_dissipative,
    the_nonsymmetric_physical_flow_satisfies_its_constitutive_equation, ?_⟩
  intro maximum
  have comparison := maximum (![1, -1] : Fin 2 -> Real)
  have dissipation (flow : Fin 2 -> Real) :=
    (the_nonsymmetric_resistance_and_its_entropy_are_actual_functions flow flow).2.1
  have entropy (flow : Fin 2 -> Real) :=
    (the_nonsymmetric_resistance_and_its_entropy_are_actual_functions flow flow).2.2
  simp only [Data.functional, dissipation, entropy] at comparison
  norm_num [skewPhysical] at comparison
  change (1 : Real) ≤ 1 / 2 at comparison
  norm_num at comparison

def degenerate : Data (Fin 2 -> Real) :=
  Data.ofResistance 2 !![2, 0; 0, 0] ![2, 0]

def degeneratePhysical : Fin 2 -> Real := ![1, 0]

theorem the_degenerate_resistance_has_a_real_undamped_direction (first second : Fin 2 -> Real) :
    degenerate.resistancePairing first second = first 0 * second 0 ∧
      degenerate.dissipation first = first 0 ^ 2 / 2 ∧
      degenerate.entropySupply first = first 0 := by
  have pairing (a b : Fin 2 -> Real) : degenerate.resistancePairing a b = a 0 * b 0 := by
    rw [degenerate, Data.the_finite_pairing_retains_the_resistance_and_temperature]
    simp [Fin.sum_univ_two]
    ring
  refine ⟨pairing first second, ?_, ?_⟩
  · rw [Data.dissipation, pairing first first]
    ring
  · rw [degenerate, Data.the_finite_entropy_supply_is_the_actual_force_flux_pairing]
    simp [Fin.sum_univ_two]

theorem the_degenerate_source_is_reciprocal_nonnegative_and_constitutive :
    degenerate.ReciprocalAt ∧ degenerate.NonnegativeDissipationAt ∧
      degenerate.ConstitutiveAt degeneratePhysical := by
  refine ⟨?_, ?_, ?_⟩
  · intro first second
    rw [(the_degenerate_resistance_has_a_real_undamped_direction first second).1,
      (the_degenerate_resistance_has_a_real_undamped_direction second first).1]
    ring
  · intro flow
    rw [(the_degenerate_resistance_has_a_real_undamped_direction flow flow).2.1]
    positivity
  · intro variation
    rw [(the_degenerate_resistance_has_a_real_undamped_direction variation variation).2.2,
      (the_degenerate_resistance_has_a_real_undamped_direction variation degeneratePhysical).1]
    simp [degeneratePhysical]

theorem nonnegative_dissipation_does_not_supply_strict_dissipation :
    degenerate.NonnegativeDissipationAt ∧ ¬degenerate.StrictDissipationAt := by
  refine ⟨the_degenerate_source_is_reciprocal_nonnegative_and_constitutive.2.1, ?_⟩
  intro strict
  have positive := strict (![0, 1] : Fin 2 -> Real)
    (by intro zero; have coordinate := congrFun zero 1; norm_num at coordinate)
  rw [(the_degenerate_resistance_has_a_real_undamped_direction ![0, 1] ![0, 1]).2.1] at positive
  norm_num at positive

theorem a_positive_dissipating_physical_flow_need_not_have_a_unique_maximum :
    0 < degenerate.dissipation degeneratePhysical ∧ degenerate.MaximumAt degeneratePhysical ∧
      ¬degenerate.UniqueMaximumAt degeneratePhysical := by
  have inputs := the_degenerate_source_is_reciprocal_nonnegative_and_constitutive
  refine ⟨?_, degenerate.nonnegative_dissipation_makes_the_constitutive_flow_a_maximum
    inputs.1 inputs.2.1 degeneratePhysical inputs.2.2, ?_⟩
  · rw [(the_degenerate_resistance_has_a_real_undamped_direction degeneratePhysical degeneratePhysical).2.1]
    norm_num [degeneratePhysical]
  · intro unique
    have comparison := unique (![1, 1] : Fin 2 -> Real)
      (by intro equal; have coordinate := congrFun equal 1; norm_num [degeneratePhysical] at coordinate)
    have dissipation (flow : Fin 2 -> Real) :=
      (the_degenerate_resistance_has_a_real_undamped_direction flow flow).2.1
    have entropy (flow : Fin 2 -> Real) :=
      (the_degenerate_resistance_has_a_real_undamped_direction flow flow).2.2
    simp only [Data.functional, dissipation, entropy] at comparison
    norm_num [degeneratePhysical] at comparison

def skewTransposed : Data (Fin 2 -> Real) :=
  Data.ofResistance 1 !![1, -1; 1, 1] ![1, 1]

theorem transposing_the_resistance_preserves_dissipation_but_changes_the_force :
    (∀ flow, skew.dissipation flow = skewTransposed.dissipation flow) ∧
      skew.ConstitutiveAt skewPhysical ∧ skewTransposed.ConstitutiveAt skewPhysical ∧
      ¬∀ variation, skew.entropySupply variation = skewTransposed.entropySupply variation := by
  refine ⟨?_, the_nonsymmetric_physical_flow_satisfies_its_constitutive_equation, ?_, ?_⟩
  · intro flow
    rw [(the_nonsymmetric_resistance_and_its_entropy_are_actual_functions flow flow).2.1]
    simp [skewTransposed, Data.dissipation, Data.ofResistance, Matrix.toBilin'_apply,
      Fin.sum_univ_two]
    ring
  · intro variation
    simp [skewTransposed, Data.ofResistance, Matrix.toBilin'_apply,
      Fin.sum_univ_two, skewPhysical]
  · intro same
    have equality := same (![0, 1] : Fin 2 -> Real)
    rw [(the_nonsymmetric_resistance_and_its_entropy_are_actual_functions ![0, 1] ![0, 1]).2.2] at equality
    norm_num [skewTransposed, Data.ofResistance, Matrix.toBilin'_apply, Fin.sum_univ_two] at equality
    change (-1 : Real) = 1 at equality
    norm_num at equality

def higherTemperature : Data (Fin 2 -> Real) :=
  Data.ofResistance 4 !![2, 1; 1, 2] ![4, 5]

theorem the_temperature_weight_in_both_physical_functionals_is_not_optional :
    reciprocal.ConstitutiveAt physical ∧ higherTemperature.ConstitutiveAt physical ∧
      reciprocal.dissipation physical = 7 / 2 ∧
      higherTemperature.dissipation physical = 7 / 4 ∧
      reciprocal.entropySupply physical = 7 ∧ higherTemperature.entropySupply physical = 7 / 2 := by
  refine ⟨the_selected_coupled_flow_satisfies_the_actual_constitutive_equation, ?_, ?_, ?_, ?_, ?_⟩
  · intro variation
    simp [higherTemperature, Data.ofResistance, Matrix.toBilin'_apply, physical, Fin.sum_univ_two]
    ring
  all_goals norm_num [reciprocal, higherTemperature, Data.dissipation, Data.ofResistance,
    Matrix.toBilin'_apply, physical, Fin.sum_univ_two]
  all_goals rfl


end Countermodels


end DissipationFunctional

abbrev HeatPosition := Fin 3 -> Real
abbrev HeatVector := Fin 3 -> Real

structure HeatDissipationReadout (Flow : Type u) [AddCommGroup Flow] [Module Real Flow] where
  functionalData : DissipationFunctional.Data Flow
  volumeMeasure : MeasureTheory.Measure HeatPosition
  boundaryMeasure : MeasureTheory.Measure HeatPosition
  temperatureValueAt : HeatPosition -> Real
  conductivityValueAt : HeatPosition -> Matrix (Fin 3) (Fin 3) Real
  resistanceValueAt : HeatPosition -> Matrix (Fin 3) (Fin 3) Real
  flowValueAt : Flow →ₗ[Real] (HeatPosition -> HeatVector)
  outwardNormalAt : HeatPosition -> HeatVector

namespace HeatDissipationReadout

open MeasureTheory

variable {Flow : Type u} [AddCommGroup Flow] [Module Real Flow]

def inverseTemperatureGradientAt (readout : HeatDissipationReadout Flow)
    (position : HeatPosition) (axis : Fin 3) : Real :=
  deriv (fun step : Real =>
    (readout.temperatureValueAt (position + step • (Pi.single axis (1 : Real) : HeatPosition)))⁻¹) 0

def divergenceAt (readout : HeatDissipationReadout Flow) (flow : Flow)
    (position : HeatPosition) : Real :=
  ∑ axis : Fin 3, deriv (fun step : Real =>
    readout.flowValueAt flow (position + step • (Pi.single axis (1 : Real) : HeatPosition)) axis) 0

def normalFluxAt (readout : HeatDissipationReadout Flow) (flow : Flow)
    (position : HeatPosition) : Real :=
  ∑ axis, readout.outwardNormalAt position axis * readout.flowValueAt flow position axis

def systemEntropyRate (readout : HeatDissipationReadout Flow) (flow : Flow) : Real :=
  ∫ position, -readout.divergenceAt flow position / readout.temperatureValueAt position
    ∂readout.volumeMeasure

def boundaryEntropyRate (readout : HeatDissipationReadout Flow) (flow : Flow) : Real :=
  ∫ position, readout.normalFluxAt flow position / readout.temperatureValueAt position
    ∂readout.boundaryMeasure

def resistancePairingDensityAt (readout : HeatDissipationReadout Flow)
    (first second : Flow) (position : HeatPosition) : Real :=
  (∑ firstAxis, ∑ secondAxis,
    readout.flowValueAt first position firstAxis * readout.resistanceValueAt position firstAxis secondAxis *
      readout.flowValueAt second position secondAxis) / readout.temperatureValueAt position

def entropySupplyDensityAt (readout : HeatDissipationReadout Flow)
    (flow : Flow) (position : HeatPosition) : Real :=
  ∑ axis, readout.flowValueAt flow position axis * readout.inverseTemperatureGradientAt position axis

def PositiveTemperatureAt (readout : HeatDissipationReadout Flow) : Prop :=
  ∀ position, 0 < readout.temperatureValueAt position

def DifferentiabilityDomainAt (readout : HeatDissipationReadout Flow) : Prop :=
  ∀ position axis,
    DifferentiableAt Real (fun step : Real =>
      readout.temperatureValueAt (position + step • (Pi.single axis (1 : Real) : HeatPosition))) 0 ∧
    ∀ flow, DifferentiableAt Real (fun step : Real =>
      readout.flowValueAt flow (position + step • (Pi.single axis (1 : Real) : HeatPosition)) axis) 0

def IntegralDomainAt (readout : HeatDissipationReadout Flow) : Prop :=
  (∀ first second, Integrable (readout.resistancePairingDensityAt first second) readout.volumeMeasure) ∧
    ∀ flow,
      Integrable (readout.entropySupplyDensityAt flow) readout.volumeMeasure ∧
        Integrable (fun position => -readout.divergenceAt flow position / readout.temperatureValueAt position)
          readout.volumeMeasure ∧
        Integrable (fun position => readout.normalFluxAt flow position / readout.temperatureValueAt position)
          readout.boundaryMeasure

def InverseConductivityAt (readout : HeatDissipationReadout Flow) : Prop :=
  ∀ position,
    readout.conductivityValueAt position * readout.resistanceValueAt position = 1 ∧
      readout.resistanceValueAt position * readout.conductivityValueAt position = 1

def ReciprocalConductivityAt (readout : HeatDissipationReadout Flow) : Prop :=
  ∀ position, (readout.conductivityValueAt position).transpose = readout.conductivityValueAt position

def ReciprocalResistanceAt (readout : HeatDissipationReadout Flow) : Prop :=
  ∀ position, (readout.resistanceValueAt position).transpose = readout.resistanceValueAt position

def PairingIntegralCalculationAt (readout : HeatDissipationReadout Flow) : Prop :=
  ∀ first second, readout.functionalData.resistancePairing first second =
    ∫ position, readout.resistancePairingDensityAt first second position ∂readout.volumeMeasure

def EntropyIntegralCalculationAt (readout : HeatDissipationReadout Flow) : Prop :=
  ∀ flow, readout.functionalData.entropySupply flow =
    ∫ position, readout.entropySupplyDensityAt flow position ∂readout.volumeMeasure

def GreenEntropyBalanceAt (readout : HeatDissipationReadout Flow) : Prop :=
  ∀ flow, readout.systemEntropyRate flow + readout.boundaryEntropyRate flow =
    readout.functionalData.entropySupply flow

def PointwiseConstitutiveAt (readout : HeatDissipationReadout Flow) (physical : Flow) : Prop :=
  ∀ position axis, readout.inverseTemperatureGradientAt position axis =
    (∑ secondAxis, readout.resistanceValueAt position axis secondAxis *
      readout.flowValueAt physical position secondAxis) / readout.temperatureValueAt position

def IsolatedAt (readout : HeatDissipationReadout Flow) (flow : Flow) : Prop :=
  ∀ᵐ position ∂readout.boundaryMeasure, readout.normalFluxAt flow position = 0

def StationaryAt (readout : HeatDissipationReadout Flow) (flow : Flow) : Prop :=
  ∀ᵐ position ∂readout.volumeMeasure, readout.divergenceAt flow position = 0

def PrescribedNormalFluxAt (readout : HeatDissipationReadout Flow)
    (prescribed : HeatPosition -> Real) (flow : Flow) : Prop :=
  readout.normalFluxAt flow =ᵐ[readout.boundaryMeasure] prescribed

def CompatibleNormalFluxAt (readout : HeatDissipationReadout Flow)
    (prescribed : HeatPosition -> Real) : Prop :=
  (∫ position, prescribed position ∂readout.boundaryMeasure) = 0

def StationaryPowerConstraintAt (readout : HeatDissipationReadout Flow) (flow : Flow) : Prop :=
  readout.StationaryAt flow ∧
    readout.boundaryEntropyRate flow = 2 * readout.functionalData.dissipation flow

/-- The inverse-temperature gradient in (5.9) retains both powers of temperature. -/
theorem the_inverse_temperature_gradient_has_its_actual_derivative
    (readout : HeatDissipationReadout Flow) (positive : readout.PositiveTemperatureAt)
    (regular : readout.DifferentiabilityDomainAt) (position : HeatPosition) (axis : Fin 3) :
    readout.inverseTemperatureGradientAt position axis =
      -deriv (fun step : Real => readout.temperatureValueAt
        (position + step • (Pi.single axis (1 : Real) : HeatPosition))) 0 /
          readout.temperatureValueAt position ^ 2 := by
  have nonzero : readout.temperatureValueAt
      (position + (0 : Real) • (Pi.single axis (1 : Real) : HeatPosition)) ≠ 0 := by
    simpa using (positive position).ne'
  simpa [inverseTemperatureGradientAt] using
    (((regular position axis).1.hasDerivAt).inv nonzero).deriv

/-- Equation (5.1) uses X = -grad(T)/T, not the unnormalized temperature gradient. -/
theorem the_constitutive_relation_uses_onsagers_normalized_temperature_force
    (readout : HeatDissipationReadout Flow) (positive : readout.PositiveTemperatureAt)
    (regular : readout.DifferentiabilityDomainAt) (physical : Flow) :
    readout.PointwiseConstitutiveAt physical ↔
      ∀ position axis,
        (∑ secondAxis, readout.resistanceValueAt position axis secondAxis *
          readout.flowValueAt physical position secondAxis) =
        -deriv (fun step : Real => readout.temperatureValueAt
          (position + step • (Pi.single axis (1 : Real) : HeatPosition))) 0 /
            readout.temperatureValueAt position := by
  unfold PointwiseConstitutiveAt
  simp only [readout.the_inverse_temperature_gradient_has_its_actual_derivative positive regular]
  constructor
  · intro constitutive position axis
    have equation := constitutive position axis
    have nonzero := (positive position).ne'
    field_simp at equation ⊢
    nlinarith
  · intro normalized position axis
    have equation := normalized position axis
    have nonzero := (positive position).ne'
    field_simp at equation ⊢
    nlinarith

theorem inverse_reciprocal_conductivity_has_reciprocal_resistance
    (readout : HeatDissipationReadout Flow) (inverse : readout.InverseConductivityAt)
    (reciprocal : readout.ReciprocalConductivityAt) : readout.ReciprocalResistanceAt := by
  intro position
  have left : (readout.resistanceValueAt position).transpose * readout.conductivityValueAt position = 1 := by
    have transposed := congrArg Matrix.transpose (inverse position).1
    simpa only [Matrix.transpose_mul, reciprocal position, Matrix.transpose_one] using transposed
  calc
    (readout.resistanceValueAt position).transpose =
      (readout.resistanceValueAt position).transpose * 1 := by rw [mul_one]
    _ = (readout.resistanceValueAt position).transpose *
      (readout.conductivityValueAt position * readout.resistanceValueAt position) := by rw [(inverse position).1]
    _ = ((readout.resistanceValueAt position).transpose * readout.conductivityValueAt position) *
      readout.resistanceValueAt position := by rw [mul_assoc]
    _ = readout.resistanceValueAt position := by rw [left, one_mul]

theorem the_actual_spatial_resistance_pairing_inherits_reciprocity
    (readout : HeatDissipationReadout Flow) (reciprocal : readout.ReciprocalResistanceAt)
    (pairing : readout.PairingIntegralCalculationAt) : readout.functionalData.ReciprocalAt := by
  intro first second
  rw [pairing first second, pairing second first]
  apply integral_congr_ae
  filter_upwards [] with position
  unfold resistancePairingDensityAt
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro firstAxis _
  apply Finset.sum_congr rfl
  intro secondAxis _
  have swap : readout.resistanceValueAt position secondAxis firstAxis =
      readout.resistanceValueAt position firstAxis secondAxis :=
    congrArg (fun matrix => matrix firstAxis secondAxis) (reciprocal position)
  rw [swap]
  ring

theorem the_pointwise_heat_law_identifies_the_actual_entropy_force
    (readout : HeatDissipationReadout Flow) (pairing : readout.PairingIntegralCalculationAt)
    (entropy : readout.EntropyIntegralCalculationAt) (physical : Flow)
    (constitutive : readout.PointwiseConstitutiveAt physical) :
    readout.functionalData.ConstitutiveAt physical := by
  intro variation
  rw [entropy variation, pairing variation physical]
  apply integral_congr_ae
  filter_upwards [] with position
  simp only [PointwiseConstitutiveAt] at constitutive
  simp only [entropySupplyDensityAt, resistancePairingDensityAt, constitutive,
    Finset.mul_sum, mul_div_assoc, Finset.sum_div, mul_assoc]

theorem zero_normal_heat_flux_has_zero_boundary_entropy_exchange
    (readout : HeatDissipationReadout Flow) (flow : Flow) (isolated : readout.IsolatedAt flow) :
    readout.boundaryEntropyRate flow = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [isolated] with position zero
  simp [zero]

theorem zero_divergence_has_zero_system_entropy_rate
    (readout : HeatDissipationReadout Flow) (flow : Flow) (stationary : readout.StationaryAt flow) :
    readout.systemEntropyRate flow = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [stationary] with position zero
  simp [zero]

theorem equal_prescribed_boundary_flux_has_equal_entropy_exchange
    (readout : HeatDissipationReadout Flow) (prescribed : HeatPosition -> Real)
    (first second : Flow) (firstBoundary : readout.PrescribedNormalFluxAt prescribed first)
    (secondBoundary : readout.PrescribedNormalFluxAt prescribed second) :
    readout.boundaryEntropyRate first = readout.boundaryEntropyRate second := by
  apply integral_congr_ae
  filter_upwards [firstBoundary, secondBoundary] with position firstEqual secondEqual
  rw [firstEqual, secondEqual]

theorem the_isolated_variation_keeps_the_boundary_constraint
    (readout : HeatDissipationReadout Flow) (balance : readout.GreenEntropyBalanceAt)
    (physical : Flow) (isolated : readout.IsolatedAt physical)
    (maximum : readout.functionalData.MaximumAt physical) (trial : Flow)
    (trialIsolated : readout.IsolatedAt trial) :
    readout.systemEntropyRate trial - readout.functionalData.dissipation trial ≤
      readout.systemEntropyRate physical - readout.functionalData.dissipation physical := by
  have trialSupply := balance trial
  have physicalSupply := balance physical
  rw [readout.zero_normal_heat_flux_has_zero_boundary_entropy_exchange trial trialIsolated, add_zero] at trialSupply
  rw [readout.zero_normal_heat_flux_has_zero_boundary_entropy_exchange physical isolated, add_zero] at physicalSupply
  simpa only [DissipationFunctional.Data.functional, trialSupply, physicalSupply] using maximum trial

theorem stationary_flow_turns_the_actual_functional_into_boundary_entropy_minus_dissipation
    (readout : HeatDissipationReadout Flow) (balance : readout.GreenEntropyBalanceAt)
    (flow : Flow) (stationary : readout.StationaryAt flow) :
    readout.functionalData.functional flow =
      readout.boundaryEntropyRate flow - readout.functionalData.dissipation flow := by
  have supply := balance flow
  rw [readout.zero_divergence_has_zero_system_entropy_rate flow stationary, zero_add] at supply
  rw [DissipationFunctional.Data.functional, supply]

theorem the_stationary_power_identity_holds_at_the_constitutive_flow
    (readout : HeatDissipationReadout Flow) (balance : readout.GreenEntropyBalanceAt)
    (physical : Flow) (stationary : readout.StationaryAt physical)
    (constitutive : readout.functionalData.ConstitutiveAt physical) :
    readout.StationaryPowerConstraintAt physical := by
  have supply := balance physical
  rw [readout.zero_divergence_has_zero_system_entropy_rate physical stationary, zero_add] at supply
  exact ⟨stationary, supply.trans
    (readout.functionalData.the_entropy_identity_holds_at_the_constitutive_flow physical constitutive)⟩

theorem stationary_power_constraints_turn_the_variational_maximum_into_an_entropy_bound
    (readout : HeatDissipationReadout Flow) (balance : readout.GreenEntropyBalanceAt)
    (physical : Flow) (physicalConstraint : readout.StationaryPowerConstraintAt physical)
    (maximum : readout.functionalData.MaximumAt physical) (trial : Flow)
    (trialConstraint : readout.StationaryPowerConstraintAt trial) :
    readout.boundaryEntropyRate trial ≤ readout.boundaryEntropyRate physical := by
  have comparison := maximum trial
  rw [readout.stationary_flow_turns_the_actual_functional_into_boundary_entropy_minus_dissipation
      balance trial trialConstraint.1,
    readout.stationary_flow_turns_the_actual_functional_into_boundary_entropy_minus_dissipation
      balance physical physicalConstraint.1] at comparison
  linarith [trialConstraint.2, physicalConstraint.2]

theorem prescribed_normal_flux_gives_least_dissipation_among_stationary_trials
    (readout : HeatDissipationReadout Flow) (balance : readout.GreenEntropyBalanceAt)
    (prescribed : HeatPosition -> Real) (physical : Flow)
    (physicalStationary : readout.StationaryAt physical)
    (physicalBoundary : readout.PrescribedNormalFluxAt prescribed physical)
    (maximum : readout.functionalData.MaximumAt physical) (trial : Flow)
    (trialStationary : readout.StationaryAt trial)
    (trialBoundary : readout.PrescribedNormalFluxAt prescribed trial) :
    readout.functionalData.dissipation physical ≤ readout.functionalData.dissipation trial := by
  have comparison := maximum trial
  rw [readout.stationary_flow_turns_the_actual_functional_into_boundary_entropy_minus_dissipation
      balance trial trialStationary,
    readout.stationary_flow_turns_the_actual_functional_into_boundary_entropy_minus_dissipation
      balance physical physicalStationary,
    readout.equal_prescribed_boundary_flux_has_equal_entropy_exchange prescribed trial physical
      trialBoundary physicalBoundary] at comparison
  linarith

end HeatDissipationReadout


end


structure OnsagerTypes where
  Sample : Type u
  sampleMeasurable : MeasurableSpace Sample
  Description : Type u
  Regime : Type u
  Process : Type u
  Force : Type u
  Flux : Type u
  Flow : Type u
  [flowAddCommGroup : AddCommGroup Flow]
  [flowModule : Module Real Flow]
  Coefficient : Type u
  Species : Type u
  Transition : Type u
  Distribution : Type u
  Time : Type u
  Correlation : Type u
  Dissipation : Type u
  BoundaryCondition : Type u
  Constraint : Type u
  Field : Type u
  Frame : Type u
  Effect : Type u
  Trajectory : Type u
  Axis : Type u
  Experiment : Type u

attribute [instance] OnsagerTypes.sampleMeasurable
attribute [instance] OnsagerTypes.flowAddCommGroup OnsagerTypes.flowModule

inductive OnsagerTransportTheory where
  | linearIrreversibleThermodynamics

inductive OnsagerTransportWorld where
  | selectedAnisotropicCrystal

/-- The paper-local route producing Onsager's selected reciprocal relation. -/
inductive OnsagerReciprocalTransportDerivation where
  | zeroFieldHeatFluctuationRegressionAndCorrelationSymmetry
deriving DecidableEq, Repr

/--
Selected real-valued content of Physical Review pp. 412-413 equations
(3.7)-(3.10). The readout keeps Onsager's three chemical forms, ideal-solution
free energy, near-equilibrium force approximation, and six transition rates
local to the chemical-triangle analogy.
-/
structure ChemicalTriangleFormulaReadout (Process : Type u) where
  selectedProcess : Process
  gasConstantValue : ℝ
  temperatureValue : ℝ
  freeEnergyMinimumValue : ℝ
  freeEnergyValue : ℝ
  amountAValue : ℝ
  amountBValue : ℝ
  amountCValue : ℝ
  equilibriumAmountAValue : ℝ
  equilibriumAmountBValue : ℝ
  equilibriumAmountCValue : ℝ
  displacementAValue : ℝ
  displacementBValue : ℝ
  displacementCValue : ℝ
  freeEnergyVariationValueAt : ℝ -> ℝ -> ℝ -> ℝ
  forceAValue : ℝ
  forceBValue : ℝ
  forceCValue : ℝ
  rateABValue : ℝ
  rateBAValue : ℝ
  rateACValue : ℝ
  rateCAValue : ℝ
  rateBCValue : ℝ
  rateCBValue : ℝ
  displacementRateAValue : ℝ
  displacementRateBValue : ℝ
  displacementRateCValue : ℝ

namespace ChemicalTriangleFormulaReadout

variable {Process : Type u}

/--
The logarithms and RT denominators in equations (3.7)-(3.10) use positive
amounts, positive equilibrium amounts, and positive temperature and gas
constant.
-/
def FormulaDomainAt
    (readout : ChemicalTriangleFormulaReadout Process) : Prop :=
  0 < readout.gasConstantValue /\
    0 < readout.temperatureValue /\
      0 < readout.amountAValue /\
        0 < readout.amountBValue /\
          0 < readout.amountCValue /\
            0 < readout.equilibriumAmountAValue /\
              0 < readout.equilibriumAmountBValue /\
                0 < readout.equilibriumAmountCValue

/--
Equation (3.7): the ideal-solution free energy is Z_min plus RT times the
three amount-weighted logarithms relative to equilibrium.
-/
noncomputable def idealFreeEnergyAt
    (readout : ChemicalTriangleFormulaReadout Process) (amountA amountB amountC : ℝ) : ℝ :=
    readout.freeEnergyMinimumValue +
      readout.gasConstantValue * readout.temperatureValue *
        (amountA *
            Real.log
              (amountA / readout.equilibriumAmountAValue) +
          amountB *
            Real.log
              (amountB / readout.equilibriumAmountBValue) +
          amountC *
            Real.log
              (amountC / readout.equilibriumAmountCValue))

def EquationThreeSevenAt
    (readout : ChemicalTriangleFormulaReadout Process) : Prop :=
  readout.freeEnergyValue = readout.idealFreeEnergyAt
    readout.amountAValue readout.amountBValue readout.amountCValue

/--
Equations (3.4), (3.8), and footnote 9: displacements and variations conserve
total amount. The forces describe this constrained variation, not three
independent unconstrained partial derivatives.
-/
def EquationThreeEightAt
    (readout : ChemicalTriangleFormulaReadout Process) : Prop :=
  readout.displacementAValue =
      readout.amountAValue - readout.equilibriumAmountAValue /\
    readout.displacementBValue =
      readout.amountBValue - readout.equilibriumAmountBValue /\
    readout.displacementCValue =
      readout.amountCValue - readout.equilibriumAmountCValue /\
    readout.amountAValue + readout.amountBValue + readout.amountCValue =
      readout.equilibriumAmountAValue + readout.equilibriumAmountBValue +
        readout.equilibriumAmountCValue /\
    ∀ deltaA deltaB deltaC,
      deltaA + deltaB + deltaC = 0 ->
      readout.freeEnergyVariationValueAt deltaA deltaB deltaC =
        -(readout.forceAValue * deltaA) -
          readout.forceBValue * deltaB -
            readout.forceCValue * deltaC

noncomputable def logarithmicForceAt
    (readout : ChemicalTriangleFormulaReadout Process) (amount reference : ℝ) : ℝ :=
  -(readout.gasConstantValue * readout.temperatureValue * Real.log (amount / reference))

noncomputable def linearizedForceAt
    (readout : ChemicalTriangleFormulaReadout Process) (displacement reference : ℝ) : ℝ :=
  -(readout.gasConstantValue * readout.temperatureValue * displacement / reference)

/-- Equation (3.9) is a first-order expansion at the reference state. It is
not an unspecified binary comparison or an exact equality at finite displacement. -/
def EquationThreeNineAt
    (readout : ChemicalTriangleFormulaReadout Process) : Prop :=
  readout.forceAValue = readout.logarithmicForceAt readout.amountAValue readout.equilibriumAmountAValue /\
    HasDerivAt (fun parameter => readout.logarithmicForceAt
      (readout.equilibriumAmountAValue + parameter * readout.displacementAValue) readout.equilibriumAmountAValue)
      (readout.linearizedForceAt readout.displacementAValue readout.equilibriumAmountAValue) 0 /\
    readout.forceBValue = readout.logarithmicForceAt readout.amountBValue readout.equilibriumAmountBValue /\
    HasDerivAt (fun parameter => readout.logarithmicForceAt
      (readout.equilibriumAmountBValue + parameter * readout.displacementBValue) readout.equilibriumAmountBValue)
      (readout.linearizedForceAt readout.displacementBValue readout.equilibriumAmountBValue) 0 /\
    readout.forceCValue = readout.logarithmicForceAt readout.amountCValue readout.equilibriumAmountCValue /\
    HasDerivAt (fun parameter => readout.logarithmicForceAt
      (readout.equilibriumAmountCValue + parameter * readout.displacementCValue) readout.equilibriumAmountCValue)
      (readout.linearizedForceAt readout.displacementCValue readout.equilibriumAmountCValue) 0

/-- The coefficient map in (3.10), with destination-first rate subscripts. -/
noncomputable def forceLawRatesAt
    (readout : ChemicalTriangleFormulaReadout Process) (forceA forceB forceC : ℝ) : Fin 3 -> ℝ :=
  ![((readout.rateBAValue + readout.rateCAValue) * readout.equilibriumAmountAValue /
      (readout.gasConstantValue * readout.temperatureValue)) * forceA -
    (readout.rateABValue * readout.equilibriumAmountBValue / (readout.gasConstantValue * readout.temperatureValue)) * forceB -
    (readout.rateACValue * readout.equilibriumAmountCValue / (readout.gasConstantValue * readout.temperatureValue)) * forceC,
    -(readout.rateBAValue * readout.equilibriumAmountAValue / (readout.gasConstantValue * readout.temperatureValue)) * forceA +
    ((readout.rateABValue + readout.rateCBValue) * readout.equilibriumAmountBValue /
      (readout.gasConstantValue * readout.temperatureValue)) * forceB -
    (readout.rateBCValue * readout.equilibriumAmountCValue / (readout.gasConstantValue * readout.temperatureValue)) * forceC,
    -(readout.rateCAValue * readout.equilibriumAmountAValue / (readout.gasConstantValue * readout.temperatureValue)) * forceA -
    (readout.rateCBValue * readout.equilibriumAmountBValue / (readout.gasConstantValue * readout.temperatureValue)) * forceB +
    ((readout.rateACValue + readout.rateBCValue) * readout.equilibriumAmountCValue /
      (readout.gasConstantValue * readout.temperatureValue)) * forceC]

/-- The exact monomolecular amount-rate map in equation (3.2). -/
noncomputable def massActionRatesAt
    (readout : ChemicalTriangleFormulaReadout Process) (amountA amountB amountC : ℝ) : Fin 3 -> ℝ :=
  ![-(readout.rateBAValue + readout.rateCAValue) * amountA + readout.rateABValue * amountB + readout.rateACValue * amountC,
    readout.rateBAValue * amountA - (readout.rateABValue + readout.rateCBValue) * amountB + readout.rateBCValue * amountC,
    readout.rateCAValue * amountA + readout.rateCBValue * amountB - (readout.rateACValue + readout.rateBCValue) * amountC]

/-- Equation (3.10) uses the stationary reference in (3.3) and the linearized
forces from (3.9). Exact logarithmic forces leave an approximation error. -/
def EquationThreeTenAt
    (readout : ChemicalTriangleFormulaReadout Process) : Prop :=
  readout.massActionRatesAt readout.equilibriumAmountAValue readout.equilibriumAmountBValue
    readout.equilibriumAmountCValue = (fun _ => 0) /\
  ![readout.displacementRateAValue, readout.displacementRateBValue, readout.displacementRateCValue] =
    readout.forceLawRatesAt
      (readout.linearizedForceAt readout.displacementAValue readout.equilibriumAmountAValue)
      (readout.linearizedForceAt readout.displacementBValue readout.equilibriumAmountBValue)
      (readout.linearizedForceAt readout.displacementCValue readout.equilibriumAmountCValue)

theorem the_logarithmic_force_has_the_printed_first_order_expansion
    (readout : ChemicalTriangleFormulaReadout Process) (reference displacement : ℝ)
    (positive : 0 < reference) :
    HasDerivAt (fun parameter => readout.logarithmicForceAt (reference + parameter * displacement) reference)
      (readout.linearizedForceAt displacement reference) 0 := by
  have linear : HasDerivAt (fun parameter : ℝ => reference + parameter * displacement) displacement 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const displacement).const_add reference
  have logarithm := (linear.div_const reference).log (by simp [positive.ne'])
  convert (logarithm.const_mul (readout.gasConstantValue * readout.temperatureValue)).neg using 1
  simp [linearizedForceAt, positive.ne', mul_div_assoc]

theorem equation_three_nine_is_the_calibrated_logarithmic_force
    (readout : ChemicalTriangleFormulaReadout Process) (domain : readout.FormulaDomainAt) :
    readout.EquationThreeNineAt ↔
      readout.forceAValue = readout.logarithmicForceAt readout.amountAValue readout.equilibriumAmountAValue ∧
      readout.forceBValue = readout.logarithmicForceAt readout.amountBValue readout.equilibriumAmountBValue ∧
      readout.forceCValue = readout.logarithmicForceAt readout.amountCValue readout.equilibriumAmountCValue := by
  constructor
  · intro formula
    exact ⟨formula.1, formula.2.2.1, formula.2.2.2.2.1⟩
  · rintro ⟨a, b, c⟩
    exact ⟨a, readout.the_logarithmic_force_has_the_printed_first_order_expansion _ _ domain.2.2.2.2.2.1,
      b, readout.the_logarithmic_force_has_the_printed_first_order_expansion _ _ domain.2.2.2.2.2.2.1,
      c, readout.the_logarithmic_force_has_the_printed_first_order_expansion _ _ domain.2.2.2.2.2.2.2⟩

/-- A quantitative consequence of the ideal logarithm, not an error estimate
stated in the paper: the small parameter before (3.9) is displacement/reference. -/
theorem the_logarithmic_force_error_is_quadratic_in_relative_displacement
    (readout : ChemicalTriangleFormulaReadout Process) (reference displacement : ℝ)
    (gas : 0 < readout.gasConstantValue) (temperature : 0 < readout.temperatureValue)
    (referencePositive : 0 < reference) (small : |displacement / reference| ≤ 1 / 2) :
    |readout.logarithmicForceAt (reference + displacement) reference -
        readout.linearizedForceAt displacement reference| ≤
      2 * (readout.gasConstantValue * readout.temperatureValue) * (displacement / reference) ^ 2 := by
  have inside : |-(displacement / reference)| < 1 := by rw [abs_neg]; linarith
  have remainder := Real.abs_log_sub_add_sum_range_le inside 1
  have logarithm : |Real.log (1 + displacement / reference) - displacement / reference| ≤
      (displacement / reference) ^ 2 / (1 - |displacement / reference|) := by
    simpa [Finset.sum_range_succ, abs_neg, sq_abs, sub_neg_eq_add, sub_eq_add_neg, add_comm] using remainder
  have denominator : 0 < 1 - |displacement / reference| := by linarith
  have bound : (displacement / reference) ^ 2 / (1 - |displacement / reference|) ≤
      2 * (displacement / reference) ^ 2 := by
    apply (div_le_iff₀ denominator).2
    nlinarith [mul_nonneg (sq_nonneg (displacement / reference)) (show 0 ≤ 1 / 2 - |displacement / reference| by linarith)]
  have ratio : (reference + displacement) / reference = 1 + displacement / reference := by
    rw [add_div, div_self referencePositive.ne']
  have error : readout.logarithmicForceAt (reference + displacement) reference -
      readout.linearizedForceAt displacement reference =
      -(readout.gasConstantValue * readout.temperatureValue) *
        (Real.log (1 + displacement / reference) - displacement / reference) := by
    simp only [logarithmicForceAt, linearizedForceAt, ratio]
    ring
  rw [error, abs_mul, abs_neg, abs_of_pos (mul_pos gas temperature)]
  nlinarith [mul_le_mul_of_nonneg_left (logarithm.trans bound) (mul_pos gas temperature).le]

theorem relative_displacement_controls_relative_force_error
    (readout : ChemicalTriangleFormulaReadout Process) (reference displacement : ℝ)
    (gas : 0 < readout.gasConstantValue) (temperature : 0 < readout.temperatureValue)
    (referencePositive : 0 < reference) (small : |displacement / reference| ≤ 1 / 2) :
    |readout.logarithmicForceAt (reference + displacement) reference -
        readout.linearizedForceAt displacement reference| ≤
      2 * |displacement / reference| * |readout.linearizedForceAt displacement reference| := by
  have bound := readout.the_logarithmic_force_error_is_quadratic_in_relative_displacement
    reference displacement gas temperature referencePositive small
  have scale : |readout.linearizedForceAt displacement reference| =
      (readout.gasConstantValue * readout.temperatureValue) * |displacement / reference| := by
    simp only [linearizedForceAt, mul_div_assoc, abs_neg, abs_mul, abs_of_pos (mul_pos gas temperature)]
  calc
    _ ≤ 2 * (readout.gasConstantValue * readout.temperatureValue) * (displacement / reference) ^ 2 := bound
    _ = _ := by rw [scale, ← sq_abs (displacement / reference)]; ring

theorem a_relative_displacement_cutoff_gives_a_uniform_force_error_tolerance
    (readout : ChemicalTriangleFormulaReadout Process) (tolerance : ℝ) (positive : 0 < tolerance)
    (gas : 0 < readout.gasConstantValue) (temperature : 0 < readout.temperatureValue) :
    0 < min (1 / 2) (tolerance / 2) ∧
    ∀ reference displacement : ℝ, 0 < reference →
      |displacement / reference| ≤ min (1 / 2) (tolerance / 2) →
      0 < reference + displacement ∧
        |readout.logarithmicForceAt (reference + displacement) reference -
          readout.linearizedForceAt displacement reference| ≤
          tolerance * |readout.linearizedForceAt displacement reference| := by
  refine ⟨lt_min (by norm_num) (by linarith), ?_⟩
  intro reference displacement referencePositive small
  have half := small.trans (min_le_left _ _)
  have accuracy := small.trans (min_le_right _ _)
  have lower := (abs_le.mp half).1
  have amount : 0 < reference + displacement := by
    have := (le_div_iff₀ referencePositive).1 lower
    linarith
  refine ⟨amount, (readout.relative_displacement_controls_relative_force_error
    reference displacement gas temperature referencePositive half).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

theorem linearized_forces_reproduce_the_mass_action_displacement_rates
    (readout : ChemicalTriangleFormulaReadout Process) (domain : readout.FormulaDomainAt)
    (displacementA displacementB displacementC : ℝ) :
    readout.forceLawRatesAt
      (readout.linearizedForceAt displacementA readout.equilibriumAmountAValue)
      (readout.linearizedForceAt displacementB readout.equilibriumAmountBValue)
      (readout.linearizedForceAt displacementC readout.equilibriumAmountCValue) =
      readout.massActionRatesAt displacementA displacementB displacementC := by
  obtain ⟨gas, temperature, _, _, _, a, b, c⟩ := domain
  funext species
  fin_cases species <;> simp [forceLawRatesAt, linearizedForceAt, massActionRatesAt]
  all_goals field_simp [gas.ne', temperature.ne', a.ne', b.ne', c.ne']
  all_goals ring

def SourceFormulaAt
    (readout : ChemicalTriangleFormulaReadout Process) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationThreeSevenAt /\
      readout.EquationThreeEightAt /\
        readout.EquationThreeNineAt /\
          readout.EquationThreeTenAt

/-- The source package retains equations (3.7)-(3.10) as value formulas. -/
theorem source_formula_retains_equations_three_seven_through_three_ten
    (readout : ChemicalTriangleFormulaReadout Process)
    (formulas : readout.SourceFormulaAt) :
    readout.EquationThreeSevenAt /\
      readout.EquationThreeEightAt /\
        readout.EquationThreeNineAt /\
          readout.EquationThreeTenAt :=
  ⟨formulas.2.1, formulas.2.2.1, formulas.2.2.2.1,
    formulas.2.2.2.2⟩

/-- The three printed rate equations conserve total chemical amount. -/
theorem equation_three_ten_conserves_total_displacement_rate
    (readout : ChemicalTriangleFormulaReadout Process)
    (formula : readout.EquationThreeTenAt) :
    readout.displacementRateAValue +
        readout.displacementRateBValue +
          readout.displacementRateCValue = 0 := by
  have a : readout.displacementRateAValue = _ := congrFun formula.2 0
  have b : readout.displacementRateBValue = _ := congrFun formula.2 1
  have c : readout.displacementRateCValue = _ := congrFun formula.2 2
  rw [a, b, c]
  dsimp [forceLawRatesAt]
  ring

theorem source_formulas_use_the_actual_mass_action_rates
    (readout : ChemicalTriangleFormulaReadout Process) (formulas : readout.SourceFormulaAt) :
    ![readout.displacementRateAValue, readout.displacementRateBValue, readout.displacementRateCValue] =
      readout.massActionRatesAt readout.amountAValue readout.amountBValue readout.amountCValue := by
  rw [formulas.2.2.2.2.2,
    readout.linearized_forces_reproduce_the_mass_action_displacement_rates formulas.1,
    formulas.2.2.1.1, formulas.2.2.1.2.1, formulas.2.2.1.2.2.1]
  funext species
  have stationary := congrFun formulas.2.2.2.2.1 species
  fin_cases species <;> simp [massActionRatesAt] at stationary ⊢ <;> nlinarith

private theorem amount_log_derivative (amount reference direction : ℝ)
    (positiveAmount : 0 < amount) (positiveReference : 0 < reference) :
    HasDerivAt (fun parameter => (amount + parameter * direction) *
      Real.log ((amount + parameter * direction) / reference))
      (direction * (Real.log (amount / reference) + 1)) 0 := by
  have linear : HasDerivAt (fun parameter : ℝ => amount + parameter * direction) direction 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const direction).const_add amount
  have logarithm := (linear.div_const reference).log
    (by simpa using (div_pos positiveAmount positiveReference).ne')
  convert linear.mul logarithm using 1
  simp only [zero_mul, add_zero]
  field_simp

/-- The unrestricted derivative contains RT times the change in total amount. -/
theorem actual_free_energy_derivative_includes_the_number_change
    (readout : ChemicalTriangleFormulaReadout Process) (domain : readout.FormulaDomainAt)
    (deltaA deltaB deltaC : ℝ) :
    HasDerivAt (fun parameter => readout.idealFreeEnergyAt
      (readout.amountAValue + parameter * deltaA)
      (readout.amountBValue + parameter * deltaB)
      (readout.amountCValue + parameter * deltaC))
      (readout.gasConstantValue * readout.temperatureValue *
        ((Real.log (readout.amountAValue / readout.equilibriumAmountAValue) + 1) * deltaA +
         (Real.log (readout.amountBValue / readout.equilibriumAmountBValue) + 1) * deltaB +
         (Real.log (readout.amountCValue / readout.equilibriumAmountCValue) + 1) * deltaC)) 0 := by
  obtain ⟨_, _, a, b, c, ar, br, cr⟩ := domain
  have derivative := (((amount_log_derivative _ _ deltaA a ar).add
    (amount_log_derivative _ _ deltaB b br)).add
    (amount_log_derivative _ _ deltaC c cr)).const_mul
      (readout.gasConstantValue * readout.temperatureValue)
  simpa only [idealFreeEnergyAt, mul_comm deltaA, mul_comm deltaB, mul_comm deltaC] using
    derivative.const_add readout.freeEnergyMinimumValue

theorem fixed_number_variations_remove_the_common_chemical_potential
    (readout : ChemicalTriangleFormulaReadout Process) (domain : readout.FormulaDomainAt)
    (deltaA deltaB deltaC : ℝ) (conserving : deltaA + deltaB + deltaC = 0) :
    HasDerivAt (fun parameter => readout.idealFreeEnergyAt
      (readout.amountAValue + parameter * deltaA)
      (readout.amountBValue + parameter * deltaB)
      (readout.amountCValue + parameter * deltaC))
      (readout.gasConstantValue * readout.temperatureValue *
        (Real.log (readout.amountAValue / readout.equilibriumAmountAValue) * deltaA +
         Real.log (readout.amountBValue / readout.equilibriumAmountBValue) * deltaB +
         Real.log (readout.amountCValue / readout.equilibriumAmountCValue) * deltaC)) 0 := by
  convert readout.actual_free_energy_derivative_includes_the_number_change domain deltaA deltaB deltaC using 1
  congr 1
  nlinarith

theorem the_logarithmic_derivative_formula_is_exact_iff_total_variation_vanishes
    (readout : ChemicalTriangleFormulaReadout Process) (domain : readout.FormulaDomainAt)
    (deltaA deltaB deltaC : ℝ) :
    HasDerivAt (fun parameter => readout.idealFreeEnergyAt
      (readout.amountAValue + parameter * deltaA)
      (readout.amountBValue + parameter * deltaB)
      (readout.amountCValue + parameter * deltaC))
      (readout.gasConstantValue * readout.temperatureValue *
        (Real.log (readout.amountAValue / readout.equilibriumAmountAValue) * deltaA +
         Real.log (readout.amountBValue / readout.equilibriumAmountBValue) * deltaB +
         Real.log (readout.amountCValue / readout.equilibriumAmountCValue) * deltaC)) 0 ↔
      deltaA + deltaB + deltaC = 0 := by
  constructor
  · intro proposed
    have equal := (readout.actual_free_energy_derivative_includes_the_number_change domain
      deltaA deltaB deltaC).unique proposed
    have zero : (readout.gasConstantValue * readout.temperatureValue) * (deltaA + deltaB + deltaC) = 0 := by
      nlinarith
    exact (mul_eq_zero.mp zero).resolve_left (mul_pos domain.1 domain.2.1).ne'
  · exact readout.fixed_number_variations_remove_the_common_chemical_potential domain deltaA deltaB deltaC

theorem equation_three_eight_retains_the_conserved_displacement
    (readout : ChemicalTriangleFormulaReadout Process) (formula : readout.EquationThreeEightAt) :
    readout.displacementAValue + readout.displacementBValue + readout.displacementCValue = 0 := by
  rw [formula.1, formula.2.1, formula.2.2.1]
  linarith [formula.2.2.2.1]

theorem source_chemical_variation_is_the_actual_constrained_derivative
    (readout : ChemicalTriangleFormulaReadout Process) (formulas : readout.SourceFormulaAt)
    (deltaA deltaB deltaC : ℝ) (conserving : deltaA + deltaB + deltaC = 0) :
    HasDerivAt (fun parameter => readout.idealFreeEnergyAt
      (readout.amountAValue + parameter * deltaA)
      (readout.amountBValue + parameter * deltaB)
      (readout.amountCValue + parameter * deltaC))
      (readout.freeEnergyVariationValueAt deltaA deltaB deltaC) 0 := by
  rw [formulas.2.2.1.2.2.2.2 deltaA deltaB deltaC conserving,
    formulas.2.2.2.1.1, formulas.2.2.2.1.2.2.1, formulas.2.2.2.1.2.2.2.2.1]
  simp only [logarithmicForceAt]
  convert readout.fixed_number_variations_remove_the_common_chemical_potential
    formulas.1 deltaA deltaB deltaC conserving using 1
  ring

/-- Constrained variations determine force differences, not absolute forces. -/
theorem forces_agree_on_conserved_variations_iff_they_differ_by_a_common_shift
    (readout : ChemicalTriangleFormulaReadout Process) (forceA forceB forceC : ℝ) :
    (∀ deltaA deltaB deltaC : ℝ, deltaA + deltaB + deltaC = 0 ->
      -(readout.forceAValue * deltaA) - readout.forceBValue * deltaB - readout.forceCValue * deltaC =
        -(forceA * deltaA) - forceB * deltaB - forceC * deltaC) ↔
      ∃ offset : ℝ, forceA = readout.forceAValue + offset ∧
        forceB = readout.forceBValue + offset ∧ forceC = readout.forceCValue + offset := by
  constructor
  · intro agreement
    have first := agreement 1 0 (-1) (by norm_num)
    have second := agreement 0 1 (-1) (by norm_num)
    refine ⟨forceC - readout.forceCValue, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨offset, rfl, rfl, rfl⟩ deltaA deltaB deltaC conserving
    nlinarith [congrArg (fun number : ℝ => offset * number) conserving]

theorem a_common_force_shift_preserves_equation_three_eight
    (readout : ChemicalTriangleFormulaReadout Process) (formula : readout.EquationThreeEightAt)
    (offset : ℝ) :
    ({ readout with
        forceAValue := readout.forceAValue + offset
        forceBValue := readout.forceBValue + offset
        forceCValue := readout.forceCValue + offset } : ChemicalTriangleFormulaReadout Process).EquationThreeEightAt := by
  refine ⟨formula.1, formula.2.1, formula.2.2.1, formula.2.2.2.1, ?_⟩
  intro deltaA deltaB deltaC conserving
  rw [formula.2.2.2.2 deltaA deltaB deltaC conserving]
  dsimp
  nlinarith [congrArg (fun number : ℝ => offset * number) conserving]

end ChemicalTriangleFormulaReadout

/--
Selected real-valued content of Onsager's simple rotationally symmetric
crystal calculation on Physical Review pp. 415-417. The readout keeps the
printed fluctuation moments, thermodynamic forces, heat fluxes, regression
drifts, delayed correlations, and reversal symmetry local to this paper.
-/
structure HeatFluctuationFormulaReadout where
  temperatureValue : ℝ
  longitudinalConductivityValue : ℝ
  spiralConductivityValue : ℝ
  crystalVolumeValue : ℝ
  fluctuationStiffnessValue : ℝ
  alphaVarianceValue : ℝ
  selectedSmallLagValue : ℝ
  energyDensityValueAt : ℝ → ℝ → ℝ → ℝ
  volumeIntegralValue : (ℝ → ℝ → ℝ → ℝ) → ℝ
  alphaOneMomentValue : ℝ
  alphaTwoMomentValue : ℝ
  alphaOneMeanValue : ℝ
  alphaTwoMeanValue : ℝ
  alphaOneSquareMeanValue : ℝ
  alphaTwoSquareMeanValue : ℝ
  alphaOneAlphaTwoMeanValue : ℝ
  thermodynamicForceOneValueAt : ℝ → ℝ → ℝ
  thermodynamicForceTwoValueAt : ℝ → ℝ → ℝ
  heatFluxOneValueAt : ℝ → ℝ → ℝ
  heatFluxTwoValueAt : ℝ → ℝ → ℝ
  alphaOneDriftValueAt : ℝ → ℝ → ℝ
  alphaTwoDriftValueAt : ℝ → ℝ → ℝ
  conditionalAlphaTwoValueAt : ℝ → ℝ → ℝ
  crossCorrelationTwelveValueAt : ℝ → ℝ
  crossCorrelationTwentyOneValueAt : ℝ → ℝ

namespace HeatFluctuationFormulaReadout

/--
The paper uses a positive temperature, crystal volume, fluctuation stiffness,
nonzero mean-square displacement, and positive small time increment in the
equations-(4.8)-(4.11) comparison.
-/
def FormulaDomainAt
    (readout : HeatFluctuationFormulaReadout) : Prop :=
  0 < readout.temperatureValue /\
    0 < readout.crystalVolumeValue /\
      0 < readout.fluctuationStiffnessValue /\
        0 < readout.alphaVarianceValue /\
          0 < readout.selectedSmallLagValue

/--
Physical Review p. 415, equation (4.3): alpha-one and alpha-two are the
first spatial moments of the selected local energy density over the crystal
volume. The volume integral remains imported mathematics through the selected
operator.
-/
def EquationFourThreeAt
    (readout : HeatFluctuationFormulaReadout) : Prop :=
  readout.alphaOneMomentValue =
      readout.volumeIntegralValue
        (fun xOne xTwo xThree =>
          readout.energyDensityValueAt xOne xTwo xThree * xOne) /\
    readout.alphaTwoMomentValue =
      readout.volumeIntegralValue
        (fun xOne xTwo xThree =>
          readout.energyDensityValueAt xOne xTwo xThree * xTwo)

/--
Physical Review p. 416, equation (4.4): the two transverse energy moments
have the preceding zero means, equal mean squares, and vanishing equal-time
cross moment.
-/
def EquationFourFourAt
    (readout : HeatFluctuationFormulaReadout) : Prop :=
  readout.alphaOneMeanValue = 0 /\
    readout.alphaTwoMeanValue = 0 /\
      readout.alphaOneSquareMeanValue = readout.alphaVarianceValue /\
        readout.alphaTwoSquareMeanValue = readout.alphaVarianceValue /\
          readout.alphaOneAlphaTwoMeanValue = 0

/--
Physical Review p. 416, equation (4.5): the selected thermodynamic forces are
proportional to the two energy-displacement moments with the same factor C.
-/
def EquationFourFiveAt
    (readout : HeatFluctuationFormulaReadout) : Prop :=
  ∀ alphaOne alphaTwo,
    -(readout.temperatureValue *
        readout.thermodynamicForceOneValueAt alphaOne alphaTwo) =
      readout.temperatureValue * readout.fluctuationStiffnessValue *
        alphaOne /\
      -(readout.temperatureValue *
          readout.thermodynamicForceTwoValueAt alphaOne alphaTwo) =
        readout.temperatureValue * readout.fluctuationStiffnessValue *
          alphaTwo

/--
Physical Review p. 416, equation (4.6): the longitudinal coefficient and
allowed antisymmetric spiral coefficient determine the two heat fluxes.
-/
def EquationFourSixAt
    (readout : HeatFluctuationFormulaReadout) : Prop :=
  ∀ alphaOne alphaTwo,
    readout.heatFluxOneValueAt alphaOne alphaTwo =
        -(readout.longitudinalConductivityValue *
            readout.fluctuationStiffnessValue * alphaOne) -
          readout.spiralConductivityValue *
            readout.fluctuationStiffnessValue * alphaTwo /\
      readout.heatFluxTwoValueAt alphaOne alphaTwo =
        readout.spiralConductivityValue *
            readout.fluctuationStiffnessValue * alphaOne -
          readout.longitudinalConductivityValue *
            readout.fluctuationStiffnessValue * alphaTwo

/--
Physical Review p. 417, equation (4.7): multiplying the fluxes by the crystal
volume gives the regression drifts of the two energy moments with the printed
signs.
-/
def EquationFourSevenAt
    (readout : HeatFluctuationFormulaReadout) : Prop :=
  ∀ alphaOne alphaTwo,
    readout.alphaOneDriftValueAt alphaOne alphaTwo =
        -(readout.longitudinalConductivityValue *
            readout.crystalVolumeValue *
              readout.fluctuationStiffnessValue * alphaOne) -
          readout.spiralConductivityValue *
            readout.crystalVolumeValue *
              readout.fluctuationStiffnessValue * alphaTwo /\
      readout.alphaTwoDriftValueAt alphaOne alphaTwo =
        readout.spiralConductivityValue *
            readout.crystalVolumeValue *
              readout.fluctuationStiffnessValue * alphaOne -
          readout.longitudinalConductivityValue *
            readout.crystalVolumeValue *
              readout.fluctuationStiffnessValue * alphaTwo

/--
Physical Review p. 417, equation (4.8): after selecting alpha-one initially,
the conditional average alpha-two displacement over the small lag is the
spiral drift term.
-/
def EquationFourEightAt
    (readout : HeatFluctuationFormulaReadout) : Prop :=
  ∀ alphaOnePrime,
    readout.conditionalAlphaTwoValueAt readout.selectedSmallLagValue
        alphaOnePrime =
      readout.spiralConductivityValue *
        readout.crystalVolumeValue *
          readout.fluctuationStiffnessValue * alphaOnePrime *
            readout.selectedSmallLagValue

noncomputable def CorrelationScaleValueAt
    (readout : HeatFluctuationFormulaReadout)
    (lag : ℝ) : ℝ :=
  readout.crystalVolumeValue * readout.fluctuationStiffnessValue *
    readout.alphaVarianceValue * lag

/--
Physical Review p. 417, equations (4.9a-b): regression gives opposite-sign
delayed cross correlations for the two transverse moment orderings.
-/
def EquationFourNineAt
    (readout : HeatFluctuationFormulaReadout) : Prop :=
  readout.crossCorrelationTwelveValueAt readout.selectedSmallLagValue =
      readout.spiralConductivityValue *
        readout.CorrelationScaleValueAt readout.selectedSmallLagValue /\
    readout.crossCorrelationTwentyOneValueAt readout.selectedSmallLagValue =
      -(readout.spiralConductivityValue *
        readout.CorrelationScaleValueAt readout.selectedSmallLagValue)

/--
Physical Review p. 417, equation (4.10): microscopic reversibility makes the
two delayed cross-correlation orderings equal for every lag.
-/
def EquationFourTenAt
    (readout : HeatFluctuationFormulaReadout) : Prop :=
  ∀ lag,
    readout.crossCorrelationTwelveValueAt lag =
      readout.crossCorrelationTwentyOneValueAt lag

/-- Physical Review p. 418, equation (4.11): the spiral coefficient vanishes. -/
def EquationFourElevenAt
    (readout : HeatFluctuationFormulaReadout) : Prop :=
  readout.spiralConductivityValue = 0

def SourceFormulaAt
    (readout : HeatFluctuationFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationFourThreeAt /\
      readout.EquationFourFourAt /\
        readout.EquationFourFiveAt /\
          readout.EquationFourSixAt /\
            readout.EquationFourSevenAt /\
              readout.EquationFourEightAt /\
                readout.EquationFourNineAt /\
                  readout.EquationFourTenAt

/--
Equations (4.9a-b) give opposite-sign cross correlations, while equation
(4.10) identifies them under microscopic reversal. Positivity of the selected
correlation scale then forces the printed equation (4.11), omega-three = 0.
-/
theorem equations_four_nine_and_four_ten_force_equation_four_eleven
    (readout : HeatFluctuationFormulaReadout)
    (formulas : readout.SourceFormulaAt) :
    readout.EquationFourElevenAt := by
  rcases formulas with
    ⟨domain, _, _, _, _, _, _, equationFourNine, equationFourTen⟩
  rcases domain with
    ⟨_, volumePositive, stiffnessPositive, variancePositive, lagPositive⟩
  have scalePositive :
      0 < readout.CorrelationScaleValueAt readout.selectedSmallLagValue := by
    unfold CorrelationScaleValueAt
    exact
      mul_pos
        (mul_pos (mul_pos volumePositive stiffnessPositive) variancePositive)
        lagPositive
  have correlationEquality :=
    equationFourTen readout.selectedSmallLagValue
  rw [equationFourNine.1, equationFourNine.2] at correlationEquality
  have productZero :
      readout.spiralConductivityValue *
          readout.CorrelationScaleValueAt readout.selectedSmallLagValue =
        0 := by
    linarith
  change readout.spiralConductivityValue = 0
  exact
    (mul_eq_zero.mp productZero).resolve_right (ne_of_gt scalePositive)

namespace Countermodels

/--
This readout satisfies the fluctuation, force, flux, regression, and
opposite-sign correlation formulas with a nonzero spiral coefficient, but it
violates the reversal correlation symmetry. It shows why equation (4.10) is
not decorative in the route to equation (4.11).
-/
def asymmetricCorrelation : HeatFluctuationFormulaReadout where
  temperatureValue := 1
  longitudinalConductivityValue := 0
  spiralConductivityValue := 1
  crystalVolumeValue := 1
  fluctuationStiffnessValue := 1
  alphaVarianceValue := 1
  selectedSmallLagValue := 1
  energyDensityValueAt := fun _ _ _ => 0
  volumeIntegralValue := fun _ => 0
  alphaOneMomentValue := 0
  alphaTwoMomentValue := 0
  alphaOneMeanValue := 0
  alphaTwoMeanValue := 0
  alphaOneSquareMeanValue := 1
  alphaTwoSquareMeanValue := 1
  alphaOneAlphaTwoMeanValue := 0
  thermodynamicForceOneValueAt := fun alphaOne _ => -alphaOne
  thermodynamicForceTwoValueAt := fun _ alphaTwo => -alphaTwo
  heatFluxOneValueAt := fun _ alphaTwo => -alphaTwo
  heatFluxTwoValueAt := fun alphaOne _ => alphaOne
  alphaOneDriftValueAt := fun _ alphaTwo => -alphaTwo
  alphaTwoDriftValueAt := fun alphaOne _ => alphaOne
  conditionalAlphaTwoValueAt := fun lag alphaOnePrime => alphaOnePrime * lag
  crossCorrelationTwelveValueAt := fun lag => lag
  crossCorrelationTwentyOneValueAt := fun lag => -lag

theorem equations_four_three_through_four_nine_do_not_supply_reversal_symmetry_or_zero :
    asymmetricCorrelation.FormulaDomainAt /\
      asymmetricCorrelation.EquationFourThreeAt /\
        asymmetricCorrelation.EquationFourFourAt /\
          asymmetricCorrelation.EquationFourFiveAt /\
            asymmetricCorrelation.EquationFourSixAt /\
              asymmetricCorrelation.EquationFourSevenAt /\
                asymmetricCorrelation.EquationFourEightAt /\
                  asymmetricCorrelation.EquationFourNineAt /\
                    ¬asymmetricCorrelation.EquationFourTenAt /\
                      ¬asymmetricCorrelation.EquationFourElevenAt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [FormulaDomainAt, asymmetricCorrelation]
  · simp [EquationFourThreeAt, asymmetricCorrelation]
  · norm_num [EquationFourFourAt, asymmetricCorrelation]
  · simp [EquationFourFiveAt, asymmetricCorrelation]
  · simp [EquationFourSixAt, asymmetricCorrelation]
  · simp [EquationFourSevenAt, asymmetricCorrelation]
  · simp [EquationFourEightAt, asymmetricCorrelation]
  · norm_num [EquationFourNineAt, CorrelationScaleValueAt,
      asymmetricCorrelation]
  · intro symmetry
    unfold EquationFourTenAt at symmetry
    have atOne := symmetry 1
    norm_num [asymmetricCorrelation] at atOne
  · norm_num [EquationFourElevenAt, asymmetricCorrelation]

end Countermodels

end HeatFluctuationFormulaReadout

structure ReciprocalRelationsFramework (T : OnsagerTypes) where
  anisotropicCrystal : T.Description
  generalTransportDescription : T.Description
  macroscopicRegime : T.Regime
  microscopicLagRegime : T.Regime
  selectedTransport : T.Process
  chemicalTriangle : T.Process
  heatConduction : T.Process
  electricConduction : T.Process
  stationaryHeatFlow : T.Process
  viscousFluidFlow : T.Process
  selectedForce₁ : T.Force
  selectedForce₂ : T.Force
  selectedFlux₁ : T.Flux
  selectedFlux₂ : T.Flux
  coefficient₁₂ : T.Coefficient
  coefficient₂₁ : T.Coefficient
  antisymmetricCoefficient : T.Coefficient
  spiralCoefficient : T.Coefficient
  spiralCandidateCrystal : T.Description
  soretVoigtSpiralSearch : T.Experiment
  speciesA : T.Species
  speciesB : T.Species
  speciesC : T.Species
  transitionAB : T.Transition
  transitionBA : T.Transition
  transitionBC : T.Transition
  transitionCB : T.Transition
  transitionCA : T.Transition
  transitionAC : T.Transition
  selectedDistribution : T.Distribution
  selectedTrajectory : T.Trajectory
  microscopicLag : T.Time
  observationInterval : T.Time
  macroscopicRelaxationTime : T.Time
  selectedCorrelation : T.Correlation
  selectedDissipation : T.Dissipation
  prescribedTemperatureBoundary : T.BoundaryCondition
  isolatedBoundary : T.BoundaryCondition
  prescribedFluxBoundary : T.BoundaryCondition
  obstacleConstraint : T.Constraint
  zeroField : T.Field
  magneticField : T.Field
  rotatingFrame : T.Frame
  coriolisEffect : T.Effect
  righiLeducEffect : T.Effect
  hallEffect : T.Effect

  validity : ValidityContext T.Description T.Regime
  reverseField : T.Field → T.Field
  reverseTrajectory : T.Trajectory → T.Trajectory
  kineticCoefficientValue : T.Force → T.Force → T.Field → ℝ
  equilibriumLaw : T.Field → MeasureTheory.Measure T.Sample
  microscopicEvolution : T.Field → ℝ → T.Sample ≃ᵐ T.Sample
  microscopicSampleReversal : T.Sample ≃ᵐ T.Sample
  heatFluctuationObservable : T.Field → T.Force → T.Sample → ℝ
  lagValue : T.Time → ℝ
  relativeLagTolerance : ℝ
  chemicalTriangleFormulaReadout :
    ChemicalTriangleFormulaReadout T.Process
  heatFluctuationFormulaReadout : HeatFluctuationFormulaReadout
  dissipationFormulaReadout : HeatDissipationReadout T.Flow
  physicalHeatFlow : T.Flow
  constrainedHeatFlow : T.Flow
  prescribedNormalFluxValue : HeatPosition -> Real
  boundaryFlowAdmissibleAt : T.BoundaryCondition -> T.Flow -> Prop
  obstacleSurfaceMeasure : MeasureTheory.Measure HeatPosition
  obstacleNormalAt : HeatPosition -> HeatVector
  formulaTemperatureRepresentsCrystalAt :
    ℝ → T.Description → Prop
  formulaLongitudinalConductivityRepresentsCrystalAt :
    ℝ → T.Description → Prop
  formulaSpiralConductivityRepresentsCoefficientAt :
    ℝ → T.Coefficient → Prop
  formulaCrystalVolumeRepresentsCrystalAt :
    ℝ → T.Description → Prop
  formulaEnergyDensityRepresentsDistributionAt :
    (ℝ → ℝ → ℝ → ℝ) → T.Distribution → Prop
  formulaVolumeIntegralRepresentsCrystalAt :
    ((ℝ → ℝ → ℝ → ℝ) → ℝ) → T.Description → Prop
  formulaFluctuationStiffnessRepresentsDistributionAt :
    ℝ → T.Distribution → Prop

  trajectoryAdmissible : T.Process → T.Trajectory → Prop
  directAndReverseMotionsOccurEquallyOftenAtEquilibrium :
    T.Process → T.Trajectory → T.Trajectory → Prop

  coupledIrreversibleProcesses : T.Process → Prop
  phenomenologicalLinearLaw : T.Description → T.Process → Prop
  selectedCrossCoefficients :
    T.Process → T.Coefficient → T.Coefficient → Prop
  entropyProductionPositive : T.Process → Prop
  thermodynamicPositivityBound : T.Process → Prop
  coefficientsReciprocal : T.Coefficient → T.Coefficient → Prop
  thermodynamicsAloneDeterminesReciprocity : T.Process → Prop

  massActionTriangle : T.Process → Prop
  positiveTransitionRates : T.Process → Prop
  equilibriumExists : T.Process → Prop
  reverseTransitionPair :
    T.Transition → T.Transition → Prop
  pairwiseDetailedBalance :
    T.Process → T.Transition → T.Transition → Prop
  cyclicStationaryCurrent : T.Process → Prop
  nearEquilibrium : T.Process → Prop
  freeEnergyForcesLinearized : T.Process → Prop
  chemicalRateLawHasPhenomenologicalForm : T.Process → Prop
  chemicalCrossCoefficientsReciprocal : T.Process → Prop

  isolatedEquilibriumCrystal : T.Description → Prop
  equilibriumHasFluctuations : T.Description → Prop
  energyDistributionSelected :
    T.Description → T.Distribution → Prop
  distributionHistoryIrrelevantToRegression :
    T.Distribution → Prop
  ensembleAverageRegressionObeysHeatLaw :
    T.Description → T.Distribution → Prop
  everyMicroscopicRealizationObeysHeatLaw :
    T.Description → T.Distribution → Prop
  correlationIdentifiesAntisymmetricCoefficient :
    T.Correlation → T.Coefficient → Prop
  coefficientVanishes : T.Coefficient → Prop
  heatTransportCoefficientsReciprocal : T.Description → Prop
  conductingPropertiesDeterminedByEllipsoid : T.Description → Prop
  principalHeatAxesOrthogonalAt : T.Description → Prop
  principalHeatAxis : T.Description → T.Axis → Prop
  temperatureGradientParallelToAxis : T.Description → T.Axis → Prop
  heatFlowParallelToTemperatureGradientAlong :
    T.Description → T.Axis → Prop
  planarSpiralSymmetryClass : T.Description → Prop
  fixedAngleHeatFlowWhenSpiralCoefficientNonzero :
    T.Description → T.Coefficient → Prop
  centrallyHeatedPlateWouldHaveSpiralHeatFlow :
    T.Description → T.Coefficient → Prop
  spiralSearchTestsPrediction :
    T.Experiment → T.Description → T.Coefficient → Prop
  spiralSearchSensitiveAt : T.Experiment → T.Description → Prop
  spiralHeatFlowObservedAt : T.Experiment → T.Description → Prop

  bodyLargeComparedWithMeanFreePath : T.Description → Prop
  accelerationLagNegligible : T.Description → T.Regime → Prop
  conductionLawAppliedThroughZeroTime : T.Description → Prop
  averageFluctuationGrowsForNegativeTime :
    T.Description → T.Distribution → Prop
  averageFluctuationDecaysForPositiveTime :
    T.Description → T.Distribution → Prop


  externalFieldPresent : T.Process → T.Field → Prop
  rotatingFramePresent : T.Process → T.Frame → Prop
  coriolisForcePresent : T.Process → T.Frame → T.Effect → Prop
  ordinaryTimeReversalInvariant : T.Process → T.Field → Prop
  fieldReversedWithVelocities : T.Process → T.Field → Prop
  modifiedReversalInvariant : T.Process → T.Field → Prop
  ordinarySameFieldReciprocity : T.Process → T.Field → Prop
  leastDissipationPrincipleValid : T.Process → T.Field → Prop
  ordinaryRotationReversalInvariant : T.Process → T.Frame → Prop
  leastDissipationPrincipleValidInFrame : T.Process → T.Frame → Prop
  observedTransverseResponse :
    T.Process → T.Field → T.Effect → Prop

  anisotropicHeatConductionTreatedInPartI : T.Description → Prop
  generalTransportTheoremAnnounced : T.Description → Prop
  generalTransportTheoremProvedInPartI : T.Description → Prop
  generalTransportDevelopmentDeferredToPartII : T.Description → Prop

namespace ReciprocalRelationsFramework

variable {T : OnsagerTypes}

def formulaLagRepresentsTimeAt (framework : ReciprocalRelationsFramework T)
    (value : ℝ) (time : T.Time) : Prop := value = framework.lagValue time

def timeMuchLessThan (framework : ReciprocalRelationsFramework T)
    (smaller larger : T.Time) : Prop :=
  EquilibriumCorrelation.LagSeparatedAt (framework.lagValue smaller)
    (framework.lagValue larger) framework.relativeLagTolerance

def timeMuchGreaterThan (framework : ReciprocalRelationsFramework T)
    (larger smaller : T.Time) : Prop := framework.timeMuchLessThan smaller larger

def equilibriumDynamics (framework : ReciprocalRelationsFramework T) :
    EquilibriumCorrelation.Dynamics T.Force T.Field T.Sample where
  law := framework.equilibriumLaw
  evolve := framework.microscopicEvolution
  reverse := framework.microscopicSampleReversal
  reverseField := framework.reverseField
  parity := fun _ => .even
  observable := framework.heatFluctuationObservable

def twoTimeCorrelationSymmetric (framework : ReciprocalRelationsFramework T)
    (description : T.Description) (correlation : T.Correlation) : Prop :=
  description = framework.anisotropicCrystal ∧ correlation = framework.selectedCorrelation ∧
    ∀ time first second,
      framework.equilibriumDynamics.correlation framework.zeroField time first second =
        framework.equilibriumDynamics.correlation framework.zeroField time second first

def formulaCorrelationPairRepresentsAt (framework : ReciprocalRelationsFramework T)
    (forward backward : ℝ → ℝ) (correlation : T.Correlation) : Prop :=
  correlation = framework.selectedCorrelation ∧
    forward = (fun time => framework.equilibriumDynamics.correlation
      framework.zeroField time framework.selectedForce₁ framework.selectedForce₂) ∧
    backward = (fun time => framework.equilibriumDynamics.correlation
      framework.zeroField time framework.selectedForce₂ framework.selectedForce₁)

def ActualEquilibriumCorrelationInputs (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.equilibriumDynamics.NonvacuousCorrelationAt framework.zeroField
      framework.selectedForce₁ framework.selectedForce₂ ∧
    framework.equilibriumDynamics.ReversibleAt framework.zeroField ∧
      framework.reverseField framework.zeroField = framework.zeroField

theorem the_actual_heat_ensemble_realizes_nonvacuous_correlation_reversal
    (framework : ReciprocalRelationsFramework T)
    (inputs : framework.ActualEquilibriumCorrelationInputs) :
    framework.equilibriumDynamics.NonvacuousReversalCorrelationAt framework.zeroField
      framework.selectedForce₁ framework.selectedForce₂ :=
  framework.equilibriumDynamics
    |>.a_reversible_fluctuating_equilibrium_has_nonvacuous_correlation_reversal
      framework.zeroField framework.selectedForce₁ framework.selectedForce₂ inputs.1 inputs.2.1

theorem the_actual_stationary_reversible_heat_ensemble_has_symmetric_correlations
    (framework : ReciprocalRelationsFramework T)
    (inputs : framework.ActualEquilibriumCorrelationInputs) :
    framework.twoTimeCorrelationSymmetric framework.anisotropicCrystal
      framework.selectedCorrelation := by
  have actual := framework.the_actual_heat_ensemble_realizes_nonvacuous_correlation_reversal inputs
  refine ⟨rfl, rfl, ?_⟩
  intro time first second
  have reversed := actual.2.2 time first second
  simpa [equilibriumDynamics, inputs.2.2, TimeReversalParity.sign] using reversed

/-- Velocity reversal is represented as an involution on complete motions. -/
def TrajectoryReversalInvolutive
    (framework : ReciprocalRelationsFramework T) : Prop :=
  ∀ trajectory,
    framework.reverseTrajectory (framework.reverseTrajectory trajectory) =
      trajectory

/--
At equilibrium, every admissible motion has an admissible reverse occurring
equally often. This is Onsager's statistical use of reversible dynamics on
Physical Review pp. 411 and 417, not a production-sign relation.
-/
def ReverseMotionsPairEquallyOftenAtEquilibrium
    (framework : ReciprocalRelationsFramework T)
    (process : T.Process) : Prop :=
  ∀ trajectory,
    framework.trajectoryAdmissible process trajectory →
      framework.trajectoryAdmissible process
          (framework.reverseTrajectory trajectory) ∧
        framework.directAndReverseMotionsOccurEquallyOftenAtEquilibrium
          process trajectory (framework.reverseTrajectory trajectory)

def MicroscopicReversibility
    (framework : ReciprocalRelationsFramework T)
    (process : T.Process) : Prop :=
  framework.TrajectoryReversalInvolutive ∧
    framework.ReverseMotionsPairEquallyOftenAtEquilibrium process

/--
Onsager's cross coefficients compare two distinct indexed thermodynamic
forces, as in the `L₁₂ = L₂₁` relation on Physical Review p. 419.
-/
def SelectedCrossForcePair
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.selectedForce₁ ≠ framework.selectedForce₂

def toReciprocalTransportContext
    (framework : ReciprocalRelationsFramework T) :
    ReciprocalTransportContext T.Force T.Process T.Field where
  selectedProcess := framework.heatConduction
  selectedFieldValue := framework.zeroField
  selectedLeftVariable := framework.selectedForce₁
  selectedRightVariable := framework.selectedForce₂
  selectedField := fun field => field = framework.zeroField
  reverseField := framework.reverseField
  parity := fun _ => .even
  kineticCoefficient := framework.kineticCoefficientValue
  nearEquilibrium := framework.nearEquilibrium
  equilibriumFluctuations := fun process =>
    process = framework.heatConduction ∧
      framework.equilibriumHasFluctuations framework.anisotropicCrystal
  microscopicReversalRelatesFields := fun process field reversed =>
    process = framework.heatConduction ∧
      field = framework.zeroField ∧
        reversed = framework.zeroField ∧
          framework.MicroscopicReversibility process
  fieldReversalAdmissible := fun process field reversed =>
    process = framework.heatConduction ∧
      field = framework.zeroField ∧
        reversed = framework.zeroField
  intermediateRegressionWindow := fun process =>
    process = framework.heatConduction ∧
      framework.timeMuchGreaterThan
          framework.observationInterval framework.microscopicLag ∧
        framework.timeMuchLessThan
          framework.observationInterval framework.macroscopicRelaxationTime
  averageRegressionObeysMacroscopicLaw := fun process =>
    process = framework.heatConduction ∧
      framework.ensembleAverageRegressionObeysHeatLaw
        framework.anisotropicCrystal framework.selectedDistribution
  correlationHasParityFieldReversal := fun process field =>
    process = framework.heatConduction ∧
      field = framework.zeroField ∧
        framework.twoTimeCorrelationSymmetric
          framework.anisotropicCrystal framework.selectedCorrelation

def reciprocalTransportModelAt
    (framework : ReciprocalRelationsFramework T)
    (field : T.Field) :
    ReciprocalTransportCalculationModel T.Force T.Process T.Field :=
  framework.toReciprocalTransportContext.calculationModelAt field

theorem reciprocal_transport_model_retains_paper_semantics
    (framework : ReciprocalRelationsFramework T) :
    framework.toReciprocalTransportContext
      |>.SelectedReciprocalTransportSemanticsAt
        (framework.reciprocalTransportModelAt framework.zeroField) :=
  ⟨rfl, rfl⟩

/--
Onsager's paper-local interpretation distinguishes the exact selected
heat-conduction calculation from the linear irreversible theory using it and
from the anisotropic equilibrium crystal represented by it.

Primary-source anchors: sections 3-4 for the selected energy-fluctuation
process, regression, and microscopic reversal; equations (4.14)-(4.16) for
the variables and kinetic coefficients; section 7 for field reversal.
-/
def toReciprocalTransportInterpretation
    (framework : ReciprocalRelationsFramework T) :
    ReciprocalTransportInterpretation
      OnsagerTransportTheory OnsagerTransportWorld
        T.Force T.Process T.Field where
  theoryUsesTransportModel := fun theory model =>
    theory = .linearIrreversibleThermodynamics ∧
      model.field = framework.zeroField ∧
        framework.toReciprocalTransportContext.SelectedReciprocalTransportSemanticsAt
            model ∧
          framework.isolatedEquilibriumCrystal framework.anisotropicCrystal ∧
            framework.energyDistributionSelected
              framework.anisotropicCrystal framework.selectedDistribution
  transportModelRepresentsWorld := fun model world =>
    model.field = framework.zeroField ∧
      framework.toReciprocalTransportContext.SelectedReciprocalTransportSemanticsAt model ∧
        world = .selectedAnisotropicCrystal ∧
          framework.equilibriumHasFluctuations framework.anisotropicCrystal ∧
            framework.distributionHistoryIrrelevantToRegression
              framework.selectedDistribution
  theoryClaim := fun _ model claim =>
    framework.toReciprocalTransportContext
      |>.ReciprocalTransportClaimHoldsAt model claim
  physicalClaim := fun _ model claim =>
    framework.toReciprocalTransportContext
      |>.ReciprocalTransportClaimHoldsAt model claim

def SharedReciprocalSetup
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.toReciprocalTransportContext.SetupAt
    (framework.reciprocalTransportModelAt framework.zeroField)

def ZeroFieldFixedByReversal
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.reverseField framework.zeroField = framework.zeroField

def IntermediateRegressionWindow
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.timeMuchGreaterThan
      framework.observationInterval framework.microscopicLag ∧
    framework.timeMuchLessThan
      framework.observationInterval framework.macroscopicRelaxationTime

theorem the_intermediate_time_contract_retains_actual_lag_separation
    (framework : ReciprocalRelationsFramework T)
    (window : framework.IntermediateRegressionWindow) :
    EquilibriumCorrelation.IntermediateLagWindow
      (framework.lagValue framework.microscopicLag)
      (framework.lagValue framework.observationInterval)
      (framework.lagValue framework.macroscopicRelaxationTime) framework.relativeLagTolerance :=
  EquilibriumCorrelation.two_compatible_lag_separations_define_an_actual_intermediate_window
    _ _ _ _ window.1 window.2

def SharedRegressionCoefficientCalculation
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.toReciprocalTransportContext
    |>.RegressionCoefficientCalculationAt
      (framework.reciprocalTransportModelAt framework.zeroField)

def HeatReciprocityRealizesSelectedCoefficientEquality
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.heatTransportCoefficientsReciprocal
      framework.anisotropicCrystal →
    ∀ left right,
      framework.kineticCoefficientValue left right framework.zeroField =
        framework.kineticCoefficientValue right left framework.zeroField

/--
The equations-(4.3)-(4.10) readout is tied to Onsager's selected anisotropic
crystal, energy-fluctuation distribution, observed lag, cross correlation, and
antisymmetric heat coefficient. The final iff is an explicit representation
bridge from the real-valued omega-three formula to the paper's abstract
coefficient-vanishing predicate.
-/
def HeatFluctuationFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : ReciprocalRelationsFramework T) : Prop :=
  let readout := framework.heatFluctuationFormulaReadout
  framework.formulaTemperatureRepresentsCrystalAt
      readout.temperatureValue framework.anisotropicCrystal /\
    framework.formulaLongitudinalConductivityRepresentsCrystalAt
      readout.longitudinalConductivityValue framework.anisotropicCrystal /\
      framework.formulaSpiralConductivityRepresentsCoefficientAt
        readout.spiralConductivityValue framework.antisymmetricCoefficient /\
        framework.formulaCrystalVolumeRepresentsCrystalAt
          readout.crystalVolumeValue framework.anisotropicCrystal /\
          framework.formulaEnergyDensityRepresentsDistributionAt
            readout.energyDensityValueAt framework.selectedDistribution /\
            framework.formulaVolumeIntegralRepresentsCrystalAt
              readout.volumeIntegralValue framework.anisotropicCrystal /\
              framework.formulaFluctuationStiffnessRepresentsDistributionAt
                readout.fluctuationStiffnessValue framework.selectedDistribution /\
                framework.formulaLagRepresentsTimeAt
                  readout.selectedSmallLagValue framework.observationInterval /\
                  framework.formulaCorrelationPairRepresentsAt
                    readout.crossCorrelationTwelveValueAt
                      readout.crossCorrelationTwentyOneValueAt
                        framework.selectedCorrelation /\
                    (readout.spiralConductivityValue = 0 ↔
                      framework.coefficientVanishes
                        framework.antisymmetricCoefficient)

def HeatFluctuationSourceFormulaAt
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.HeatFluctuationFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.heatFluctuationFormulaReadout.SourceFormulaAt

theorem heat_fluctuation_source_formula_forces_selected_coefficient_vanishes
    (framework : ReciprocalRelationsFramework T)
    (formula : framework.HeatFluctuationSourceFormulaAt) :
    framework.coefficientVanishes framework.antisymmetricCoefficient := by
  rcases formula.1 with
    ⟨_, _, _, _, _, _, _, _, _, zeroBridge⟩
  have numericZero :=
    HeatFluctuationFormulaReadout.equations_four_nine_and_four_ten_force_equation_four_eleven
      framework.heatFluctuationFormulaReadout formula.2
  exact zeroBridge.mp numericZero

def CoupledTransportSetup
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.coupledIrreversibleProcesses framework.selectedTransport ∧
    framework.phenomenologicalLinearLaw
      framework.generalTransportDescription framework.selectedTransport ∧
    framework.selectedCrossCoefficients framework.selectedTransport
      framework.coefficient₁₂ framework.coefficient₂₁

def ThermodynamicPositivityCalculation
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.CoupledTransportSetup →
    framework.entropyProductionPositive framework.selectedTransport ∧
      framework.thermodynamicPositivityBound framework.selectedTransport

def ThermodynamicInsufficiencyAssessment
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.CoupledTransportSetup →
    ¬framework.thermodynamicsAloneDeterminesReciprocity
      framework.selectedTransport

def CoupledTransportResult
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.phenomenologicalLinearLaw
      framework.generalTransportDescription framework.selectedTransport ∧
    framework.entropyProductionPositive framework.selectedTransport ∧
    framework.thermodynamicPositivityBound framework.selectedTransport ∧
    ¬framework.thermodynamicsAloneDeterminesReciprocity
      framework.selectedTransport

theorem thermodynamics_constrains_but_does_not_supply_reciprocity
    (framework : ReciprocalRelationsFramework T)
    (setup : framework.CoupledTransportSetup)
    (calculation : framework.ThermodynamicPositivityCalculation)
    (assessment : framework.ThermodynamicInsufficiencyAssessment) :
    framework.CoupledTransportResult := by
  have positivity := calculation setup
  exact ⟨setup.2.1, positivity.1, positivity.2, assessment setup⟩

def ChemicalTriangleSetup
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.massActionTriangle framework.chemicalTriangle ∧
    framework.positiveTransitionRates framework.chemicalTriangle ∧
    framework.equilibriumExists framework.chemicalTriangle ∧
    framework.reverseTransitionPair
      framework.transitionAB framework.transitionBA ∧
    framework.reverseTransitionPair
      framework.transitionBC framework.transitionCB ∧
    framework.reverseTransitionPair
      framework.transitionCA framework.transitionAC

/--
The chemical route binds equations (3.7)-(3.10) to the selected
mass-action triangle before the near-equilibrium reciprocity conclusion.
-/
def SelectedChemicalTriangleFormulaAt
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.chemicalTriangleFormulaReadout.selectedProcess =
      framework.chemicalTriangle /\
    framework.chemicalTriangleFormulaReadout.SourceFormulaAt

def ChemicalDetailedBalanceCalculation
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.ChemicalTriangleSetup →
    framework.MicroscopicReversibility framework.chemicalTriangle →
      framework.pairwiseDetailedBalance framework.chemicalTriangle
          framework.transitionAB framework.transitionBA ∧
        framework.pairwiseDetailedBalance framework.chemicalTriangle
          framework.transitionBC framework.transitionCB ∧
        framework.pairwiseDetailedBalance framework.chemicalTriangle
          framework.transitionCA framework.transitionAC ∧
        ¬framework.cyclicStationaryCurrent framework.chemicalTriangle

def ChemicalLinearizationCalculation
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.nearEquilibrium framework.chemicalTriangle →
    framework.pairwiseDetailedBalance framework.chemicalTriangle
        framework.transitionAB framework.transitionBA →
    framework.pairwiseDetailedBalance framework.chemicalTriangle
        framework.transitionBC framework.transitionCB →
    framework.pairwiseDetailedBalance framework.chemicalTriangle
        framework.transitionCA framework.transitionAC →
      framework.freeEnergyForcesLinearized framework.chemicalTriangle ∧
        framework.SelectedChemicalTriangleFormulaAt ∧
          framework.chemicalRateLawHasPhenomenologicalForm
            framework.chemicalTriangle ∧
          framework.chemicalCrossCoefficientsReciprocal
            framework.chemicalTriangle

/-- The linearization calculation exposes the printed chemical formulas. -/
theorem chemical_linearization_retains_equations_three_seven_through_three_ten
    (framework : ReciprocalRelationsFramework T)
    (nearEquilibrium :
      framework.nearEquilibrium framework.chemicalTriangle)
    (balanceAB :
      framework.pairwiseDetailedBalance framework.chemicalTriangle
        framework.transitionAB framework.transitionBA)
    (balanceBC :
      framework.pairwiseDetailedBalance framework.chemicalTriangle
        framework.transitionBC framework.transitionCB)
    (balanceCA :
      framework.pairwiseDetailedBalance framework.chemicalTriangle
        framework.transitionCA framework.transitionAC)
    (linearization : framework.ChemicalLinearizationCalculation) :
    framework.SelectedChemicalTriangleFormulaAt :=
  (linearization nearEquilibrium balanceAB balanceBC balanceCA).2.1

def ChemicalDetailedBalanceResult
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.equilibriumExists framework.chemicalTriangle ∧
    framework.pairwiseDetailedBalance framework.chemicalTriangle
      framework.transitionAB framework.transitionBA ∧
    framework.pairwiseDetailedBalance framework.chemicalTriangle
      framework.transitionBC framework.transitionCB ∧
    framework.pairwiseDetailedBalance framework.chemicalTriangle
      framework.transitionCA framework.transitionAC ∧
    ¬framework.cyclicStationaryCurrent framework.chemicalTriangle ∧
    framework.freeEnergyForcesLinearized framework.chemicalTriangle ∧
    framework.SelectedChemicalTriangleFormulaAt ∧
      framework.chemicalRateLawHasPhenomenologicalForm
        framework.chemicalTriangle ∧
      framework.chemicalCrossCoefficientsReciprocal framework.chemicalTriangle

theorem microscopic_reversibility_and_linearization_yield_chemical_reciprocity
    (framework : ReciprocalRelationsFramework T)
    (setup : framework.ChemicalTriangleSetup)
    (reversible :
      framework.MicroscopicReversibility framework.chemicalTriangle)
    (nearEquilibrium :
      framework.nearEquilibrium framework.chemicalTriangle)
    (balanceCalculation : framework.ChemicalDetailedBalanceCalculation)
    (linearization : framework.ChemicalLinearizationCalculation) :
    framework.ChemicalDetailedBalanceResult := by
  have balance := balanceCalculation setup reversible
  have linearized :=
    linearization nearEquilibrium balance.1 balance.2.1 balance.2.2.1
  exact
    ⟨setup.2.2.1, balance.1, balance.2.1, balance.2.2.1,
      balance.2.2.2, linearized.1, linearized.2.1,
      linearized.2.2.1, linearized.2.2.2⟩

def LiterallyMotionlessEquilibrium
    (framework : ReciprocalRelationsFramework T)
    (description : T.Description) : Prop :=
  ¬framework.equilibriumHasFluctuations description

def MicroscopicReversalWitness
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.TrajectoryReversalInvolutive ∧
    framework.trajectoryAdmissible framework.heatConduction
        (framework.reverseTrajectory framework.selectedTrajectory) ∧
      framework.directAndReverseMotionsOccurEquallyOftenAtEquilibrium
        framework.heatConduction framework.selectedTrajectory
          (framework.reverseTrajectory framework.selectedTrajectory)

def FluctuationRegressionSetup
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.isolatedEquilibriumCrystal framework.anisotropicCrystal ∧
    framework.equilibriumHasFluctuations framework.anisotropicCrystal ∧
    framework.energyDistributionSelected
      framework.anisotropicCrystal framework.selectedDistribution ∧
    framework.distributionHistoryIrrelevantToRegression
      framework.selectedDistribution ∧
    ¬framework.everyMicroscopicRealizationObeysHeatLaw
      framework.anisotropicCrystal framework.selectedDistribution ∧
    framework.MicroscopicReversibility framework.heatConduction ∧
    framework.trajectoryAdmissible
      framework.heatConduction framework.selectedTrajectory ∧
    framework.SelectedCrossForcePair

def RegressionAssumption
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.FluctuationRegressionSetup →
    framework.ensembleAverageRegressionObeysHeatLaw
      framework.anisotropicCrystal framework.selectedDistribution

def CorrelationSymmetryCalculation
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.FluctuationRegressionSetup →
    framework.ActualEquilibriumCorrelationInputs

theorem correlation_calculation_derives_the_actual_heat_correlation_symmetry
    (framework : ReciprocalRelationsFramework T)
    (setup : framework.FluctuationRegressionSetup)
    (calculation : framework.CorrelationSymmetryCalculation) :
    framework.twoTimeCorrelationSymmetric framework.anisotropicCrystal
      framework.selectedCorrelation :=
  framework.the_actual_stationary_reversible_heat_ensemble_has_symmetric_correlations
    (calculation setup)

def HeatReciprocityCalculation
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.ensembleAverageRegressionObeysHeatLaw
      framework.anisotropicCrystal framework.selectedDistribution →
    framework.twoTimeCorrelationSymmetric
      framework.anisotropicCrystal framework.selectedCorrelation →
    framework.correlationIdentifiesAntisymmetricCoefficient
      framework.selectedCorrelation framework.antisymmetricCoefficient →
      framework.HeatFluctuationSourceFormulaAt ∧
        framework.heatTransportCoefficientsReciprocal
          framework.anisotropicCrystal

def FluctuationReciprocityResult
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.equilibriumHasFluctuations framework.anisotropicCrystal ∧
    ¬framework.LiterallyMotionlessEquilibrium framework.anisotropicCrystal ∧
    framework.ensembleAverageRegressionObeysHeatLaw
      framework.anisotropicCrystal framework.selectedDistribution ∧
    ¬framework.everyMicroscopicRealizationObeysHeatLaw
      framework.anisotropicCrystal framework.selectedDistribution ∧
    framework.MicroscopicReversalWitness ∧
    framework.twoTimeCorrelationSymmetric
      framework.anisotropicCrystal framework.selectedCorrelation ∧
    framework.HeatFluctuationSourceFormulaAt ∧
      framework.coefficientVanishes framework.antisymmetricCoefficient ∧
        framework.heatTransportCoefficientsReciprocal framework.anisotropicCrystal ∧
          framework.SelectedCrossForcePair

theorem fluctuation_reciprocity_result_exposes_heat_reciprocity
    (framework : ReciprocalRelationsFramework T)
    (result : framework.FluctuationReciprocityResult) :
    framework.heatTransportCoefficientsReciprocal
      framework.anisotropicCrystal := by
  rcases result with
    ⟨_, _, _, _, _, _, _, _, reciprocity, _⟩
  exact reciprocity

theorem microscopic_reversibility_supplies_equal_frequency_reverse_motion
    (framework : ReciprocalRelationsFramework T)
    (reversible :
      framework.MicroscopicReversibility framework.heatConduction)
    (admissible :
      framework.trajectoryAdmissible framework.heatConduction
        framework.selectedTrajectory) :
    framework.MicroscopicReversalWitness := by
  have reverseMotion := reversible.2 framework.selectedTrajectory admissible
  exact ⟨reversible.1, reverseMotion.1, reverseMotion.2⟩

theorem fluctuation_regression_and_correlation_symmetry_yield_heat_reciprocity
    (framework : ReciprocalRelationsFramework T)
    (setup : framework.FluctuationRegressionSetup)
    (regression : framework.RegressionAssumption)
    (correlation : framework.CorrelationSymmetryCalculation)
    (identification :
      framework.correlationIdentifiesAntisymmetricCoefficient
        framework.selectedCorrelation framework.antisymmetricCoefficient)
    (reciprocity : framework.HeatReciprocityCalculation)
    (sourceFormula : framework.HeatFluctuationSourceFormulaAt) :
    framework.FluctuationReciprocityResult := by
  have reversalWitness :=
    framework.microscopic_reversibility_supplies_equal_frequency_reverse_motion
      setup.2.2.2.2.2.1 setup.2.2.2.2.2.2.1
  have regressionResult := regression setup
  have correlationResult :=
    framework.correlation_calculation_derives_the_actual_heat_correlation_symmetry setup correlation
  have result :=
    reciprocity regressionResult correlationResult identification
  have coefficientVanishes :=
    framework.heat_fluctuation_source_formula_forces_selected_coefficient_vanishes
      sourceFormula
  exact
    ⟨setup.2.1,
      fun motionless => motionless setup.2.1,
      regressionResult, setup.2.2.2.2.1, reversalWitness,
      correlationResult, sourceFormula, coefficientVanishes, result.2,
      setup.2.2.2.2.2.2.2⟩

/--
The fluctuation route retains the printed equations (4.3)-(4.10) as a
paper-local formula output before the abstract reciprocal-coefficient result
is used downstream.
-/
theorem fluctuation_calculation_retains_equations_four_three_through_four_ten
    (framework : ReciprocalRelationsFramework T)
    (setup : framework.FluctuationRegressionSetup)
    (regression : framework.RegressionAssumption)
    (correlation : framework.CorrelationSymmetryCalculation)
    (identification :
      framework.correlationIdentifiesAntisymmetricCoefficient
        framework.selectedCorrelation framework.antisymmetricCoefficient)
    (calculation : framework.HeatReciprocityCalculation) :
    framework.HeatFluctuationSourceFormulaAt :=
  (calculation (regression setup)
    (framework.correlation_calculation_derives_the_actual_heat_correlation_symmetry setup correlation)
      identification).1

theorem fluctuation_reciprocity_result_retains_distinct_cross_force_pair
    (framework : ReciprocalRelationsFramework T)
    (result : framework.FluctuationReciprocityResult) :
    framework.SelectedCrossForcePair := by
  rcases result with
    ⟨_, _, _, _, _, _, _, _, _, distinctCrossForcePair⟩
  exact distinctCrossForcePair

/--
The p. 409 ellipsoid argument is retained as an explicit calculation rather
than hidden inside the reciprocal-coefficient theorem.  Reciprocity supplies
the premise; the geometric consequence says that every principal-axis
temperature gradient gives parallel heat flow.
-/
def PrincipalAxisConsequenceCalculation
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.heatTransportCoefficientsReciprocal
      framework.anisotropicCrystal →
    (∃ axis,
        framework.principalHeatAxis framework.anisotropicCrystal axis) ∧
      framework.conductingPropertiesDeterminedByEllipsoid
        framework.anisotropicCrystal ∧
      framework.principalHeatAxesOrthogonalAt
        framework.anisotropicCrystal ∧
      ∀ axis,
        framework.principalHeatAxis framework.anisotropicCrystal axis →
          framework.temperatureGradientParallelToAxis
              framework.anisotropicCrystal axis →
            framework.heatFlowParallelToTemperatureGradientAlong
              framework.anisotropicCrystal axis

def PrincipalAxisConsequence
    (framework : ReciprocalRelationsFramework T) : Prop :=
  (∃ axis,
      framework.principalHeatAxis framework.anisotropicCrystal axis) ∧
    framework.conductingPropertiesDeterminedByEllipsoid
      framework.anisotropicCrystal ∧
    framework.principalHeatAxesOrthogonalAt
      framework.anisotropicCrystal ∧
    ∀ axis,
      framework.principalHeatAxis framework.anisotropicCrystal axis →
        framework.temperatureGradientParallelToAxis
            framework.anisotropicCrystal axis →
          framework.heatFlowParallelToTemperatureGradientAlong
            framework.anisotropicCrystal axis

/--
The possible spiral flow is conditional: it concerns the low-symmetry planar
crystals for which a nonzero antisymmetric coefficient is allowed.  The paper
reports a sensitive null search; it does not infer reciprocity from that null
result.
-/
def SpiralHeatFlowPrediction
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.planarSpiralSymmetryClass framework.spiralCandidateCrystal →
    ¬framework.coefficientVanishes framework.spiralCoefficient →
      framework.fixedAngleHeatFlowWhenSpiralCoefficientNonzero
          framework.spiralCandidateCrystal framework.spiralCoefficient ∧
        framework.centrallyHeatedPlateWouldHaveSpiralHeatFlow
          framework.spiralCandidateCrystal framework.spiralCoefficient

def CrystalSpiralPredictionSetup
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.planarSpiralSymmetryClass framework.spiralCandidateCrystal ∧
    framework.SpiralHeatFlowPrediction ∧
    framework.spiralSearchTestsPrediction
      framework.soretVoigtSpiralSearch framework.spiralCandidateCrystal
        framework.spiralCoefficient

def SpiralNullEvidence
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.spiralSearchSensitiveAt
      framework.soretVoigtSpiralSearch framework.spiralCandidateCrystal ∧
    ¬framework.spiralHeatFlowObservedAt
      framework.soretVoigtSpiralSearch framework.spiralCandidateCrystal

def CrystalSpiralAssessmentSetup
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.CrystalSpiralPredictionSetup ∧
    framework.SpiralNullEvidence

def EstablishedCrystalSpiralAssessment
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.FluctuationReciprocityResult ∧
    framework.PrincipalAxisConsequence ∧
    framework.CrystalSpiralAssessmentSetup

theorem reciprocal_heat_coefficients_retain_principal_axes_and_limited_spiral_evidence
    (framework : ReciprocalRelationsFramework T)
    (result : framework.FluctuationReciprocityResult)
    (setup : framework.CrystalSpiralAssessmentSetup)
    (calculation : framework.PrincipalAxisConsequenceCalculation) :
    framework.EstablishedCrystalSpiralAssessment := by
  have reciprocity :=
    framework.fluctuation_reciprocity_result_exposes_heat_reciprocity result
  exact ⟨result, calculation reciprocity, setup⟩

theorem fluctuation_setup_realizes_shared_reciprocal_setup
    (framework : ReciprocalRelationsFramework T)
    (setup : framework.FluctuationRegressionSetup)
    (nearEquilibrium :
      framework.nearEquilibrium framework.heatConduction)
    (zeroFieldFixed : framework.ZeroFieldFixedByReversal) :
    framework.SharedReciprocalSetup := by
  exact
    ⟨framework.reciprocal_transport_model_retains_paper_semantics,
      setup.2.2.2.2.2.2.2,
      nearEquilibrium,
      ⟨rfl, setup.2.1⟩,
      ⟨rfl, rfl, zeroFieldFixed, setup.2.2.2.2.2.1⟩,
      ⟨rfl, rfl, zeroFieldFixed⟩⟩

theorem onsager_heat_inputs_make_shared_reciprocal_route_applicable
    (framework : ReciprocalRelationsFramework T)
    (setup : framework.FluctuationRegressionSetup)
    (nearEquilibrium :
      framework.nearEquilibrium framework.heatConduction)
    (zeroFieldFixed : framework.ZeroFieldFixedByReversal)
    (regression : framework.RegressionAssumption)
    (window : framework.IntermediateRegressionWindow)
    (correlation : framework.CorrelationSymmetryCalculation)
    (identification :
      framework.correlationIdentifiesAntisymmetricCoefficient
        framework.selectedCorrelation framework.antisymmetricCoefficient)
    (calculation : framework.HeatReciprocityCalculation)
    (coefficientBridge :
      framework.HeatReciprocityRealizesSelectedCoefficientEquality) :
    framework.toReciprocalTransportContext
      |>.RouteApplicableAt
        (framework.reciprocalTransportModelAt framework.zeroField) := by
  have sharedSetup :=
    framework.fluctuation_setup_realizes_shared_reciprocal_setup
      setup nearEquilibrium zeroFieldFixed
  have sharedRegression :
      framework.toReciprocalTransportContext.RegressionAssumption
        (framework.reciprocalTransportModelAt framework.zeroField) :=
    ⟨⟨rfl, window.1, window.2⟩, ⟨rfl, regression setup⟩⟩
  have sharedCorrelation :
      framework.toReciprocalTransportContext
        |>.CorrelationReversalCalculationAt
          (framework.reciprocalTransportModelAt framework.zeroField) :=
    fun _ => ⟨rfl, rfl,
      framework.correlation_calculation_derives_the_actual_heat_correlation_symmetry setup correlation⟩
  have sharedCoefficient :
      framework.SharedRegressionCoefficientCalculation := by
    intro regressionResult correlationResult
    have selectedEquality :=
      coefficientBridge
        (calculation regressionResult.2.2 correlationResult.2.2
          identification).2
    intro left right
    have ordinary := selectedEquality left right
    change (framework.reverseField framework.zeroField = framework.zeroField) at zeroFieldFixed
    change
      framework.kineticCoefficientValue left right framework.zeroField =
        TimeReversalParity.sign TimeReversalParity.even *
          TimeReversalParity.sign TimeReversalParity.even *
            framework.kineticCoefficientValue right left
              (framework.reverseField framework.zeroField)
    rw [zeroFieldFixed]
    simpa [TimeReversalParity.sign] using ordinary
  exact
    framework.toReciprocalTransportContext
      |>.setup_and_calculations_make_reciprocal_route_applicable
        sharedSetup sharedRegression sharedCorrelation sharedCoefficient

/-- The exact raw Onsager route retained by the source-sensitive explanation. -/
def onsagerReciprocalTransportDerivationObtains
    (framework : ReciprocalRelationsFramework T) :
    OnsagerReciprocalTransportDerivation -> Prop
  | .zeroFieldHeatFluctuationRegressionAndCorrelationSymmetry =>
      framework.FluctuationRegressionSetup ∧
        framework.nearEquilibrium framework.heatConduction ∧
          framework.ZeroFieldFixedByReversal ∧
            framework.RegressionAssumption ∧
              framework.IntermediateRegressionWindow ∧
                framework.CorrelationSymmetryCalculation ∧
                  framework.correlationIdentifiesAntisymmetricCoefficient
                      framework.selectedCorrelation
                        framework.antisymmetricCoefficient ∧
                    framework.HeatReciprocityCalculation ∧
                      framework.HeatReciprocityRealizesSelectedCoefficientEquality

/--
Onsager's fluctuation-regression and heat-coefficient calculations realize a
structural explanation of the universal zero-field relation and its retained
cross-force instance. No established or direct terminal transport result is
used as a premise.
-/
theorem onsager_heat_calculations_realize_structural_reciprocity_explanation
    (framework : ReciprocalRelationsFramework T)
    (setup : framework.FluctuationRegressionSetup)
    (nearEquilibrium :
      framework.nearEquilibrium framework.heatConduction)
    (zeroFieldFixed : framework.ZeroFieldFixedByReversal)
    (regression : framework.RegressionAssumption)
    (window : framework.IntermediateRegressionWindow)
    (correlation : framework.CorrelationSymmetryCalculation)
    (identification :
      framework.correlationIdentifiesAntisymmetricCoefficient
        framework.selectedCorrelation framework.antisymmetricCoefficient)
    (calculation : framework.HeatReciprocityCalculation)
    (coefficientBridge :
      framework.HeatReciprocityRealizesSelectedCoefficientEquality) :
    framework.toReciprocalTransportContext
      |>.RouteStructuralFieldReversedReciprocityExplanationAt
        (framework.reciprocalTransportModelAt framework.zeroField) := by
  apply framework.toReciprocalTransportContext
    |>.applicable_route_realizes_structural_field_reversed_reciprocity_explanation
  exact
    framework.onsager_heat_inputs_make_shared_reciprocal_route_applicable
      setup nearEquilibrium zeroFieldFixed regression window correlation
        identification calculation coefficientBridge

/--
Onsager's zero-field heat-fluctuation route realizes the source-sensitive
explanation while retaining its regression, correlation, and coefficient
calculation premises.
-/
theorem
    onsager_heat_calculations_realize_source_structural_reciprocity_explanation
    (framework : ReciprocalRelationsFramework T)
    (setup : framework.FluctuationRegressionSetup)
    (nearEquilibrium :
      framework.nearEquilibrium framework.heatConduction)
    (zeroFieldFixed : framework.ZeroFieldFixedByReversal)
    (regression : framework.RegressionAssumption)
    (window : framework.IntermediateRegressionWindow)
    (correlation : framework.CorrelationSymmetryCalculation)
    (identification :
      framework.correlationIdentifiesAntisymmetricCoefficient
        framework.selectedCorrelation framework.antisymmetricCoefficient)
    (calculation : framework.HeatReciprocityCalculation)
    (coefficientBridge :
      framework.HeatReciprocityRealizesSelectedCoefficientEquality) :
    framework.toReciprocalTransportContext
      |>.RouteSourceStructuralFieldReversedReciprocityExplanationAt
        (framework.reciprocalTransportModelAt framework.zeroField)
          .zeroFieldHeatFluctuationRegressionAndCorrelationSymmetry
            framework.onsagerReciprocalTransportDerivationObtains := by
  have sourceRealized :
      framework.onsagerReciprocalTransportDerivationObtains
        .zeroFieldHeatFluctuationRegressionAndCorrelationSymmetry :=
    ⟨setup, nearEquilibrium, zeroFieldFixed, regression, window,
      correlation, identification, calculation, coefficientBridge⟩
  apply framework.toReciprocalTransportContext
    |>.source_derivation_and_applicable_route_realize_source_structural_field_reversed_reciprocity_explanation
      .zeroFieldHeatFluctuationRegressionAndCorrelationSymmetry
        framework.onsagerReciprocalTransportDerivationObtains sourceRealized
  exact
    framework.onsager_heat_inputs_make_shared_reciprocal_route_applicable
      setup nearEquilibrium zeroFieldFixed regression window correlation
        identification calculation coefficientBridge

theorem onsager_heat_route_establishes_shared_reciprocal_transport
    (framework : ReciprocalRelationsFramework T)
    (setup : framework.FluctuationRegressionSetup)
    (nearEquilibrium :
      framework.nearEquilibrium framework.heatConduction)
    (zeroFieldFixed : framework.ZeroFieldFixedByReversal)
    (regression : framework.RegressionAssumption)
    (window : framework.IntermediateRegressionWindow)
    (correlation : framework.CorrelationSymmetryCalculation)
    (identification :
      framework.correlationIdentifiesAntisymmetricCoefficient
        framework.selectedCorrelation framework.antisymmetricCoefficient)
    (calculation : framework.HeatReciprocityCalculation)
    (coefficientBridge :
      framework.HeatReciprocityRealizesSelectedCoefficientEquality) :
    framework.toReciprocalTransportContext
      |>.EstablishedReciprocalTransportAt
        (framework.reciprocalTransportModelAt framework.zeroField) :=
  framework.toReciprocalTransportContext
    |>.applicable_route_establishes_field_reversed_reciprocity
      (framework.onsager_heat_inputs_make_shared_reciprocal_route_applicable
        setup nearEquilibrium zeroFieldFixed regression window correlation identification
          calculation coefficientBridge)

/--
Physical Review pp. 417-419 realizes the direct shared route: two distinct
energy-displacement variables undergo macroscopic average regression, their
two-time correlation is reversal symmetric, and the resulting off-diagonal
heat coefficient is reciprocal at zero field.
-/
theorem onsager_heat_route_realizes_nonvacuous_reciprocal_transport
    (framework : ReciprocalRelationsFramework T)
    (setup : framework.FluctuationRegressionSetup)
    (nearEquilibrium :
      framework.nearEquilibrium framework.heatConduction)
    (zeroFieldFixed : framework.ZeroFieldFixedByReversal)
    (regression : framework.RegressionAssumption)
    (window : framework.IntermediateRegressionWindow)
    (correlation : framework.CorrelationSymmetryCalculation)
    (identification :
      framework.correlationIdentifiesAntisymmetricCoefficient
        framework.selectedCorrelation framework.antisymmetricCoefficient)
    (calculation : framework.HeatReciprocityCalculation)
    (coefficientBridge :
      framework.HeatReciprocityRealizesSelectedCoefficientEquality) :
    (framework.reciprocalTransportModelAt framework.zeroField
      |>.NonvacuousReciprocalTransportAt) :=
  framework.toReciprocalTransportContext
    |>.established_transport_exhibits_nonvacuous_reciprocal_transport
      (framework.onsager_heat_route_establishes_shared_reciprocal_transport
        setup nearEquilibrium zeroFieldFixed regression window correlation
          identification calculation coefficientBridge)

/--
The selected zero-field motion reversal is a physical symmetry before the
independent regression and coefficient calculations are used. This is the
Onsager realization of the shared microscopic field-reversal projection.
-/
theorem onsager_heat_setup_realizes_microscopic_field_reversal_physical_symmetry
    (framework : ReciprocalRelationsFramework T)
    (setup : framework.FluctuationRegressionSetup)
    (nearEquilibrium :
      framework.nearEquilibrium framework.heatConduction)
    (zeroFieldFixed : framework.ZeroFieldFixedByReversal) :
    (framework.reciprocalTransportModelAt framework.zeroField
      |>.DirectMicroscopicFieldReversalPhysicalSymmetryAt) :=
  framework.reciprocalTransportModelAt framework.zeroField
    |>.direct_setup_realizes_microscopic_field_reversal_physical_symmetry
      (framework.fluctuation_setup_realizes_shared_reciprocal_setup
        setup nearEquilibrium zeroFieldFixed).2

theorem onsager_heat_route_realizes_shared_reciprocal_transport
    (framework : ReciprocalRelationsFramework T)
    (setup : framework.FluctuationRegressionSetup)
    (nearEquilibrium :
      framework.nearEquilibrium framework.heatConduction)
    (zeroFieldFixed : framework.ZeroFieldFixedByReversal)
    (regression : framework.RegressionAssumption)
    (window : framework.IntermediateRegressionWindow)
    (correlation : framework.CorrelationSymmetryCalculation)
    (identification :
      framework.correlationIdentifiesAntisymmetricCoefficient
        framework.selectedCorrelation framework.antisymmetricCoefficient)
    (calculation : framework.HeatReciprocityCalculation)
    (coefficientBridge :
      framework.HeatReciprocityRealizesSelectedCoefficientEquality) :
    framework.toReciprocalTransportContext
      |>.FieldReversedParityReciprocityAt
        (framework.reciprocalTransportModelAt framework.zeroField) := by
  exact
    (framework.toReciprocalTransportContext
      |>.established_transport_exposes_reciprocity
        (framework.onsager_heat_route_establishes_shared_reciprocal_transport
          setup nearEquilibrium zeroFieldFixed regression window correlation identification
            calculation coefficientBridge))

theorem onsager_heat_route_realizes_ordinary_zero_field_reciprocity
    (framework : ReciprocalRelationsFramework T)
    (setup : framework.FluctuationRegressionSetup)
    (nearEquilibrium :
      framework.nearEquilibrium framework.heatConduction)
    (zeroFieldFixed : framework.ZeroFieldFixedByReversal)
    (regression : framework.RegressionAssumption)
    (window : framework.IntermediateRegressionWindow)
    (correlation : framework.CorrelationSymmetryCalculation)
    (identification :
      framework.correlationIdentifiesAntisymmetricCoefficient
        framework.selectedCorrelation framework.antisymmetricCoefficient)
    (calculation : framework.HeatReciprocityCalculation)
    (coefficientBridge :
      framework.HeatReciprocityRealizesSelectedCoefficientEquality) :
    ∀ left right,
      framework.kineticCoefficientValue left right framework.zeroField =
        framework.kineticCoefficientValue right left framework.zeroField := by
  intro left right
  have shared :=
    framework.onsager_heat_route_realizes_shared_reciprocal_transport
      setup nearEquilibrium zeroFieldFixed regression window correlation
        identification calculation coefficientBridge
  have specialized :=
    framework.toReciprocalTransportContext
      |>.same_parity_pair_has_ordinary_field_reversed_reciprocity
        (framework.reciprocalTransportModelAt framework.zeroField)
        shared left right rfl
  change (framework.reverseField framework.zeroField = framework.zeroField) at zeroFieldFixed
  change
    framework.kineticCoefficientValue left right framework.zeroField =
      framework.kineticCoefficientValue right left
        (framework.reverseField framework.zeroField) at specialized
  rw [zeroFieldFixed] at specialized
  exact specialized

theorem onsager_heat_route_realizes_selected_cross_force_reciprocity
    (framework : ReciprocalRelationsFramework T)
    (setup : framework.FluctuationRegressionSetup)
    (nearEquilibrium :
      framework.nearEquilibrium framework.heatConduction)
    (zeroFieldFixed : framework.ZeroFieldFixedByReversal)
    (regression : framework.RegressionAssumption)
    (window : framework.IntermediateRegressionWindow)
    (correlation : framework.CorrelationSymmetryCalculation)
    (identification :
      framework.correlationIdentifiesAntisymmetricCoefficient
        framework.selectedCorrelation framework.antisymmetricCoefficient)
    (calculation : framework.HeatReciprocityCalculation)
    (coefficientBridge :
      framework.HeatReciprocityRealizesSelectedCoefficientEquality) :
    framework.SelectedCrossForcePair ∧
      framework.kineticCoefficientValue framework.selectedForce₁
          framework.selectedForce₂ framework.zeroField =
        framework.kineticCoefficientValue framework.selectedForce₂
          framework.selectedForce₁ framework.zeroField := by
  have established :=
    framework.onsager_heat_route_establishes_shared_reciprocal_transport
      setup nearEquilibrium zeroFieldFixed regression window correlation
        identification calculation coefficientBridge
  have selected :=
    framework.toReciprocalTransportContext
      |>.established_transport_exposes_selected_reciprocity established
  have selectedRelation := selected.2
  change
    framework.kineticCoefficientValue framework.selectedForce₁
        framework.selectedForce₂ framework.zeroField =
      TimeReversalParity.sign TimeReversalParity.even *
        TimeReversalParity.sign TimeReversalParity.even *
          framework.kineticCoefficientValue framework.selectedForce₂
            framework.selectedForce₁
              (framework.reverseField framework.zeroField) at selectedRelation
  change framework.reverseField framework.zeroField = framework.zeroField at zeroFieldFixed
  rw [zeroFieldFixed] at selectedRelation
  exact
    ⟨setup.2.2.2.2.2.2.2,
      by simpa [TimeReversalParity.sign] using selectedRelation⟩

theorem onsager_heat_route_realizes_every_shared_reciprocal_transport_claim
    (framework : ReciprocalRelationsFramework T)
    (setup : framework.FluctuationRegressionSetup)
    (nearEquilibrium :
      framework.nearEquilibrium framework.heatConduction)
    (zeroFieldFixed : framework.ZeroFieldFixedByReversal)
    (regression : framework.RegressionAssumption)
    (window : framework.IntermediateRegressionWindow)
    (correlation : framework.CorrelationSymmetryCalculation)
    (identification :
      framework.correlationIdentifiesAntisymmetricCoefficient
        framework.selectedCorrelation framework.antisymmetricCoefficient)
    (calculation : framework.HeatReciprocityCalculation)
    (coefficientBridge :
      framework.HeatReciprocityRealizesSelectedCoefficientEquality) :
    ∀ claim,
      framework.toReciprocalTransportContext
        |>.ReciprocalTransportClaimHoldsAt
          (framework.reciprocalTransportModelAt framework.zeroField)
          claim :=
  framework.toReciprocalTransportContext
    |>.established_transport_realizes_every_shared_claim
      (framework.onsager_heat_route_establishes_shared_reciprocal_transport
        setup nearEquilibrium zeroFieldFixed regression window correlation identification
          calculation coefficientBridge)

/--
The paper's selected equilibrium crystal and fluctuation ensemble supply the
theory/model and model/world bridges. Grounding also consumes the selected
reversible near-equilibrium setup, but no regression, correlation, or
coefficient output.
-/
theorem onsager_heat_model_inputs_establish_theory_model_grounding
    (framework : ReciprocalRelationsFramework T)
    (setup : framework.FluctuationRegressionSetup)
    (nearEquilibrium :
      framework.nearEquilibrium framework.heatConduction)
    (zeroFieldFixed : framework.ZeroFieldFixedByReversal) :
    framework.toReciprocalTransportContext
      |>.TheoryModelGroundingAt
        framework.toReciprocalTransportInterpretation
        .linearIrreversibleThermodynamics
        .selectedAnisotropicCrystal
        (framework.reciprocalTransportModelAt framework.zeroField) := by
  have sharedSetup :=
    framework.fluctuation_setup_realizes_shared_reciprocal_setup
      setup nearEquilibrium zeroFieldFixed
  have theoryUse :
      framework.toReciprocalTransportInterpretation
        |>.theoryUsesTransportModel
          .linearIrreversibleThermodynamics
          (framework.reciprocalTransportModelAt framework.zeroField) :=
    ⟨rfl, rfl,
      framework.reciprocal_transport_model_retains_paper_semantics,
      setup.1, setup.2.2.1⟩
  have represents :
      framework.toReciprocalTransportInterpretation
        |>.transportModelRepresentsWorld
          (framework.reciprocalTransportModelAt framework.zeroField)
          .selectedAnisotropicCrystal :=
    ⟨rfl, framework.reciprocal_transport_model_retains_paper_semantics,
      rfl, setup.2.1, setup.2.2.2.1⟩
  apply framework.toReciprocalTransportContext
    |>.theory_model_inputs_establish_grounding
      framework.toReciprocalTransportInterpretation
      .linearIrreversibleThermodynamics .selectedAnisotropicCrystal
      (framework.reciprocalTransportModelAt framework.zeroField)
      framework.reciprocal_transport_model_retains_paper_semantics
      sharedSetup theoryUse represents
  · intro _claim claimHolds
    exact claimHolds
  · intro _claim claimHolds
    exact claimHolds

theorem onsager_heat_route_establishes_theory_model_grounded_reciprocal_transport
    (framework : ReciprocalRelationsFramework T)
    (setup : framework.FluctuationRegressionSetup)
    (nearEquilibrium :
      framework.nearEquilibrium framework.heatConduction)
    (zeroFieldFixed : framework.ZeroFieldFixedByReversal)
    (regression : framework.RegressionAssumption)
    (window : framework.IntermediateRegressionWindow)
    (correlation : framework.CorrelationSymmetryCalculation)
    (identification :
      framework.correlationIdentifiesAntisymmetricCoefficient
        framework.selectedCorrelation framework.antisymmetricCoefficient)
    (calculation : framework.HeatReciprocityCalculation)
    (coefficientBridge :
      framework.HeatReciprocityRealizesSelectedCoefficientEquality) :
    framework.toReciprocalTransportContext
      |>.TheoryModelGroundedReciprocalTransportAt
        framework.toReciprocalTransportInterpretation
        .linearIrreversibleThermodynamics
        .selectedAnisotropicCrystal
        (framework.reciprocalTransportModelAt framework.zeroField) := by
  have established :=
    framework.onsager_heat_route_establishes_shared_reciprocal_transport
      setup nearEquilibrium zeroFieldFixed regression window correlation identification
        calculation coefficientBridge
  exact
    framework.toReciprocalTransportContext
      |>.established_transport_and_grounding_establish_theory_model_grounded_transport
        established
        (framework
          |>.onsager_heat_model_inputs_establish_theory_model_grounding
            setup nearEquilibrium zeroFieldFixed)

theorem onsager_heat_route_transfers_every_shared_reciprocal_transport_claim
    (framework : ReciprocalRelationsFramework T)
    (setup : framework.FluctuationRegressionSetup)
    (nearEquilibrium :
      framework.nearEquilibrium framework.heatConduction)
    (zeroFieldFixed : framework.ZeroFieldFixedByReversal)
    (regression : framework.RegressionAssumption)
    (window : framework.IntermediateRegressionWindow)
    (correlation : framework.CorrelationSymmetryCalculation)
    (identification :
      framework.correlationIdentifiesAntisymmetricCoefficient
        framework.selectedCorrelation framework.antisymmetricCoefficient)
    (calculation : framework.HeatReciprocityCalculation)
    (coefficientBridge :
      framework.HeatReciprocityRealizesSelectedCoefficientEquality) :
    ∀ claim,
      (framework.toReciprocalTransportContext
        |>.toTheoryModelContext
          framework.toReciprocalTransportInterpretation
        |>.theoryEntails
          (reciprocalTransportTheoryAt
            OnsagerTransportTheory.linearIrreversibleThermodynamics
            (framework.reciprocalTransportModelAt framework.zeroField))
          claim ()) ∧
        (framework.toReciprocalTransportContext
          |>.toTheoryModelContext
            framework.toReciprocalTransportInterpretation
          |>.trueIn
            (reciprocalTransportWorldAt
              OnsagerTransportWorld.selectedAnisotropicCrystal
              (framework.reciprocalTransportModelAt framework.zeroField))
            claim ()) := by
  exact
    framework.toReciprocalTransportContext
      |>.grounded_transport_transfers_complete_route_to_theory_and_world
        (framework
          |>.onsager_heat_route_establishes_theory_model_grounded_reciprocal_transport
            setup nearEquilibrium zeroFieldFixed regression window correlation identification
              calculation coefficientBridge)

def RegressionApproximationSetup
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.timeMuchGreaterThan
      framework.observationInterval framework.microscopicLag ∧
    framework.timeMuchLessThan
      framework.observationInterval framework.macroscopicRelaxationTime ∧
    framework.bodyLargeComparedWithMeanFreePath framework.anisotropicCrystal ∧
    framework.averageFluctuationGrowsForNegativeTime
      framework.anisotropicCrystal framework.selectedDistribution ∧
    framework.averageFluctuationDecaysForPositiveTime
      framework.anisotropicCrystal framework.selectedDistribution

def RegressionApproximationCalculation
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.RegressionApproximationSetup →
    framework.accelerationLagNegligible
        framework.anisotropicCrystal framework.macroscopicRegime ∧
      framework.validity.validAt
        framework.anisotropicCrystal framework.macroscopicRegime ∧
      ¬framework.validity.validAt
        framework.anisotropicCrystal framework.microscopicLagRegime ∧
      ¬framework.conductionLawAppliedThroughZeroTime
        framework.anisotropicCrystal

def RegressionApproximationResult
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.accelerationLagNegligible
      framework.anisotropicCrystal framework.macroscopicRegime ∧
    framework.validity.validAt
      framework.anisotropicCrystal framework.macroscopicRegime ∧
    ¬framework.validity.validAt
      framework.anisotropicCrystal framework.microscopicLagRegime ∧
    ¬framework.conductionLawAppliedThroughZeroTime
      framework.anisotropicCrystal ∧
    framework.averageFluctuationGrowsForNegativeTime
      framework.anisotropicCrystal framework.selectedDistribution ∧
    framework.averageFluctuationDecaysForPositiveTime
      framework.anisotropicCrystal framework.selectedDistribution

theorem intermediate_time_and_large_body_conditions_control_regression
    (framework : ReciprocalRelationsFramework T)
    (setup : framework.RegressionApproximationSetup)
    (calculation : framework.RegressionApproximationCalculation) :
    framework.RegressionApproximationResult := by
  have result := calculation setup
  exact
    ⟨result.1, result.2.1, result.2.2.1, result.2.2.2,
      setup.2.2.2.1, setup.2.2.2.2⟩

theorem macroscopic_conduction_validity_realizes_regime_semantics
    (framework : ReciprocalRelationsFramework T)
    (result : framework.RegressionApproximationResult) :
    framework.validity.validAt
      framework.anisotropicCrystal framework.macroscopicRegime :=
  result.2.1

/-- Equations (5.1)-(5.3), with actual spatial fields and their analytic domains. -/
def resistanceRepresentation
    (framework : ReciprocalRelationsFramework T) (process : T.Process) : Prop :=
  process = framework.heatConduction ∧
    framework.dissipationFormulaReadout.PositiveTemperatureAt ∧
      framework.dissipationFormulaReadout.DifferentiabilityDomainAt ∧
        framework.dissipationFormulaReadout.IntegralDomainAt ∧
          framework.dissipationFormulaReadout.PointwiseConstitutiveAt framework.physicalHeatFlow

def reciprocalResistanceCoefficients
    (framework : ReciprocalRelationsFramework T) (process : T.Process) : Prop :=
  process = framework.heatConduction ∧ framework.dissipationFormulaReadout.ReciprocalResistanceAt

def quadraticDissipationPotential
    (framework : ReciprocalRelationsFramework T) (process : T.Process)
    (dissipation : T.Dissipation) : Prop :=
  process = framework.heatConduction ∧ dissipation = framework.selectedDissipation ∧
    framework.dissipationFormulaReadout.PairingIntegralCalculationAt ∧
      ∀ scale flow,
        framework.dissipationFormulaReadout.functionalData.dissipation (scale • flow) =
          scale ^ 2 * framework.dissipationFormulaReadout.functionalData.dissipation flow

def forcesAreDissipationGradient
    (framework : ReciprocalRelationsFramework T) (process : T.Process)
    (dissipation : T.Dissipation) : Prop :=
  process = framework.heatConduction ∧ dissipation = framework.selectedDissipation ∧
    ∀ flow variation,
      HasDerivAt (fun scale : Real =>
        framework.dissipationFormulaReadout.functionalData.dissipation (flow + scale • variation))
        (framework.dissipationFormulaReadout.functionalData.resistancePairing variation flow) 0

/-- Equation (5.10) is retained only at the selected constitutive flow. -/
def twiceDissipationEqualsEntropyProduction
    (framework : ReciprocalRelationsFramework T) (process : T.Process)
    (dissipation : T.Dissipation) : Prop :=
  process = framework.heatConduction ∧ dissipation = framework.selectedDissipation ∧
    framework.dissipationFormulaReadout.EntropyIntegralCalculationAt ∧
      framework.dissipationFormulaReadout.functionalData.entropySupply framework.physicalHeatFlow =
        2 * framework.dissipationFormulaReadout.functionalData.dissipation framework.physicalHeatFlow

/-- Isolation defines a family of admissible flows, not a claim that the
separately selected open-boundary steady flow is also isolated. -/
def boundaryIsIsolated
    (framework : ReciprocalRelationsFramework T) (boundary : T.BoundaryCondition) : Prop :=
  ∀ flow, framework.boundaryFlowAdmissibleAt boundary flow ↔
    framework.dissipationFormulaReadout.IsolatedAt flow

def entropyExchangeVanishesAtBoundary
    (framework : ReciprocalRelationsFramework T) (boundary : T.BoundaryCondition) : Prop :=
  ∀ flow, framework.boundaryFlowAdmissibleAt boundary flow ->
    framework.dissipationFormulaReadout.boundaryEntropyRate flow = 0

def prescribedTemperatureVariationalMaximum
    (framework : ReciprocalRelationsFramework T) (process : T.Process)
    (boundary : T.BoundaryCondition) (dissipation : T.Dissipation) : Prop :=
  process = framework.heatConduction ∧ boundary = framework.prescribedTemperatureBoundary ∧
    dissipation = framework.selectedDissipation ∧
      framework.dissipationFormulaReadout.functionalData.MaximumAt framework.physicalHeatFlow ∧
        framework.dissipationFormulaReadout.functionalData.UniqueMaximumAt framework.physicalHeatFlow

def isolatedEntropyMinusDissipationMaximum
    (framework : ReciprocalRelationsFramework T) (process : T.Process)
    (boundary : T.BoundaryCondition) (dissipation : T.Dissipation) : Prop :=
  process = framework.heatConduction ∧ dissipation = framework.selectedDissipation ∧
    ∀ physical, framework.dissipationFormulaReadout.functionalData.ConstitutiveAt physical ->
      framework.boundaryFlowAdmissibleAt boundary physical ->
      ∀ trial, framework.boundaryFlowAdmissibleAt boundary trial ->
        framework.dissipationFormulaReadout.systemEntropyRate trial -
            framework.dissipationFormulaReadout.functionalData.dissipation trial ≤
          framework.dissipationFormulaReadout.systemEntropyRate physical -
            framework.dissipationFormulaReadout.functionalData.dissipation physical

def DissipationLocalSetup
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.resistanceRepresentation framework.heatConduction

def DissipationSetup
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.heatTransportCoefficientsReciprocal framework.anisotropicCrystal ∧
    framework.DissipationLocalSetup

/-- The remaining calculation inputs identify inverse matrices and actual
integrals; they do not supply a potential-gradient or variational conclusion. -/
def DissipationPotentialCalculation
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.DissipationSetup ->
    framework.dissipationFormulaReadout.InverseConductivityAt ∧
      framework.dissipationFormulaReadout.ReciprocalConductivityAt ∧
        framework.dissipationFormulaReadout.PairingIntegralCalculationAt ∧
          framework.dissipationFormulaReadout.EntropyIntegralCalculationAt

/-- Green's identity and strictly positive dissipation are the remaining
inputs for (5.11). Nonnegative entropy production alone does not give uniqueness. -/
def VariationalCalculation
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.dissipationFormulaReadout.GreenEntropyBalanceAt ∧
    framework.dissipationFormulaReadout.functionalData.StrictDissipationAt

def IsolatedBoundarySetup
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.boundaryIsIsolated framework.isolatedBoundary

/-- Equation (5.12) restricts every trial flow; it does not assert a maximum. -/
def IsolatedVariationalSpecialization
    (framework : ReciprocalRelationsFramework T) : Prop :=
  ∀ flow, framework.boundaryFlowAdmissibleAt framework.isolatedBoundary flow ->
    framework.dissipationFormulaReadout.IsolatedAt flow

theorem an_isolated_boundary_has_actual_zero_entropy_exchange
    (framework : ReciprocalRelationsFramework T) (isolated : framework.IsolatedBoundarySetup) :
    framework.entropyExchangeVanishesAtBoundary framework.isolatedBoundary := by
  intro flow admissible
  exact framework.dissipationFormulaReadout.zero_normal_heat_flux_has_zero_boundary_entropy_exchange
    flow ((isolated flow).mp admissible)

theorem the_isolated_boundary_setup_supplies_the_trial_flow_restriction
    (framework : ReciprocalRelationsFramework T) (isolated : framework.IsolatedBoundarySetup) :
    framework.IsolatedVariationalSpecialization :=
  fun flow admissible => (isolated flow).mp admissible

theorem source_resistance_and_spatial_calculations_give_actual_variational_inputs
    (framework : ReciprocalRelationsFramework T) (setup : framework.DissipationSetup)
    (calculation : framework.DissipationPotentialCalculation) :
    framework.dissipationFormulaReadout.ReciprocalResistanceAt ∧
      framework.dissipationFormulaReadout.functionalData.ReciprocalAt ∧
        framework.dissipationFormulaReadout.functionalData.ConstitutiveAt framework.physicalHeatFlow ∧
          framework.dissipationFormulaReadout.PairingIntegralCalculationAt ∧
            framework.dissipationFormulaReadout.EntropyIntegralCalculationAt := by
  obtain ⟨inverse, reciprocal, pairing, entropy⟩ := calculation setup
  obtain ⟨_, _temperature, _differentiable, _integrable, pointwise⟩ := setup.2
  have resistance :=
    framework.dissipationFormulaReadout.inverse_reciprocal_conductivity_has_reciprocal_resistance
      inverse reciprocal
  exact ⟨resistance,
    framework.dissipationFormulaReadout.the_actual_spatial_resistance_pairing_inherits_reciprocity
      resistance pairing,
    framework.dissipationFormulaReadout.the_pointwise_heat_law_identifies_the_actual_entropy_force
      pairing entropy framework.physicalHeatFlow pointwise,
    pairing, entropy⟩

def DissipationVariationalResult
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.reciprocalResistanceCoefficients framework.heatConduction ∧
    framework.quadraticDissipationPotential
      framework.heatConduction framework.selectedDissipation ∧
    framework.forcesAreDissipationGradient
      framework.heatConduction framework.selectedDissipation ∧
    framework.twiceDissipationEqualsEntropyProduction
      framework.heatConduction framework.selectedDissipation ∧
    framework.prescribedTemperatureVariationalMaximum
      framework.heatConduction framework.prescribedTemperatureBoundary framework.selectedDissipation ∧
    framework.boundaryIsIsolated framework.isolatedBoundary ∧
    framework.entropyExchangeVanishesAtBoundary framework.isolatedBoundary ∧
    framework.isolatedEntropyMinusDissipationMaximum
      framework.heatConduction framework.isolatedBoundary framework.selectedDissipation

theorem reciprocal_resistance_yields_dissipation_variational_principles
    (framework : ReciprocalRelationsFramework T)
    (setup : framework.DissipationSetup)
    (potential : framework.DissipationPotentialCalculation)
    (variation : framework.VariationalCalculation)
    (isolated : framework.IsolatedBoundarySetup)
    (zeroExchange : framework.entropyExchangeVanishesAtBoundary framework.isolatedBoundary)
    (specialization : framework.IsolatedVariationalSpecialization) :
    framework.DissipationVariationalResult := by
  obtain ⟨resistance, reciprocal, constitutive, pairing, entropy⟩ :=
    framework.source_resistance_and_spatial_calculations_give_actual_variational_inputs setup potential
  have nonnegative :=
    framework.dissipationFormulaReadout.functionalData.strict_dissipation_is_nonnegative variation.2
  have maximum :=
    framework.dissipationFormulaReadout.functionalData.nonnegative_dissipation_makes_the_constitutive_flow_a_maximum
      reciprocal nonnegative framework.physicalHeatFlow constitutive
  have unique :=
    framework.dissipationFormulaReadout.functionalData.strict_dissipation_also_gives_uniqueness
      reciprocal variation.2 framework.physicalHeatFlow constitutive
  refine ⟨⟨rfl, resistance⟩,
    ⟨rfl, rfl, pairing,
      framework.dissipationFormulaReadout.functionalData.the_actual_dissipation_is_quadratic⟩,
    ⟨rfl, rfl, fun flow direction =>
      framework.dissipationFormulaReadout.functionalData.reciprocal_resistance_gives_the_actual_potential_gradient
        reciprocal flow direction⟩,
    ⟨rfl, rfl, entropy,
      framework.dissipationFormulaReadout.functionalData.the_entropy_identity_holds_at_the_constitutive_flow
        framework.physicalHeatFlow constitutive⟩,
    ⟨rfl, rfl, rfl, maximum, unique⟩, isolated, zeroExchange, rfl, rfl, ?_⟩
  intro physical physicalLaw physicalBoundary trial trialBoundary
  have physicalMaximum :=
    framework.dissipationFormulaReadout.functionalData.nonnegative_dissipation_makes_the_constitutive_flow_a_maximum
      reciprocal nonnegative physical physicalLaw
  exact framework.dissipationFormulaReadout.the_isolated_variation_keeps_the_boundary_constraint
    variation.1 physical (specialization physical physicalBoundary)
    physicalMaximum trial (specialization trial trialBoundary)

def divergenceFree
    (framework : ReciprocalRelationsFramework T) (process : T.Process) : Prop :=
  process = framework.stationaryHeatFlow ∧
    framework.dissipationFormulaReadout.StationaryAt framework.physicalHeatFlow

def stationaryVariationalMaximum
    (framework : ReciprocalRelationsFramework T) (process : T.Process)
    (boundary : T.BoundaryCondition) (dissipation : T.Dissipation) : Prop :=
  process = framework.stationaryHeatFlow ∧ boundary = framework.prescribedTemperatureBoundary ∧
    dissipation = framework.selectedDissipation ∧
    ∀ trial, framework.dissipationFormulaReadout.StationaryAt trial ->
      framework.dissipationFormulaReadout.boundaryEntropyRate trial -
          framework.dissipationFormulaReadout.functionalData.dissipation trial ≤
        framework.dissipationFormulaReadout.boundaryEntropyRate framework.physicalHeatFlow -
          framework.dissipationFormulaReadout.functionalData.dissipation framework.physicalHeatFlow

noncomputable def obstacleNormalFluxAt
    (framework : ReciprocalRelationsFramework T) (flow : T.Flow) (position : HeatPosition) : Real :=
  ∑ axis, framework.obstacleNormalAt position axis *
    framework.dissipationFormulaReadout.flowValueAt flow position axis

def constraintApplied
    (framework : ReciprocalRelationsFramework T) (process : T.Process)
    (constraint : T.Constraint) : Prop :=
  process = framework.stationaryHeatFlow ∧ constraint = framework.obstacleConstraint ∧
    ∀ᵐ position ∂framework.obstacleSurfaceMeasure,
      framework.obstacleNormalFluxAt framework.constrainedHeatFlow position = 0

def entropyProductionNotIncreasedByConstraint
    (framework : ReciprocalRelationsFramework T) (process : T.Process)
    (constraint : T.Constraint) : Prop :=
  process = framework.stationaryHeatFlow ∧ constraint = framework.obstacleConstraint ∧
    framework.dissipationFormulaReadout.boundaryEntropyRate framework.constrainedHeatFlow ≤
      framework.dissipationFormulaReadout.boundaryEntropyRate framework.physicalHeatFlow

def prescribedFluxLeastDissipation
    (framework : ReciprocalRelationsFramework T) (process : T.Process)
    (boundary : T.BoundaryCondition) (dissipation : T.Dissipation) : Prop :=
  process = framework.stationaryHeatFlow ∧ boundary = framework.prescribedFluxBoundary ∧
    dissipation = framework.selectedDissipation ∧
    framework.dissipationFormulaReadout.CompatibleNormalFluxAt framework.prescribedNormalFluxValue ∧
    framework.dissipationFormulaReadout.PrescribedNormalFluxAt
      framework.prescribedNormalFluxValue framework.physicalHeatFlow ∧
    ∀ trial, framework.dissipationFormulaReadout.StationaryAt trial ->
      framework.dissipationFormulaReadout.PrescribedNormalFluxAt framework.prescribedNormalFluxValue trial ->
        framework.dissipationFormulaReadout.functionalData.dissipation framework.physicalHeatFlow ≤
          framework.dissipationFormulaReadout.functionalData.dissipation trial

def StationaryFlowLocalSetup
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.divergenceFree framework.stationaryHeatFlow

def StationaryFlowSetup
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.DissipationVariationalResult ∧ framework.StationaryFlowLocalSetup

/-- Equations (6.1), (6.3), and (6.7), with the actual additional obstacle
restriction and fixed prescribed normal flux. The common temperature and
resistance functionals remain frozen throughout this comparison. -/
def StationaryFlowCalculation
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.StationaryFlowSetup ->
    framework.dissipationFormulaReadout.GreenEntropyBalanceAt ∧
      framework.dissipationFormulaReadout.StationaryPowerConstraintAt framework.constrainedHeatFlow ∧
      (∀ᵐ position ∂framework.obstacleSurfaceMeasure,
        framework.obstacleNormalFluxAt framework.constrainedHeatFlow position = 0) ∧
      framework.dissipationFormulaReadout.CompatibleNormalFluxAt framework.prescribedNormalFluxValue ∧
      framework.dissipationFormulaReadout.PrescribedNormalFluxAt
        framework.prescribedNormalFluxValue framework.physicalHeatFlow

def StationaryFlowResult
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.divergenceFree framework.stationaryHeatFlow ∧
    framework.stationaryVariationalMaximum
      framework.stationaryHeatFlow framework.prescribedTemperatureBoundary framework.selectedDissipation ∧
    framework.constraintApplied framework.stationaryHeatFlow framework.obstacleConstraint ∧
    framework.entropyProductionNotIncreasedByConstraint framework.stationaryHeatFlow framework.obstacleConstraint ∧
    framework.prescribedFluxLeastDissipation
      framework.stationaryHeatFlow framework.prescribedFluxBoundary framework.selectedDissipation

theorem stationary_flow_obeys_obstacle_and_prescribed_flux_principles
    (framework : ReciprocalRelationsFramework T)
    (setup : framework.StationaryFlowSetup)
    (calculation : framework.StationaryFlowCalculation) :
    framework.StationaryFlowResult := by
  obtain ⟨balance, constrained, obstacle, compatible, prescribed⟩ := calculation setup
  obtain ⟨_, _, _, identity, temperatureMaximum, _, _, _⟩ := setup.1
  obtain ⟨_, _, _, maximum, _⟩ := temperatureMaximum
  have stationary := setup.2.2
  have powerIdentity := identity.2.2.2
  have supply := balance framework.physicalHeatFlow
  rw [framework.dissipationFormulaReadout.zero_divergence_has_zero_system_entropy_rate
    framework.physicalHeatFlow stationary, zero_add, powerIdentity] at supply
  have physicalConstraint :
      framework.dissipationFormulaReadout.StationaryPowerConstraintAt framework.physicalHeatFlow :=
    ⟨stationary, supply⟩
  have entropyBound :=
    framework.dissipationFormulaReadout.stationary_power_constraints_turn_the_variational_maximum_into_an_entropy_bound
      balance framework.physicalHeatFlow physicalConstraint maximum framework.constrainedHeatFlow constrained
  refine ⟨setup.2, ⟨rfl, rfl, rfl, ?_⟩, ⟨rfl, rfl, obstacle⟩,
    ⟨rfl, rfl, entropyBound⟩, rfl, rfl, rfl, compatible, prescribed, ?_⟩
  · intro trial trialStationary
    simpa only [framework.dissipationFormulaReadout.stationary_flow_turns_the_actual_functional_into_boundary_entropy_minus_dissipation
      balance trial trialStationary,
      framework.dissipationFormulaReadout.stationary_flow_turns_the_actual_functional_into_boundary_entropy_minus_dissipation
        balance framework.physicalHeatFlow stationary] using maximum trial
  · intro trial trialStationary trialPrescribed
    exact framework.dissipationFormulaReadout.prescribed_normal_flux_gives_least_dissipation_among_stationary_trials
      balance framework.prescribedNormalFluxValue framework.physicalHeatFlow stationary prescribed maximum
        trial trialStationary trialPrescribed

def MagneticSystemLocalSetup
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.ordinarySameFieldReciprocity
      framework.heatConduction framework.zeroField ∧
    framework.externalFieldPresent
      framework.heatConduction framework.magneticField ∧
    framework.externalFieldPresent
      framework.electricConduction framework.magneticField ∧
    framework.observedTransverseResponse
      framework.heatConduction framework.magneticField
        framework.righiLeducEffect ∧
    framework.observedTransverseResponse
      framework.electricConduction framework.magneticField framework.hallEffect

def MagneticSystemSetup
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.FluctuationReciprocityResult ∧
    framework.DissipationVariationalResult ∧
      framework.MagneticSystemLocalSetup

def MagneticOrdinaryFailureCalculation
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.MagneticSystemSetup →
    ¬framework.ordinaryTimeReversalInvariant
        framework.heatConduction framework.magneticField ∧
      ¬framework.ordinarySameFieldReciprocity
        framework.heatConduction framework.magneticField ∧
      ¬framework.leastDissipationPrincipleValid
        framework.heatConduction framework.magneticField

def MagneticModifiedReversalCalculation
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.MagneticSystemSetup →
    framework.fieldReversedWithVelocities
        framework.heatConduction framework.magneticField ∧
      framework.modifiedReversalInvariant
        framework.heatConduction framework.magneticField

def MagneticQualificationResult
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.ordinarySameFieldReciprocity
      framework.heatConduction framework.zeroField ∧
    ¬framework.ordinaryTimeReversalInvariant
      framework.heatConduction framework.magneticField ∧
    ¬framework.ordinarySameFieldReciprocity
      framework.heatConduction framework.magneticField ∧
    ¬framework.leastDissipationPrincipleValid
      framework.heatConduction framework.magneticField ∧
    framework.fieldReversedWithVelocities
      framework.heatConduction framework.magneticField ∧
    framework.modifiedReversalInvariant
      framework.heatConduction framework.magneticField

def CoriolisSystemSetup
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.rotatingFramePresent
      framework.viscousFluidFlow framework.rotatingFrame ∧
    framework.coriolisForcePresent
      framework.viscousFluidFlow framework.rotatingFrame
        framework.coriolisEffect

def CoriolisQualificationCalculation
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.CoriolisSystemSetup →
    ¬framework.ordinaryRotationReversalInvariant
        framework.viscousFluidFlow framework.rotatingFrame ∧
      ¬framework.leastDissipationPrincipleValidInFrame
        framework.viscousFluidFlow framework.rotatingFrame

def CoriolisQualificationResult
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.rotatingFramePresent
      framework.viscousFluidFlow framework.rotatingFrame ∧
    framework.coriolisForcePresent
      framework.viscousFluidFlow framework.rotatingFrame
        framework.coriolisEffect ∧
    ¬framework.ordinaryRotationReversalInvariant
      framework.viscousFluidFlow framework.rotatingFrame ∧
    ¬framework.leastDissipationPrincipleValidInFrame
      framework.viscousFluidFlow framework.rotatingFrame

def NonreversibleQualificationResult
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.MagneticQualificationResult ∧
    framework.CoriolisQualificationResult

theorem magnetic_field_requires_modified_reversal
    (framework : ReciprocalRelationsFramework T)
    (setup : framework.MagneticSystemSetup)
    (failure : framework.MagneticOrdinaryFailureCalculation)
    (modified : framework.MagneticModifiedReversalCalculation) :
    framework.MagneticQualificationResult := by
  have failureResult := failure setup
  have modifiedResult := modified setup
  exact
    ⟨setup.2.2.1, failureResult.1, failureResult.2.1,
      failureResult.2.2, modifiedResult.1, modifiedResult.2⟩

theorem coriolis_rotation_qualifies_ordinary_reversal_and_dissipation
    (framework : ReciprocalRelationsFramework T)
    (setup : framework.CoriolisSystemSetup)
    (calculation : framework.CoriolisQualificationCalculation) :
    framework.CoriolisQualificationResult := by
  have result := calculation setup
  exact ⟨setup.1, setup.2, result.1, result.2⟩

theorem magnetic_field_reversal_and_coriolis_rotation_require_separate_qualifications
    (framework : ReciprocalRelationsFramework T)
    (magneticSetup : framework.MagneticSystemSetup)
    (magneticFailure : framework.MagneticOrdinaryFailureCalculation)
    (magneticModified : framework.MagneticModifiedReversalCalculation)
    (coriolisSetup : framework.CoriolisSystemSetup)
    (coriolisQualification : framework.CoriolisQualificationCalculation) :
    framework.NonreversibleQualificationResult := by
  exact
    ⟨framework.magnetic_field_requires_modified_reversal
        magneticSetup magneticFailure magneticModified,
      framework.coriolis_rotation_qualifies_ordinary_reversal_and_dissipation
        coriolisSetup coriolisQualification⟩

theorem magnetic_and_coriolis_results_form_nonreversible_qualification
    (framework : ReciprocalRelationsFramework T)
    (magnetic : framework.MagneticQualificationResult)
    (coriolis : framework.CoriolisQualificationResult) :
    framework.NonreversibleQualificationResult :=
  ⟨magnetic, coriolis⟩

def PartIScopeLocalSetup
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.anisotropicHeatConductionTreatedInPartI
      framework.anisotropicCrystal ∧
    framework.generalTransportTheoremAnnounced
      framework.generalTransportDescription ∧
    framework.generalTransportDevelopmentDeferredToPartII
      framework.generalTransportDescription

def PartIScopeSetup
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.heatTransportCoefficientsReciprocal framework.anisotropicCrystal ∧
    framework.EstablishedCrystalSpiralAssessment ∧
    framework.PartIScopeLocalSetup

def PartIScopeAssessment
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.PartIScopeSetup →
    ¬framework.generalTransportTheoremProvedInPartI
      framework.generalTransportDescription

def QualifiedPartIConclusion
    (framework : ReciprocalRelationsFramework T) : Prop :=
  framework.anisotropicHeatConductionTreatedInPartI
      framework.anisotropicCrystal ∧
    framework.heatTransportCoefficientsReciprocal framework.anisotropicCrystal ∧
    framework.EstablishedCrystalSpiralAssessment ∧
    framework.generalTransportTheoremAnnounced
      framework.generalTransportDescription ∧
    framework.generalTransportDevelopmentDeferredToPartII
      framework.generalTransportDescription ∧
    ¬framework.generalTransportTheoremProvedInPartI
      framework.generalTransportDescription

theorem part_i_proves_heat_conduction_and_defers_general_transport
    (framework : ReciprocalRelationsFramework T)
    (setup : framework.PartIScopeSetup)
    (assessment : framework.PartIScopeAssessment) :
    framework.QualifiedPartIConclusion :=
  ⟨setup.2.2.1, setup.1, setup.2.1, setup.2.2.2.1,
    setup.2.2.2.2,
    assessment setup⟩

namespace Countermodels

structure ReducedEntropyProductionReadout where
  diagonalOne : ℝ
  diagonalTwo : ℝ
  crossForward : ℝ
  crossReverse : ℝ

def EntropyProductionNonnegative
    (readout : ReducedEntropyProductionReadout) : Prop :=
  ∀ forceOne forceTwo,
    0 ≤ readout.diagonalOne * forceOne ^ 2 +
      (readout.crossForward + readout.crossReverse) * forceOne * forceTwo +
        readout.diagonalTwo * forceTwo ^ 2

def ReciprocalCrossCoefficients
    (readout : ReducedEntropyProductionReadout) : Prop :=
  readout.crossForward = readout.crossReverse

def positiveEntropyWithoutReciprocity : ReducedEntropyProductionReadout where
  diagonalOne := 1
  diagonalTwo := 1
  crossForward := 1
  crossReverse := -1

theorem positive_entropy_production_does_not_imply_reciprocity :
    EntropyProductionNonnegative positiveEntropyWithoutReciprocity ∧
      ¬ReciprocalCrossCoefficients positiveEntropyWithoutReciprocity := by
  constructor
  · intro forceOne forceTwo
    dsimp [positiveEntropyWithoutReciprocity]
    nlinarith [sq_nonneg forceOne, sq_nonneg forceTwo]
  · norm_num [ReciprocalCrossCoefficients,
      positiveEntropyWithoutReciprocity]

structure ReducedChemicalCycleReadout where
  populationA : ℝ
  populationB : ℝ
  populationC : ℝ
  rateAB : ℝ
  rateBA : ℝ
  rateBC : ℝ
  rateCB : ℝ
  rateCA : ℝ
  rateAC : ℝ

def StationaryChemicalCycle (readout : ReducedChemicalCycleReadout) : Prop :=
  0 < readout.populationA ∧
    0 < readout.populationB ∧
      0 < readout.populationC ∧
        0 < readout.rateAB ∧
          0 < readout.rateBA ∧
            0 < readout.rateBC ∧
              0 < readout.rateCB ∧
                0 < readout.rateCA ∧
                  0 < readout.rateAC ∧
                    readout.rateAB * readout.populationA +
                        readout.rateAC * readout.populationA =
                      readout.rateBA * readout.populationB +
                        readout.rateCA * readout.populationC ∧
                    readout.rateBA * readout.populationB +
                        readout.rateBC * readout.populationB =
                      readout.rateAB * readout.populationA +
                        readout.rateCB * readout.populationC ∧
                    readout.rateCA * readout.populationC +
                        readout.rateCB * readout.populationC =
                      readout.rateAC * readout.populationA +
                        readout.rateBC * readout.populationB

def DetailedBalance (readout : ReducedChemicalCycleReadout) : Prop :=
  readout.rateAB * readout.populationA =
      readout.rateBA * readout.populationB ∧
    readout.rateBC * readout.populationB =
      readout.rateCB * readout.populationC ∧
    readout.rateCA * readout.populationC =
      readout.rateAC * readout.populationA

def circulatingChemicalCycle : ReducedChemicalCycleReadout where
  populationA := 1
  populationB := 1
  populationC := 1
  rateAB := 2
  rateBA := 1
  rateBC := 2
  rateCB := 1
  rateCA := 2
  rateAC := 1

theorem equilibrium_and_stationary_cycle_do_not_imply_detailed_balance :
    StationaryChemicalCycle circulatingChemicalCycle ∧
      circulatingChemicalCycle.rateAB = circulatingChemicalCycle.rateBC ∧
      circulatingChemicalCycle.rateBC = circulatingChemicalCycle.rateCA ∧
      ¬DetailedBalance circulatingChemicalCycle := by
  norm_num [StationaryChemicalCycle, DetailedBalance,
    circulatingChemicalCycle]

inductive TestRealization where
  | slow
  | fast
deriving DecidableEq

def realizationRate : TestRealization → ℝ
  | .slow => 0
  | .fast => 2

def ensembleAverageMatchesMacroscopicLaw : Prop :=
  (realizationRate .slow + realizationRate .fast) / 2 = 1

def everyRealizationMatchesMacroscopicLaw : Prop :=
  ∀ realization, realizationRate realization = 1

theorem ensemble_average_regression_does_not_imply_pathwise_regression :
    ensembleAverageMatchesMacroscopicLaw ∧
      ¬everyRealizationMatchesMacroscopicLaw := by
  constructor
  · norm_num [ensembleAverageMatchesMacroscopicLaw, realizationRate]
  · intro everyRealization
    have slowRate := everyRealization .slow
    simp [realizationRate] at slowRate

def asymptoticValidity : ValidityContext Unit ℝ where
  validAt _ lag := 1 < lag ∧ lag < 100

theorem macroscopic_validity_does_not_extend_through_microscopic_lag :
    asymptoticValidity.validAt () 10 ∧
      ¬asymptoticValidity.validAt () (1 / 2) := by
  norm_num [asymptoticValidity]

structure ReducedFieldTransportReadout where
  magneticField : ℝ
  crossForwardAtField : ℝ
  crossReverseAtField : ℝ
  crossReverseAtReversedField : ℝ

def SameFieldReciprocity (readout : ReducedFieldTransportReadout) : Prop :=
  readout.crossForwardAtField = readout.crossReverseAtField

def ModifiedFieldReversal (readout : ReducedFieldTransportReadout) : Prop :=
  readout.crossForwardAtField = readout.crossReverseAtReversedField

def zeroFieldTransport : ReducedFieldTransportReadout where
  magneticField := 0
  crossForwardAtField := 1
  crossReverseAtField := 1
  crossReverseAtReversedField := 1

def magneticTransport : ReducedFieldTransportReadout where
  magneticField := 1
  crossForwardAtField := 1
  crossReverseAtField := -1
  crossReverseAtReversedField := 1

theorem zero_field_reciprocity_does_not_imply_magnetic_same_field_reciprocity :
    zeroFieldTransport.magneticField = 0 ∧
      SameFieldReciprocity zeroFieldTransport ∧
      0 < magneticTransport.magneticField ∧
      ModifiedFieldReversal magneticTransport ∧
      ¬SameFieldReciprocity magneticTransport := by
  norm_num [SameFieldReciprocity, ModifiedFieldReversal,
    zeroFieldTransport, magneticTransport]

structure ReducedRotatingTransportReadout where
  angularVelocity : ℝ
  crossForward : ℝ
  crossReverse : ℝ

def OrdinaryRotationReversal
    (readout : ReducedRotatingTransportReadout) : Prop :=
  readout.angularVelocity = 0

def OrdinaryLeastDissipationInFrame
    (readout : ReducedRotatingTransportReadout) : Prop :=
  readout.crossForward = readout.crossReverse

def inertialTransport : ReducedRotatingTransportReadout where
  angularVelocity := 0
  crossForward := 1
  crossReverse := 1

def rotatingTransport : ReducedRotatingTransportReadout where
  angularVelocity := 1
  crossForward := 1
  crossReverse := -1

theorem inertial_stokes_principle_does_not_extend_to_rotating_frame :
    OrdinaryRotationReversal inertialTransport ∧
      OrdinaryLeastDissipationInFrame inertialTransport ∧
      ¬OrdinaryRotationReversal rotatingTransport ∧
      ¬OrdinaryLeastDissipationInFrame rotatingTransport := by
  norm_num [OrdinaryRotationReversal, OrdinaryLeastDissipationInFrame,
    inertialTransport, rotatingTransport]

structure ReducedPartIScopeReadout where
  heatCrossForward : ℝ
  heatCrossReverse : ℝ
  generalCrossForward : ℝ
  generalCrossReverse : ℝ

def AnisotropicHeatReciprocity (readout : ReducedPartIScopeReadout) : Prop :=
  readout.heatCrossForward = readout.heatCrossReverse

def GeneralTransportReciprocity (readout : ReducedPartIScopeReadout) : Prop :=
  readout.generalCrossForward = readout.generalCrossReverse

def heatOnlyReciprocity : ReducedPartIScopeReadout where
  heatCrossForward := 1
  heatCrossReverse := 1
  generalCrossForward := 1
  generalCrossReverse := 0

theorem anisotropic_heat_result_does_not_prove_general_transport_theorem :
    AnisotropicHeatReciprocity heatOnlyReciprocity ∧
      ¬GeneralTransportReciprocity heatOnlyReciprocity := by
  norm_num [AnisotropicHeatReciprocity, GeneralTransportReciprocity,
    heatOnlyReciprocity]

structure ReducedRegressionBridgeReadout where
  forwardMicroscopicRate : ℝ
  reverseMicroscopicRate : ℝ
  ensembleRegressionRate : ℝ
  macroscopicRelaxationRate : ℝ
  macroscopicCrossForward : ℝ
  macroscopicCrossReverse : ℝ

def MicroscopicReversible (readout : ReducedRegressionBridgeReadout) : Prop :=
  0 < readout.forwardMicroscopicRate ∧
    readout.forwardMicroscopicRate = readout.reverseMicroscopicRate

def RegressionBridge (readout : ReducedRegressionBridgeReadout) : Prop :=
  readout.ensembleRegressionRate = readout.macroscopicRelaxationRate

def MacroscopicReciprocity (readout : ReducedRegressionBridgeReadout) : Prop :=
  readout.macroscopicCrossForward = readout.macroscopicCrossReverse

def reversibleWithoutRegression : ReducedRegressionBridgeReadout where
  forwardMicroscopicRate := 1
  reverseMicroscopicRate := 1
  ensembleRegressionRate := 1
  macroscopicRelaxationRate := 2
  macroscopicCrossForward := 1
  macroscopicCrossReverse := 0

theorem microscopic_reversibility_without_regression_bridge_does_not_yield_reciprocity :
    MicroscopicReversible reversibleWithoutRegression ∧
      ¬RegressionBridge reversibleWithoutRegression ∧
      ¬MacroscopicReciprocity reversibleWithoutRegression := by
  norm_num [MicroscopicReversible, RegressionBridge,
    MacroscopicReciprocity, reversibleWithoutRegression]

structure ReducedSpiralSearchReadout where
  sensitivityThreshold : ℝ
  observedSpiralCoefficient : ℝ
  reciprocityResidual : ℝ

def SpiralSearchSensitive (readout : ReducedSpiralSearchReadout) : Prop :=
  0 < readout.sensitivityThreshold ∧ readout.sensitivityThreshold < 1

def SpiralObserved (readout : ReducedSpiralSearchReadout) : Prop :=
  readout.sensitivityThreshold < |readout.observedSpiralCoefficient|

def ReciprocityEstablishedBySpiralSearch
    (readout : ReducedSpiralSearchReadout) : Prop :=
  readout.reciprocityResidual = 0

noncomputable def sensitiveNullSpiralSearch : ReducedSpiralSearchReadout where
  sensitivityThreshold := 1 / 100
  observedSpiralCoefficient := 0
  reciprocityResidual := 1 / 2

theorem sensitive_null_spiral_search_does_not_establish_reciprocity :
    SpiralSearchSensitive sensitiveNullSpiralSearch ∧
      ¬SpiralObserved sensitiveNullSpiralSearch ∧
      ¬ReciprocityEstablishedBySpiralSearch sensitiveNullSpiralSearch := by
  norm_num [SpiralSearchSensitive, SpiralObserved,
    ReciprocityEstablishedBySpiralSearch, sensitiveNullSpiralSearch]

def PositiveChemicalRateLaw
    (readout : ChemicalTriangleFormulaReadout Unit) : Prop :=
  readout.FormulaDomainAt ∧
    0 < readout.rateABValue ∧
      0 < readout.rateBAValue ∧
        0 < readout.rateACValue ∧
          0 < readout.rateCAValue ∧
            0 < readout.rateBCValue ∧
              0 < readout.rateCBValue

def wrongChemicalTriangleFormula : ChemicalTriangleFormulaReadout Unit where
  selectedProcess := ()
  gasConstantValue := 1
  temperatureValue := 1
  freeEnergyMinimumValue := 0
  freeEnergyValue := 1
  amountAValue := 1
  amountBValue := 1
  amountCValue := 1
  equilibriumAmountAValue := 1
  equilibriumAmountBValue := 1
  equilibriumAmountCValue := 1
  displacementAValue := 0
  displacementBValue := 0
  displacementCValue := 0
  freeEnergyVariationValueAt := fun _ _ _ => 0
  forceAValue := 0
  forceBValue := 0
  forceCValue := 0
  rateABValue := 1
  rateBAValue := 1
  rateACValue := 1
  rateCAValue := 1
  rateBCValue := 1
  rateCBValue := 1
  displacementRateAValue := 0
  displacementRateBValue := 0
  displacementRateCValue := 0

theorem a_named_chemical_rate_law_does_not_supply_equations_three_seven_through_three_ten :
    PositiveChemicalRateLaw wrongChemicalTriangleFormula ∧
      ¬wrongChemicalTriangleFormula.SourceFormulaAt := by
  constructor
  · norm_num [PositiveChemicalRateLaw,
      ChemicalTriangleFormulaReadout.FormulaDomainAt,
      wrongChemicalTriangleFormula]
  · intro formulas
    have freeEnergyFormula := formulas.2.1
    norm_num [ChemicalTriangleFormulaReadout.EquationThreeSevenAt,
      ChemicalTriangleFormulaReadout.idealFreeEnergyAt,
      wrongChemicalTriangleFormula] at freeEnergyFormula

def equilibriumChemicalTriangleFormula : ChemicalTriangleFormulaReadout Unit :=
  { wrongChemicalTriangleFormula with freeEnergyValue := 0 }

theorem the_positive_chemical_reference_realizes_the_constrained_source_formulas :
    PositiveChemicalRateLaw equilibriumChemicalTriangleFormula ∧
      equilibriumChemicalTriangleFormula.SourceFormulaAt := by
  have domain : equilibriumChemicalTriangleFormula.FormulaDomainAt := by
    norm_num [ChemicalTriangleFormulaReadout.FormulaDomainAt,
      equilibriumChemicalTriangleFormula, wrongChemicalTriangleFormula]
  refine ⟨?_, domain, ?_, ?_, ?_, ?_⟩
  · norm_num [PositiveChemicalRateLaw, ChemicalTriangleFormulaReadout.FormulaDomainAt,
      equilibriumChemicalTriangleFormula, wrongChemicalTriangleFormula]
  · norm_num [ChemicalTriangleFormulaReadout.EquationThreeSevenAt, ChemicalTriangleFormulaReadout.idealFreeEnergyAt,
      equilibriumChemicalTriangleFormula, wrongChemicalTriangleFormula]
  · norm_num [ChemicalTriangleFormulaReadout.EquationThreeEightAt, equilibriumChemicalTriangleFormula, wrongChemicalTriangleFormula]
  · apply (equilibriumChemicalTriangleFormula.equation_three_nine_is_the_calibrated_logarithmic_force domain).2
    norm_num [ChemicalTriangleFormulaReadout.logarithmicForceAt, equilibriumChemicalTriangleFormula, wrongChemicalTriangleFormula]
  · norm_num [ChemicalTriangleFormulaReadout.EquationThreeTenAt, ChemicalTriangleFormulaReadout.forceLawRatesAt,
      ChemicalTriangleFormulaReadout.massActionRatesAt, ChemicalTriangleFormulaReadout.linearizedForceAt,
      equilibriumChemicalTriangleFormula, wrongChemicalTriangleFormula]
    funext species
    fin_cases species <;> rfl

/-- The source variation is correct on fixed-number directions, but it is
not the derivative along a direction that adds chemical amount. -/
theorem changing_total_amount_is_not_the_fixed_number_variation :
    equilibriumChemicalTriangleFormula.SourceFormulaAt ∧
      HasDerivAt (fun parameter => equilibriumChemicalTriangleFormula.idealFreeEnergyAt
        (1 + parameter) 1 1) 1 0 ∧
      equilibriumChemicalTriangleFormula.freeEnergyVariationValueAt 1 0 0 = 0 ∧
      ¬HasDerivAt (fun parameter => equilibriumChemicalTriangleFormula.idealFreeEnergyAt
        (1 + parameter) 1 1)
        (equilibriumChemicalTriangleFormula.freeEnergyVariationValueAt 1 0 0) 0 := by
  have source := the_positive_chemical_reference_realizes_the_constrained_source_formulas.2
  have derivative : HasDerivAt (fun parameter => equilibriumChemicalTriangleFormula.idealFreeEnergyAt
      (1 + parameter) 1 1) 1 0 := by
    simpa [equilibriumChemicalTriangleFormula, wrongChemicalTriangleFormula, Real.log_one] using
      equilibriumChemicalTriangleFormula.actual_free_energy_derivative_includes_the_number_change source.1 1 0 0
  refine ⟨source, derivative, rfl, ?_⟩
  intro incorrect
  have equal := derivative.unique incorrect
  norm_num [equilibriumChemicalTriangleFormula, wrongChemicalTriangleFormula] at equal

theorem constrained_variations_do_not_select_the_absolute_logarithmic_forces :
    ({ equilibriumChemicalTriangleFormula with
        forceAValue := 1
        forceBValue := 1
        forceCValue := 1 } : ChemicalTriangleFormulaReadout Unit).EquationThreeEightAt ∧
      ¬({ equilibriumChemicalTriangleFormula with
        forceAValue := 1
        forceBValue := 1
        forceCValue := 1 } : ChemicalTriangleFormulaReadout Unit).EquationThreeNineAt := by
  constructor
  · simpa only [equilibriumChemicalTriangleFormula, wrongChemicalTriangleFormula, zero_add] using
      equilibriumChemicalTriangleFormula.a_common_force_shift_preserves_equation_three_eight
        the_positive_chemical_reference_realizes_the_constrained_source_formulas.2.2.2.1 1
  · norm_num [ChemicalTriangleFormulaReadout.EquationThreeNineAt,
      ChemicalTriangleFormulaReadout.logarithmicForceAt,
      equilibriumChemicalTriangleFormula, wrongChemicalTriangleFormula]

/-- Positive nearby amounts (1+s, 2-s, 1) about a detailed-balanced reference
(1,2,1). The rate convention is the paper's destination-first convention. -/
noncomputable def displacedChemicalTriangleFormula (displacement : ℝ) : ChemicalTriangleFormulaReadout Unit :=
  { equilibriumChemicalTriangleFormula with
    freeEnergyValue := (1 + displacement) * Real.log (1 + displacement) +
      (2 - displacement) * Real.log ((2 - displacement) / 2)
    amountAValue := 1 + displacement
    amountBValue := 2 - displacement
    equilibriumAmountBValue := 2
    displacementAValue := displacement
    displacementBValue := -displacement
    freeEnergyVariationValueAt := fun deltaA deltaB _ =>
      Real.log (1 + displacement) * deltaA + Real.log ((2 - displacement) / 2) * deltaB
    forceAValue := -Real.log (1 + displacement)
    forceBValue := -Real.log ((2 - displacement) / 2)
    rateBAValue := 2
    rateBCValue := 2
    displacementRateAValue := -4 * displacement
    displacementRateBValue := 4 * displacement }

theorem the_displaced_family_has_positive_source_data
    (displacement : ℝ) (lower : -1 < displacement) (upper : displacement < 2) :
    PositiveChemicalRateLaw (displacedChemicalTriangleFormula displacement) ∧
      (displacedChemicalTriangleFormula displacement).SourceFormulaAt := by
  have domain : (displacedChemicalTriangleFormula displacement).FormulaDomainAt := by
    norm_num [ChemicalTriangleFormulaReadout.FormulaDomainAt, displacedChemicalTriangleFormula,
      equilibriumChemicalTriangleFormula, wrongChemicalTriangleFormula]
    constructor <;> linarith
  refine ⟨?_, domain, ?_, ?_, ?_, ?_⟩
  · exact ⟨domain, by norm_num [displacedChemicalTriangleFormula, equilibriumChemicalTriangleFormula, wrongChemicalTriangleFormula]⟩
  · simp [ChemicalTriangleFormulaReadout.EquationThreeSevenAt, ChemicalTriangleFormulaReadout.idealFreeEnergyAt,
      displacedChemicalTriangleFormula, equilibriumChemicalTriangleFormula, wrongChemicalTriangleFormula]
  · dsimp [ChemicalTriangleFormulaReadout.EquationThreeEightAt,
      displacedChemicalTriangleFormula, equilibriumChemicalTriangleFormula, wrongChemicalTriangleFormula]
    refine ⟨by ring, by ring, by ring, by ring, ?_⟩
    intro deltaA deltaB deltaC conserving
    ring
  · apply ((displacedChemicalTriangleFormula displacement).equation_three_nine_is_the_calibrated_logarithmic_force domain).2
    simp [ChemicalTriangleFormulaReadout.logarithmicForceAt,
      displacedChemicalTriangleFormula, equilibriumChemicalTriangleFormula, wrongChemicalTriangleFormula]
  · constructor
    · funext species
      fin_cases species <;> norm_num [ChemicalTriangleFormulaReadout.massActionRatesAt,
        displacedChemicalTriangleFormula, equilibriumChemicalTriangleFormula, wrongChemicalTriangleFormula]
    · rw [(displacedChemicalTriangleFormula displacement).linearized_forces_reproduce_the_mass_action_displacement_rates domain]
      funext species
      fin_cases species <;> simp [ChemicalTriangleFormulaReadout.massActionRatesAt,
        displacedChemicalTriangleFormula, equilibriumChemicalTriangleFormula, wrongChemicalTriangleFormula] <;> ring

theorem the_displaced_family_keeps_a_detailed_balanced_reference (displacement : ℝ) :
    let readout := displacedChemicalTriangleFormula displacement
    readout.rateBAValue * readout.equilibriumAmountAValue = readout.rateABValue * readout.equilibriumAmountBValue ∧
      readout.rateCBValue * readout.equilibriumAmountBValue = readout.rateBCValue * readout.equilibriumAmountCValue ∧
      readout.rateACValue * readout.equilibriumAmountCValue = readout.rateCAValue * readout.equilibriumAmountAValue := by
  norm_num [displacedChemicalTriangleFormula, equilibriumChemicalTriangleFormula, wrongChemicalTriangleFormula]

theorem the_source_rate_law_reproduces_the_actual_displaced_kinetics
    (displacement : ℝ) (lower : -1 < displacement) (upper : displacement < 2) :
    let readout := displacedChemicalTriangleFormula displacement
    readout.massActionRatesAt readout.amountAValue readout.amountBValue readout.amountCValue =
      ![-4 * displacement, 4 * displacement, 0] := by
  exact ((displacedChemicalTriangleFormula displacement).source_formulas_use_the_actual_mass_action_rates
    (the_displaced_family_has_positive_source_data displacement lower upper).2).symm

theorem substituting_exact_forces_leaves_a_computed_rate_residual
    (displacement : ℝ) (lower : -1 < displacement) (upper : displacement < 2) :
    let readout := displacedChemicalTriangleFormula displacement
    readout.forceLawRatesAt readout.forceAValue readout.forceBValue readout.forceCValue 2 =
      Real.log ((1 + displacement) * ((2 - displacement) / 2) ^ 2) := by
  have first : 0 < 1 + displacement := by linarith
  have second : 0 < (2 - displacement) / 2 := by linarith
  rw [Real.log_mul first.ne' (pow_ne_zero 2 second.ne'), Real.log_pow]
  simp [ChemicalTriangleFormulaReadout.forceLawRatesAt,
    displacedChemicalTriangleFormula, equilibriumChemicalTriangleFormula, wrongChemicalTriangleFormula]

theorem the_exact_force_substitution_error_is_strict_at_positive_displacement
    (displacement : ℝ) (positive : 0 < displacement) (upper : displacement < 2) :
    let readout := displacedChemicalTriangleFormula displacement
    readout.forceLawRatesAt readout.forceAValue readout.forceBValue readout.forceCValue 2 < 0 := by
  dsimp only
  rw [substituting_exact_forces_leaves_a_computed_rate_residual displacement (by linarith) upper]
  apply Real.log_neg
  · exact mul_pos (by linarith) (sq_pos_of_pos (by linarith))
  · nlinarith [mul_pos (sq_pos_of_pos positive) (show 0 < 3 - displacement by linarith)]

theorem the_exact_force_substitution_still_agrees_to_first_order :
    (displacedChemicalTriangleFormula 0).forceLawRatesAt
      (displacedChemicalTriangleFormula 0).forceAValue
      (displacedChemicalTriangleFormula 0).forceBValue
      (displacedChemicalTriangleFormula 0).forceCValue 2 = 0 ∧
    HasDerivAt (fun displacement =>
      let readout := displacedChemicalTriangleFormula displacement
      readout.forceLawRatesAt readout.forceAValue readout.forceBValue readout.forceCValue 2) 0 0 := by
  constructor
  · simp [ChemicalTriangleFormulaReadout.forceLawRatesAt,
      displacedChemicalTriangleFormula, equilibriumChemicalTriangleFormula, wrongChemicalTriangleFormula]
  · have first : HasDerivAt (fun parameter : ℝ => Real.log (1 + parameter)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)
    have second : HasDerivAt (fun parameter : ℝ => Real.log ((2 - parameter) / 2)) (-(1 / 2)) 0 := by
      convert (((hasDerivAt_id (0 : ℝ)).const_sub 2).div_const 2).log (by norm_num) using 1
      norm_num
    have combined : HasDerivAt (fun parameter : ℝ => Real.log (1 + parameter) + 2 * Real.log ((2 - parameter) / 2)) 0 0 := by
      convert first.add (second.const_mul 2) using 1
      norm_num
    simpa [ChemicalTriangleFormulaReadout.forceLawRatesAt,
      displacedChemicalTriangleFormula, equilibriumChemicalTriangleFormula, wrongChemicalTriangleFormula,
      mul_comm (2 : ℝ)] using combined

theorem arbitrarily_small_displacements_do_not_make_the_linearized_substitution_exact
    (tolerance : ℝ) (positive : 0 < tolerance) :
    ∃ displacement : ℝ, 0 < displacement ∧ displacement < tolerance ∧
      PositiveChemicalRateLaw (displacedChemicalTriangleFormula displacement) ∧
      (displacedChemicalTriangleFormula displacement).SourceFormulaAt ∧
      (displacedChemicalTriangleFormula displacement).massActionRatesAt
        (1 + displacement) (2 - displacement) 1 2 = 0 ∧
      (displacedChemicalTriangleFormula displacement).forceLawRatesAt
        (displacedChemicalTriangleFormula displacement).forceAValue
        (displacedChemicalTriangleFormula displacement).forceBValue
        (displacedChemicalTriangleFormula displacement).forceCValue 2 < 0 := by
  let displacement := min (tolerance / 2) 1
  have lower : 0 < displacement := lt_min (by linarith) (by norm_num)
  have below : displacement < tolerance := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have upper : displacement < 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have source := the_displaced_family_has_positive_source_data displacement (by linarith) upper
  refine ⟨displacement, lower, below, source.1, source.2, ?_,
    the_exact_force_substitution_error_is_strict_at_positive_displacement displacement lower upper⟩
  have rates := congrFun (the_source_rate_law_reproduces_the_actual_displaced_kinetics displacement (by linarith) upper) 2
  exact rates

/-- Absolute smallness is not uniform relative smallness as the reference
amount varies. This tests the scalar force formula, not a full kinetic history. -/
theorem absolute_displacement_does_not_control_the_force_error_uniformly
    (cutoff : ℝ) (positive : 0 < cutoff) :
    ∃ reference displacement : ℝ, 0 < reference ∧ 0 < displacement ∧ displacement < cutoff ∧
      0 < reference + displacement ∧ displacement / reference = 1 ∧
      |equilibriumChemicalTriangleFormula.logarithmicForceAt (reference + displacement) reference -
        equilibriumChemicalTriangleFormula.linearizedForceAt displacement reference| = 1 - Real.log 2 ∧
      0 < 1 - Real.log 2 := by
  have referencePositive : 0 < cutoff / 2 := by linarith
  have ratio : (cutoff / 2 + cutoff / 2) / (cutoff / 2) = 2 := by
    field_simp
    ring
  have logBound : Real.log 2 < 1 := by
    have bound := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num)
    norm_num at bound
    exact bound
  refine ⟨cutoff / 2, cutoff / 2, referencePositive, referencePositive, by linarith,
    by linarith, div_self referencePositive.ne', ?_, by linarith⟩
  simp only [ChemicalTriangleFormulaReadout.logarithmicForceAt,
    ChemicalTriangleFormulaReadout.linearizedForceAt, equilibriumChemicalTriangleFormula,
    wrongChemicalTriangleFormula, one_mul, ratio, div_self referencePositive.ne']
  rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, abs_of_pos (by linarith)]

inductive OnsagerReversalTestVariable where
  | first
  | second
deriving DecidableEq

inductive OnsagerReversalTestField where
  | positive
  | negative
deriving DecidableEq

def onsagerMagneticReversalModel :
    ReciprocalTransportCalculationModel
      OnsagerReversalTestVariable Unit OnsagerReversalTestField where
  process := ()
  field := .positive
  leftVariable := .first
  rightVariable := .second
  reverseField
    | .positive => .negative
    | .negative => .positive
  parity := fun _ => .even
  kineticCoefficient
    | .first, .second, .positive => 1
    | .second, .first, .positive => -1
    | .first, .second, .negative => -1
    | .second, .first, .negative => 1
    | _, _, _ => 0
  nearEquilibrium := fun _ => True
  equilibriumFluctuations := fun _ => True
  microscopicReversalRelatesFields := fun _ _ target => target = .negative
  fieldReversalAdmissible := fun _ _ _ => True
  intermediateRegressionWindow := fun _ => True
  averageRegressionObeysMacroscopicLaw := fun _ => True
  correlationHasParityFieldReversal := fun _ _ => True

def onsagerMagneticReversalReadout :
    ReciprocalFieldReversalBoundaryReadout
      OnsagerReversalTestVariable Unit OnsagerReversalTestField where
  process := ()
  sourceField := .positive
  sameField := .positive
  targetField := .negative
  leftVariable := .first
  rightVariable := .second
  sourceFieldValue := magneticTransport.magneticField
  sameFieldValue := magneticTransport.magneticField
  targetFieldValue := -magneticTransport.magneticField
  forwardTrajectoryWeightValue := 1
  sameFieldReverseTrajectoryWeightValue := 2
  pairedReverseTrajectoryWeightValue := 1
  leftParity := .even
  rightParity := .even
  crossForwardAtSourceValue := magneticTransport.crossForwardAtField
  crossReverseAtSameFieldValue := magneticTransport.crossReverseAtField
  crossReverseAtTargetValue :=
    magneticTransport.crossReverseAtReversedField

/--
Onsager Part I, section 7: the Righi-Leduc/Hall-shaped cross coefficients are
reciprocal only after reversing the nonzero magnetic field together with the
microscopic motion. Ordinary same-field reversal and reciprocity both fail.
-/
theorem onsager_realizes_shared_field_reversal_boundary :
    onsagerMagneticReversalModel.MatchesFieldReversalBoundaryAt
        onsagerMagneticReversalReadout ∧
      onsagerMagneticReversalReadout.HasFieldReversedParityReciprocityAt ∧
        ¬onsagerMagneticReversalReadout.HasSameFieldMicroscopicBalanceAt ∧
          ¬onsagerMagneticReversalReadout.HasSameFieldParityReciprocityAt := by
  norm_num [
    ReciprocalTransportCalculationModel.MatchesFieldReversalBoundaryAt,
    ReciprocalFieldReversalBoundaryReadout.HasNonzeroFieldGeometryAt,
    ReciprocalFieldReversalBoundaryReadout.HasSameFieldMicroscopicBalanceAt,
    ReciprocalFieldReversalBoundaryReadout.HasFieldPairedMicroscopicBalanceAt,
    ReciprocalFieldReversalBoundaryReadout.HasFieldReversedParityReciprocityAt,
    ReciprocalFieldReversalBoundaryReadout.HasSameFieldParityReciprocityAt,
    onsagerMagneticReversalModel, onsagerMagneticReversalReadout,
    magneticTransport, TimeReversalParity.sign]

end Countermodels

end ReciprocalRelationsFramework

theorem heat_reciprocity_retains_regression_and_correlation_inputs
    {T : OnsagerTypes}
    (framework : ReciprocalRelationsFramework T)
    (setup : framework.FluctuationRegressionSetup)
    (regression : framework.RegressionAssumption)
    (correlation : framework.CorrelationSymmetryCalculation)
    (identification :
      framework.correlationIdentifiesAntisymmetricCoefficient
        framework.selectedCorrelation framework.antisymmetricCoefficient)
    (calculation : framework.HeatReciprocityCalculation) :
    framework.FluctuationReciprocityResult := by
  have sourceFormula :=
    framework.fluctuation_calculation_retains_equations_four_three_through_four_ten
      setup regression correlation identification calculation
  exact
    framework
      |>.fluctuation_regression_and_correlation_symmetry_yield_heat_reciprocity
        setup regression correlation identification calculation sourceFormula

theorem variational_principle_retains_reciprocity_and_explicit_calculations
    {T : OnsagerTypes}
    (framework : ReciprocalRelationsFramework T)
    (setup : framework.DissipationSetup)
    (potential : framework.DissipationPotentialCalculation)
    (variation : framework.VariationalCalculation)
    (isolated : framework.IsolatedBoundarySetup)
    (zeroExchange :
      framework.entropyExchangeVanishesAtBoundary framework.isolatedBoundary)
    (specialization : framework.IsolatedVariationalSpecialization) :
    framework.DissipationVariationalResult :=
  framework
    |>.reciprocal_resistance_yields_dissipation_variational_principles
      setup potential variation isolated zeroExchange specialization

theorem general_transport_conclusion_retains_deferred_status
    {T : OnsagerTypes}
    (framework : ReciprocalRelationsFramework T)
    (setup : framework.PartIScopeSetup)
    (assessment : framework.PartIScopeAssessment) :
    framework.QualifiedPartIConclusion :=
  framework.part_i_proves_heat_conduction_and_defers_general_transport
    setup assessment

end PhysicsLogic.Papers.Onsager1931
