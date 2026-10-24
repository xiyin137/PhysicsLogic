import PhysicsLogic.Framework.Conservation
import PhysicsLogic.Philosophy.Determination
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Casimir's Heat-Current Ambiguity

Original source: Casimir 1945, section 4, pp. 346-348, especially equation
(18) on p. 347. A tensor-generated current has the printed form L grad T.
An antisymmetric addition with vanishing column divergences preserves the
bulk divergence. Antisymmetry alone is insufficient. All derivatives below are
actual coordinate derivatives, not assigned tensor or current readouts.

Differentiability and equality of mixed partials are explicit mathematical
inputs. No vacuum extension, sample-shape convention, boundary condition,
Fourier inversion, or uniqueness of the physical representative is inferred.
The polynomial examples test the local argument; they are not fitted crystals.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Casimir1945.HeatCurrent

open PhysicsLogic.Framework.CoordinateCurrent
open PhysicsLogic.Philosophy.Determination
open scoped BigOperators

noncomputable section

abbrev Tensor (n : Nat) := Point n -> Fin n -> Fin n -> Real

def current {n : Nat} (tensor : Tensor n) (temperature : Point n -> Real) : Current n :=
  fun point row => ∑ column, tensor point row column * coordinateDerivative temperature point column

def TensorRegularAt {n : Nat} (tensor : Tensor n) (point : Point n) : Prop :=
  ∀ row column, DifferentiableAt Real
    (fun value => tensor (Function.update point row value) row column) (point row)

def GradientRegularAt {n : Nat} (temperature : Point n -> Real) (point : Point n) : Prop :=
  (∀ column, DifferentiableAt Real
    (fun value => temperature (Function.update point column value)) (point column)) ∧
  ∀ row column, DifferentiableAt Real
    (fun value => coordinateDerivative temperature (Function.update point row value) column) (point row)

def MixedPartialsAgreeAt {n : Nat} (temperature : Point n -> Real) (point : Point n) : Prop :=
  ∀ row column,
    coordinateDerivative (fun location => coordinateDerivative temperature location column) point row =
      coordinateDerivative (fun location => coordinateDerivative temperature location row) point column

def AntisymmetricAt {n : Nat} (tensor : Tensor n) (point : Point n) : Prop :=
  ∀ row column, tensor point row column = -tensor point column row

def ColumnDivergenceZeroAt {n : Nat} (tensor : Tensor n) (point : Point n) : Prop :=
  ∀ column, ∑ row, coordinateDerivative (fun location => tensor location row column) point row = 0

theorem current_has_actual_component_derivatives {n : Nat}
    (tensor : Tensor n) (temperature : Point n -> Real) (point : Point n)
    (tensorRegular : TensorRegularAt tensor point)
    (gradientRegular : GradientRegularAt temperature point) (row : Fin n) :
    HasDerivAt (fun value => current tensor temperature (Function.update point row value) row)
      (∑ column,
        (coordinateDerivative (fun location => tensor location row column) point row *
            coordinateDerivative temperature point column +
          tensor point row column *
            coordinateDerivative (fun location => coordinateDerivative temperature location column) point row))
      (point row) := by
  apply HasDerivAt.fun_sum
  intro column _
  simpa only [coordinateDerivative, Function.update_eq_self] using
    (tensorRegular row column).hasDerivAt.mul (gradientRegular.2 row column).hasDerivAt

theorem tensor_current_is_regular {n : Nat}
    (tensor : Tensor n) (temperature : Point n -> Real) (point : Point n)
    (tensorRegular : TensorRegularAt tensor point)
    (gradientRegular : GradientRegularAt temperature point) :
    RegularAt (current tensor temperature) point :=
  fun row => (current_has_actual_component_derivatives tensor temperature point
    tensorRegular gradientRegular row).differentiableAt

theorem divergence_retains_both_product_rule_terms {n : Nat}
    (tensor : Tensor n) (temperature : Point n -> Real) (point : Point n)
    (tensorRegular : TensorRegularAt tensor point)
    (gradientRegular : GradientRegularAt temperature point) :
    divergence (current tensor temperature) point =
      ∑ row, ∑ column,
        (coordinateDerivative (fun location => tensor location row column) point row *
            coordinateDerivative temperature point column +
          tensor point row column *
            coordinateDerivative (fun location => coordinateDerivative temperature location column) point row) := by
  apply Finset.sum_congr rfl
  intro row _
  exact (current_has_actual_component_derivatives tensor temperature point
    tensorRegular gradientRegular row).deriv

theorem antisymmetry_cancels_only_the_hessian_contraction {n : Nat}
    (tensor : Tensor n) (temperature : Point n -> Real) (point : Point n)
    (antisymmetric : AntisymmetricAt tensor point)
    (mixed : MixedPartialsAgreeAt temperature point) :
    (∑ row, ∑ column, tensor point row column *
      coordinateDerivative (fun location => coordinateDerivative temperature location column) point row) = 0 := by
  have reversed :
      (∑ row, ∑ column, tensor point row column *
        coordinateDerivative (fun location => coordinateDerivative temperature location column) point row) =
      -(∑ row, ∑ column, tensor point row column *
        coordinateDerivative (fun location => coordinateDerivative temperature location column) point row) := by
    calc
      _ = ∑ row, ∑ column, tensor point column row *
          coordinateDerivative (fun location => coordinateDerivative temperature location row) point column :=
        Finset.sum_comm
      _ = ∑ row, ∑ column, -(tensor point row column *
          coordinateDerivative (fun location => coordinateDerivative temperature location column) point row) := by
        apply Finset.sum_congr rfl
        intro row _
        apply Finset.sum_congr rfl
        intro column _
        rw [antisymmetric column row, mixed column row, neg_mul]
      _ = _ := by simp only [Finset.sum_neg_distrib]
  linarith

theorem equation_eighteen_gives_actual_zero_divergence {n : Nat}
    (tensor : Tensor n) (temperature : Point n -> Real) (point : Point n)
    (tensorRegular : TensorRegularAt tensor point)
    (gradientRegular : GradientRegularAt temperature point)
    (mixed : MixedPartialsAgreeAt temperature point)
    (antisymmetric : AntisymmetricAt tensor point)
    (columns : ColumnDivergenceZeroAt tensor point) :
    divergence (current tensor temperature) point = 0 := by
  rw [divergence_retains_both_product_rule_terms tensor temperature point tensorRegular gradientRegular]
  simp only [Finset.sum_add_distrib]
  rw [antisymmetry_cancels_only_the_hessian_contraction tensor temperature point antisymmetric mixed,
    add_zero, Finset.sum_comm]
  simp only [← Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro column _
  rw [columns column, zero_mul]

theorem equation_eighteen_preserves_the_bulk_current_divergence {n : Nat}
    (original tensor : Tensor n) (temperature : Point n -> Real) (point : Point n)
    (originalRegular : TensorRegularAt original point)
    (tensorRegular : TensorRegularAt tensor point)
    (gradientRegular : GradientRegularAt temperature point)
    (mixed : MixedPartialsAgreeAt temperature point)
    (antisymmetric : AntisymmetricAt tensor point)
    (columns : ColumnDivergenceZeroAt tensor point) :
    divergence (current (fun location row column => original location row column + tensor location row column)
      temperature) point = divergence (current original temperature) point := by
  let combined : Tensor n := fun location row column =>
    original location row column + tensor location row column
  have combinedRegular : TensorRegularAt combined point :=
    fun row column => (originalRegular row column).add (tensorRegular row column)
  have recovered : (fun location axis => current combined temperature location axis -
      current tensor temperature location axis) = current original temperature := by
    funext location axis
    simp [current, combined, add_mul, Finset.sum_add_distrib]
  have subtraction := divergence_sub (current combined temperature) (current tensor temperature) point
    (tensor_current_is_regular combined temperature point combinedRegular gradientRegular)
    (tensor_current_is_regular tensor temperature point tensorRegular gradientRegular)
  rw [recovered, equation_eighteen_gives_actual_zero_divergence tensor temperature point tensorRegular
    gradientRegular mixed antisymmetric columns, sub_zero] at subtraction
  exact subtraction.symm

def transpose {n : Nat} (tensor : Tensor n) : Tensor n :=
  fun point row column => tensor point column row

def antisymmetricPart {n : Nat} (tensor : Tensor n) : Tensor n :=
  fun point row column => (tensor point row column - tensor point column row) / 2

def symmetricPart {n : Nat} (tensor : Tensor n) : Tensor n :=
  fun point row column => (tensor point row column + tensor point column row) / 2

def SymmetricAt {n : Nat} (tensor : Tensor n) (point : Point n) : Prop :=
  ∀ row column, tensor point row column = tensor point column row

/-- The integrated kernel relation on p. 348, not an assumed coefficient symmetry.
The Fourier or distributional derivation of this relation remains an explicit input. -/
def ReciprocalOperatorAt {n : Nat} (tensor : Tensor n) (point : Point n) : Prop :=
  ∀ test : Point n -> Real, GradientRegularAt test point -> MixedPartialsAgreeAt test point ->
    divergence (current tensor test) point = divergence (current (transpose tensor) test) point

theorem coordinate_probe_has_actual_gradient {n : Nat} (column : Fin n) (point : Point n) :
    (fun axis => coordinateDerivative (fun location => location column) point axis) =
      fun axis => if axis = column then 1 else 0 := by
  funext axis
  by_cases same : axis = column
  · subst axis
    simp [coordinateDerivative, Function.update]
  · simp [coordinateDerivative, Function.update, same, Ne.symm same]

theorem coordinate_probe_has_regular_symmetric_derivatives {n : Nat}
    (column : Fin n) (point : Point n) :
    GradientRegularAt (fun location => location column) point ∧
      MixedPartialsAgreeAt (fun location => location column) point := by
  constructor
  · constructor
    · intro axis
      by_cases same : axis = column
      · subst axis
        simp [Function.update]
      · simp [Function.update, Ne.symm same]
    · intro row axis
      simp_rw [coordinate_probe_has_actual_gradient]
      exact differentiableAt_const _
  · intro row axis
    simp_rw [coordinate_probe_has_actual_gradient]
    simp [coordinateDerivative]

theorem coordinate_probe_selects_the_actual_tensor_column {n : Nat}
    (tensor : Tensor n) (column : Fin n) :
    current tensor (fun location => location column) = fun point row => tensor point row column := by
  funext point row
  simp only [current]
  simp_rw [coordinate_probe_has_actual_gradient]
  simp

theorem antisymmetric_part_is_antisymmetric {n : Nat} (tensor : Tensor n) (point : Point n) :
    AntisymmetricAt (antisymmetricPart tensor) point := by
  intro row column
  dsimp [antisymmetricPart]
  ring

theorem symmetric_part_is_symmetric {n : Nat} (tensor : Tensor n) (point : Point n) :
    SymmetricAt (symmetricPart tensor) point := by
  intro row column
  dsimp [symmetricPart]
  ring

theorem both_tensor_parts_are_regular {n : Nat} (tensor : Tensor n) (point : Point n)
    (regular : TensorRegularAt tensor point) (transposed : TensorRegularAt (transpose tensor) point) :
    TensorRegularAt (symmetricPart tensor) point ∧ TensorRegularAt (antisymmetricPart tensor) point := by
  exact ⟨fun row column => ((regular row column).add (transposed row column)).div_const 2,
    fun row column => ((regular row column).sub (transposed row column)).div_const 2⟩

theorem antisymmetric_column_divergence_is_the_actual_derivative_difference {n : Nat}
    (tensor : Tensor n) (point : Point n)
    (regular : TensorRegularAt tensor point) (transposed : TensorRegularAt (transpose tensor) point)
    (column : Fin n) :
    (∑ row, coordinateDerivative (fun location => antisymmetricPart tensor location row column) point row) =
      ((∑ row, coordinateDerivative (fun location => tensor location row column) point row) -
        ∑ row, coordinateDerivative (fun location => transpose tensor location row column) point row) / 2 := by
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro row _
  exact (((regular row column).hasDerivAt.sub (transposed row column).hasDerivAt).div_const 2).deriv

theorem reciprocal_operator_forces_zero_antisymmetric_column_divergences {n : Nat}
    (tensor : Tensor n) (point : Point n)
    (regular : TensorRegularAt tensor point) (transposed : TensorRegularAt (transpose tensor) point)
    (reciprocal : ReciprocalOperatorAt tensor point) :
    ColumnDivergenceZeroAt (antisymmetricPart tensor) point := by
  intro column
  have probe := coordinate_probe_has_regular_symmetric_derivatives column point
  have equality := reciprocal (fun location => location column) probe.1 probe.2
  rw [coordinate_probe_selects_the_actual_tensor_column,
    coordinate_probe_selects_the_actual_tensor_column] at equality
  rw [antisymmetric_column_divergence_is_the_actual_derivative_difference tensor point regular transposed]
  change (divergence (fun location row => tensor location row column) point -
    divergence (fun location row => transpose tensor location row column) point) / 2 = 0
  rw [equality, sub_self, zero_div]

theorem zero_antisymmetric_columns_preserve_the_actual_symmetric_representative {n : Nat}
    (tensor : Tensor n) (temperature : Point n -> Real) (point : Point n)
    (regular : TensorRegularAt tensor point) (transposed : TensorRegularAt (transpose tensor) point)
    (thermal : GradientRegularAt temperature point) (mixed : MixedPartialsAgreeAt temperature point)
    (columns : ColumnDivergenceZeroAt (antisymmetricPart tensor) point) :
    divergence (current (symmetricPart tensor) temperature) point =
      divergence (current tensor temperature) point := by
  have parts := both_tensor_parts_are_regular tensor point regular transposed
  have recover : (fun location row column => symmetricPart tensor location row column +
      antisymmetricPart tensor location row column) = tensor := by
    funext location row column
    dsimp [symmetricPart, antisymmetricPart]
    ring
  have equality := equation_eighteen_preserves_the_bulk_current_divergence
    (symmetricPart tensor) (antisymmetricPart tensor) temperature point parts.1 parts.2
    thermal mixed (antisymmetric_part_is_antisymmetric tensor point) columns
  rw [recover] at equality
  exact equality.symm

theorem reciprocal_operator_preserves_the_actual_symmetric_representative {n : Nat}
    (tensor : Tensor n) (temperature : Point n -> Real) (point : Point n)
    (regular : TensorRegularAt tensor point) (transposed : TensorRegularAt (transpose tensor) point)
    (thermal : GradientRegularAt temperature point) (mixed : MixedPartialsAgreeAt temperature point)
    (reciprocal : ReciprocalOperatorAt tensor point) :
    divergence (current (symmetricPart tensor) temperature) point =
      divergence (current tensor temperature) point :=
  zero_antisymmetric_columns_preserve_the_actual_symmetric_representative tensor temperature point
    regular transposed thermal mixed
    (reciprocal_operator_forces_zero_antisymmetric_column_divergences tensor point regular transposed reciprocal)

theorem zero_antisymmetric_columns_give_reciprocal_operator {n : Nat}
    (tensor : Tensor n) (point : Point n)
    (regular : TensorRegularAt tensor point) (transposed : TensorRegularAt (transpose tensor) point)
    (columns : ColumnDivergenceZeroAt (antisymmetricPart tensor) point) :
    ReciprocalOperatorAt tensor point := by
  have reversedColumns : ColumnDivergenceZeroAt (antisymmetricPart (transpose tensor)) point := by
    intro column
    have originalColumn := columns column
    rw [antisymmetric_column_divergence_is_the_actual_derivative_difference
      tensor point regular transposed] at originalColumn
    rw [antisymmetric_column_divergence_is_the_actual_derivative_difference
      (transpose tensor) point transposed regular]
    change ((∑ row, coordinateDerivative (fun location => transpose tensor location row column) point row) -
      ∑ row, coordinateDerivative (fun location => tensor location row column) point row) / 2 = 0
    linarith
  have sameSymmetricPart : symmetricPart (transpose tensor) = symmetricPart tensor := by
    funext location row column
    dsimp [symmetricPart, transpose]
    ring
  intro test thermal mixed
  have originalEquality := zero_antisymmetric_columns_preserve_the_actual_symmetric_representative
    tensor test point regular transposed thermal mixed columns
  have reversedEquality := zero_antisymmetric_columns_preserve_the_actual_symmetric_representative
    (transpose tensor) test point transposed regular thermal mixed reversedColumns
  rw [sameSymmetricPart] at reversedEquality
  exact originalEquality.symm.trans reversedEquality

namespace Examples

theorem derivative_of_left_multiplication (scale value : Real) :
    deriv (HMul.hMul scale) value = scale := by
  simpa using ((hasDerivAt_id value).const_mul scale).deriv

def temperature (point : Point 3) : Real := 5 + point 0 * point 1

def skew (amplitude : Point 3 -> Real) : Tensor 3 := fun point =>
  !![0, amplitude point, 0; -amplitude point, 0, 0; 0, 0, 0]

def conduction (amplitude : Real) : Tensor 3 := fun _ =>
  !![-1, amplitude, 0; -amplitude, -1, 0; 0, 0, -1]

def heat (amplitude : Real) : Current 3 := current (conduction amplitude) temperature

def cube : Set (Point 3) := {point | ∀ axis, 0 ≤ point axis ∧ point axis ≤ 1}

theorem the_selected_cube_has_positive_nonconstant_temperature :
    (∀ point ∈ cube, 5 ≤ temperature point ∧ temperature point ≤ 6) ∧
      temperature ![0, 0, 0] = 5 ∧ temperature ![1, 1, 0] = 6 := by
  refine ⟨?_, by norm_num [temperature], by norm_num [temperature]⟩
  intro point inside
  have first := inside 0
  have second := inside 1
  have product := mul_le_mul first.2 second.2 second.1 (by norm_num : (0 : Real) ≤ 1)
  dsimp [temperature]
  constructor
  · nlinarith [mul_nonneg first.1 second.1]
  · nlinarith

theorem temperature_has_actual_gradient (point : Point 3) :
    (fun axis => coordinateDerivative temperature point axis) = ![point 1, point 0, 0] := by
  funext axis
  fin_cases axis <;> simp [coordinateDerivative, temperature, Function.update, derivative_of_left_multiplication]

theorem temperature_has_regular_gradient_and_symmetric_hessian (point : Point 3) :
    GradientRegularAt temperature point ∧ MixedPartialsAgreeAt temperature point := by
  constructor
  · constructor
    · intro column
      fin_cases column
      all_goals simp [temperature, Function.update]
      all_goals fun_prop
    · intro row column
      simp_rw [temperature_has_actual_gradient]
      fin_cases row <;> fin_cases column <;> simp [Function.update]
  · intro row column
    simp_rw [temperature_has_actual_gradient]
    fin_cases row <;> fin_cases column <;> simp [coordinateDerivative, Function.update]

theorem skew_is_antisymmetric (amplitude : Point 3 -> Real) (point : Point 3) :
    AntisymmetricAt (skew amplitude) point := by
  intro row column
  fin_cases row <;> fin_cases column <;> simp [skew]

theorem constant_skew_has_regular_coefficients_and_zero_column_divergences
    (amplitude : Real) (point : Point 3) :
    TensorRegularAt (skew (fun _ => amplitude)) point ∧
      ColumnDivergenceZeroAt (skew (fun _ => amplitude)) point := by
  constructor
  · intro row column
    exact differentiableAt_const _
  · intro column
    simp [coordinateDerivative, skew]

theorem skew_current_is_computed_from_the_temperature_gradient
    (amplitude : Point 3 -> Real) (point : Point 3) :
    current (skew amplitude) temperature point =
      ![amplitude point * point 0, -amplitude point * point 1, 0] := by
  funext row
  simp only [current]
  simp_rw [temperature_has_actual_gradient]
  fin_cases row <;> simp [skew, Fin.sum_univ_three]

theorem the_source_conditions_give_nonvacuous_balance_of_the_added_current (amplitude : Real) :
    NonvacuousLocalBalance (current (skew (fun _ => amplitude)) temperature) Set.univ := by
  apply nonvacuous_balance_of_local_balance _ _ (by decide) Set.univ_nonempty
  intro point _
  have regular := constant_skew_has_regular_coefficients_and_zero_column_divergences amplitude point
  have thermal := temperature_has_regular_gradient_and_symmetric_hessian point
  exact ⟨tensor_current_is_regular _ _ _ regular.1 thermal.1,
    equation_eighteen_gives_actual_zero_divergence _ _ _ regular.1 thermal.1 thermal.2
      (skew_is_antisymmetric _ _) regular.2⟩

theorem heat_is_the_actual_nonsymmetric_tensor_current (amplitude : Real) (point : Point 3) :
    heat amplitude point = ![-point 1 + amplitude * point 0, -amplitude * point 1 - point 0, 0] := by
  funext row
  simp only [heat, current]
  simp_rw [temperature_has_actual_gradient]
  fin_cases row
  all_goals simp [conduction, Fin.sum_univ_three]
  all_goals ring

theorem heat_has_actual_zero_divergence (amplitude : Real) :
    NonvacuousLocalBalance (heat amplitude) Set.univ := by
  apply nonvacuous_balance_of_local_balance _ _ (by decide) Set.univ_nonempty
  intro point _
  constructor
  · intro row
    simp_rw [heat_is_the_actual_nonsymmetric_tensor_current]
    fin_cases row <;> simp [Function.update] <;> fun_prop
  · simp only [divergence]
    simp_rw [heat_is_the_actual_nonsymmetric_tensor_current]
    simp [coordinateDerivative, Function.update, Fin.sum_univ_three, derivative_of_left_multiplication]

theorem the_balanced_heat_current_restricts_to_the_physical_cube (amplitude : Real) :
    NonvacuousLocalBalance (heat amplitude) cube :=
  nonvacuous_balance_restricts_to_inhabited_domain (heat amplitude) Set.univ cube
    (heat_has_actual_zero_divergence amplitude) (Set.subset_univ _)
    ⟨![0, 0, 0], by intro axis; fin_cases axis <;> norm_num⟩

def bulkDetermination : DeterminationContext (Current 3) (Point 3 -> Real) Unit where
  reduce := divergence
  admissible flow _ := ∃ amplitude : Real, flow = heat amplitude

theorem the_bulk_admissible_domain_is_inhabited : bulkDetermination.AdmissibleDomainInhabitedAt () :=
  ⟨heat 0, 0, rfl⟩

theorem equal_actual_divergences_do_not_identify_the_heat_current :
    (NonvacuousLocalBalance (heat 0) Set.univ ∧
      NonvacuousLocalBalance (heat 2) Set.univ ∧ divergence (heat 0) = divergence (heat 2)) ∧
      heat 0 ≠ heat 2 := by
  refine ⟨⟨heat_has_actual_zero_divergence 0, heat_has_actual_zero_divergence 2, ?_⟩, ?_⟩
  · funext point
    exact (heat_has_actual_zero_divergence 0).2.2 point (Set.mem_univ _) |>.2.trans
      ((heat_has_actual_zero_divergence 2).2.2 point (Set.mem_univ _)).2.symm
  · intro same
    have value := congrArg (fun flow : Current 3 => flow ![1, 0, 0] 0) same
    norm_num [heat_is_the_actual_nonsymmetric_tensor_current] at value

theorem the_philosophy_api_rejects_exact_reconstruction_from_bulk_divergence :
    ¬bulkDetermination.ReducedDeterminesFullAt () := by
  intro determines
  have injective := reduced_determination_is_injective_on_admissible_domain
    bulkDetermination () determines
  exact equal_actual_divergences_do_not_identify_the_heat_current.2
    (injective (heat 0) (heat 2) ⟨0, rfl⟩ ⟨2, rfl⟩
      equal_actual_divergences_do_not_identify_the_heat_current.1.2.2)

theorem positive_temperature_bulk_balance_does_not_fix_the_current_on_the_same_body :
    (NonvacuousLocalBalance (heat 0) cube ∧ NonvacuousLocalBalance (heat 2) cube ∧
      (∀ point ∈ cube, 0 < temperature point) ∧ divergence (heat 0) = divergence (heat 2)) ∧
      ¬Set.EqOn (heat 0) (heat 2) cube := by
  refine ⟨⟨the_balanced_heat_current_restricts_to_the_physical_cube 0,
    the_balanced_heat_current_restricts_to_the_physical_cube 2, ?_,
    equal_actual_divergences_do_not_identify_the_heat_current.1.2.2⟩, ?_⟩
  · intro point inside
    have lower := (the_selected_cube_has_positive_nonconstant_temperature.1 point inside).1
    linarith
  · intro equal
    have same := congrFun (equal (x := ![1, 0, 0]) (by intro axis; fin_cases axis <;> norm_num)) 0
    norm_num [heat_is_the_actual_nonsymmetric_tensor_current] at same

/-- The x-normal local component is extra information, not the bulk divergence. -/
theorem equal_bulk_balance_does_not_preserve_a_fixed_normal_current_readout :
    divergence (heat 0) = divergence (heat 2) ∧
      heat 0 ![1, 0, 0] 0 = 0 ∧ heat 2 ![1, 0, 0] 0 = 2 := by
  exact ⟨equal_actual_divergences_do_not_identify_the_heat_current.1.2.2,
    by norm_num [heat_is_the_actual_nonsymmetric_tensor_current],
    by norm_num [heat_is_the_actual_nonsymmetric_tensor_current]⟩

theorem a_spatially_varying_skew_tensor_has_nonzero_current_divergence (point : Point 3) :
    divergence (current (skew (fun location => location 0)) temperature) point = point 0 := by
  simp only [divergence]
  simp_rw [skew_current_is_computed_from_the_temperature_gradient]
  simp [coordinateDerivative, Function.update, Fin.sum_univ_three, derivative_of_left_multiplication]

theorem varying_skew_is_regular_but_violates_the_column_condition (point : Point 3) :
    TensorRegularAt (skew (fun location => location 0)) point ∧
      ¬ColumnDivergenceZeroAt (skew (fun location => location 0)) point := by
  constructor
  · intro row column
    fin_cases row <;> fin_cases column <;> simp [skew, Function.update]
  · intro columns
    have forbidden := columns 1
    norm_num [coordinateDerivative, skew, Function.update, Fin.sum_univ_three, Matrix.cons_val_two] at forbidden

theorem antisymmetry_alone_does_not_preserve_bulk_balance :
    (∀ point, TensorRegularAt (skew (fun location => location 0)) point ∧
      GradientRegularAt temperature point ∧ MixedPartialsAgreeAt temperature point ∧
      AntisymmetricAt (skew (fun location => location 0)) point) ∧
      ¬LocalBalanceOn (current (skew (fun location => location 0)) temperature) cube := by
  refine ⟨fun point => ⟨(varying_skew_is_regular_but_violates_the_column_condition point).1,
    (temperature_has_regular_gradient_and_symmetric_hessian point).1,
    (temperature_has_regular_gradient_and_symmetric_hessian point).2,
    skew_is_antisymmetric _ point⟩, ?_⟩
  intro balance
  have zero := (balance ![1, 0, 0] (by intro axis; fin_cases axis <;> norm_num)).2
  rw [a_spatially_varying_skew_tensor_has_nonzero_current_divergence] at zero
  norm_num at zero

theorem constant_nonsymmetric_conduction_has_reciprocal_bulk_operator
    (amplitude : Real) (point : Point 3) :
    ReciprocalOperatorAt (conduction amplitude) point := by
  apply zero_antisymmetric_columns_give_reciprocal_operator _ _
    (fun _ _ => differentiableAt_const _) (fun _ _ => differentiableAt_const _)
  intro column
  simp [antisymmetricPart, coordinateDerivative, conduction]

theorem reciprocal_bulk_operator_does_not_force_the_original_tensor_to_be_symmetric :
    (∀ point, ReciprocalOperatorAt (conduction 2) point) ∧
      ¬SymmetricAt (conduction 2) ![1, 0, 0] ∧
      (∀ point, SymmetricAt (symmetricPart (conduction 2)) point) ∧
      symmetricPart (conduction 2) = conduction 0 := by
  refine ⟨constant_nonsymmetric_conduction_has_reciprocal_bulk_operator 2, ?_,
    symmetric_part_is_symmetric _, ?_⟩
  · intro symmetric
    have cross := symmetric 0 1
    norm_num [conduction] at cross
  · funext point row column
    fin_cases row <;> fin_cases column <;> norm_num [symmetricPart, conduction]
    all_goals rfl

def linearTemperature (point : Point 3) : Real := 5 + point 0

theorem a_symmetric_original_still_admits_distinct_balanced_current_representatives :
    (∀ point, SymmetricAt (conduction 0) point ∧ ReciprocalOperatorAt (conduction 0) point) ∧
    (∀ point, TensorRegularAt (skew (fun _ => 2)) point ∧ AntisymmetricAt (skew (fun _ => 2)) point ∧
      ColumnDivergenceZeroAt (skew (fun _ => 2)) point) ∧
    (fun point row column => conduction 0 point row column + skew (fun _ => 2) point row column) = conduction 2 ∧
    ((NonvacuousLocalBalance (heat 0) cube ∧ NonvacuousLocalBalance (heat 2) cube ∧
      (∀ point ∈ cube, 0 < temperature point) ∧ divergence (heat 0) = divergence (heat 2)) ∧
      ¬Set.EqOn (heat 0) (heat 2) cube) := by
  refine ⟨?_, ?_, ?_, positive_temperature_bulk_balance_does_not_fix_the_current_on_the_same_body⟩
  · intro point
    refine ⟨?_, constant_nonsymmetric_conduction_has_reciprocal_bulk_operator 0 point⟩
    intro row column
    fin_cases row <;> fin_cases column <;> norm_num [conduction]
    all_goals rfl
  · intro point
    have coefficients := constant_skew_has_regular_coefficients_and_zero_column_divergences 2 point
    exact ⟨coefficients.1, skew_is_antisymmetric _ _, coefficients.2⟩
  · funext point row column
    fin_cases row <;> fin_cases column <;> norm_num [conduction, skew]
    all_goals rfl

theorem one_temperature_profile_does_not_supply_operator_reciprocity :
    (∀ point ∈ cube, 0 < linearTemperature point) ∧
    (∀ point, GradientRegularAt linearTemperature point ∧ MixedPartialsAgreeAt linearTemperature point ∧
      divergence (current (skew (fun location => location 0)) linearTemperature) point =
        divergence (current (transpose (skew (fun location => location 0))) linearTemperature) point) ∧
    ¬ReciprocalOperatorAt (skew (fun location => location 0)) ![1, 0, 0] := by
  have gradient (point : Point 3) :
      (fun axis => coordinateDerivative linearTemperature point axis) = ![1, 0, 0] := by
    funext axis
    fin_cases axis <;> simp [linearTemperature, coordinateDerivative, Function.update]
    simpa using ((hasDerivAt_id (point 0)).const_add 5).deriv
  have components (point : Point 3) :
      current (skew (fun location => location 0)) linearTemperature point = ![0, -point 0, 0] ∧
      current (transpose (skew (fun location => location 0))) linearTemperature point = ![0, point 0, 0] := by
    constructor
    all_goals funext row
    all_goals simp only [current]
    all_goals simp_rw [gradient]
    all_goals fin_cases row <;> simp [skew, transpose, Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_⟩
  · intro point inside
    have nonnegative := (inside 0).1
    dsimp [linearTemperature]
    linarith
  · intro point
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro axis
      fin_cases axis
      all_goals simp [linearTemperature, Function.update]
      all_goals fun_prop
    · intro row column
      simp_rw [gradient]
      exact differentiableAt_const _
    · intro row column
      simp_rw [gradient]
      simp [coordinateDerivative]
    · simp only [divergence]
      simp_rw [(components _).1, (components _).2]
      simp [coordinateDerivative, Function.update, Fin.sum_univ_three]
  · intro reciprocal
    have regular := (varying_skew_is_regular_but_violates_the_column_condition ![1, 0, 0]).1
    have transposed : TensorRegularAt (transpose (skew (fun location => location 0))) ![1, 0, 0] := by
      intro row column
      fin_cases row <;> fin_cases column <;> simp [transpose, skew, Function.update]
      all_goals fun_prop
    have columns := reciprocal_operator_forces_zero_antisymmetric_column_divergences
      _ _ regular transposed reciprocal
    have selfPart : antisymmetricPart (skew (fun location => location 0)) = skew (fun location => location 0) := by
      funext point row column
      fin_cases row <;> fin_cases column <;> simp [antisymmetricPart, skew]
      all_goals ring
    rw [selfPart] at columns
    exact (varying_skew_is_regular_but_violates_the_column_condition ![1, 0, 0]).2 columns

end Examples
end
end PhysicsLogic.Papers.Casimir1945.HeatCurrent
