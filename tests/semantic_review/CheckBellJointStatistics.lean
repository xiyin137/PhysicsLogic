import PhysicsLogic.Papers.Bell1964.CommonProbabilityLaw

set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix PhysicsLogic.Papers.Bell1964
open PhysicsLogic.Papers.Bell1964.BellFramework
open PhysicsLogic.Framework.FiniteQuantumState
open scoped Kronecker

universe u
variable {H : Type u} [MeasurableSpace H]

example (μ : Measure H)
    (left right : {direction : Fin 3 → Real // ∑ i, direction i * direction i = 1} → H → Real)
    (normalized : μ Set.univ = 1)
    (measurable : ∀ setting, AEStronglyMeasurable (left setting) μ ∧
      AEStronglyMeasurable (right setting) μ)
    (binary : ∀ setting state, (left setting state = 1 ∨ left setting state = -1) ∧
      (right setting state = 1 ∨ right setting state = -1)) :
    ¬∀ a b, ∀ r s : Real, (r = 1 ∨ r = -1) → (s = 1 ∨ s = -1) →
      μ.real {state | left a state = r ∧ right b state = s} =
        (1 - r * s * (∑ i, a.val i * b.val i)) / 4 :=
  CommonProbabilityLaw.no_normalized_local_binary_spin_joint_model
    μ left right normalized measurable binary

example (direction : SpinDirection) :
    expectation singlet (FiniteSpinPair.observable direction ⊗ₖ (1 : Operator QubitBasis)) = 0 ∧
    expectation singlet ((1 : Operator QubitBasis) ⊗ₖ FiniteSpinPair.observable direction) = 0 :=
  FiniteSpinPair.actual_singlet_single_spin_means_are_zero direction

example (left right : CommonProbabilityLaw.UnitSetting) (r s : Outcome) :
    expectation singlet
      (((1 / 2 : Real) • ((1 : Operator QubitBasis) +
        singleSpinOutcomeValue r • FiniteSpinPair.observable left.val)) ⊗ₖ
       ((1 / 2 : Real) • ((1 : Operator QubitBasis) +
        singleSpinOutcomeValue s • FiniteSpinPair.observable right.val))) =
      (1 - singleSpinOutcomeValue r * singleSpinOutcomeValue s * left.val.dot right.val) / 4 :=
  FiniteSpinPair.actual_singlet_binary_spin_probabilities left right r s

#print axioms CommonProbabilityLaw.no_normalized_local_binary_spin_joint_model
#print axioms FiniteSpinPair.actual_singlet_single_spin_means_are_zero
#print axioms FiniteSpinPair.actual_singlet_binary_spin_probabilities
