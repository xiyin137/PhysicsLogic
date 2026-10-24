import PhysicsLogic.Framework.FiniteVelocityCommutatorCone

open PhysicsLogic.Framework.QuantumCommutator

variable {A : Type*} [CStarAlgebra A]

example : ∀ (u : unitary A) (a : A),
    star (u : A) * a * u - a = star (u : A) * (a * u - u * a) := unitary_readout_difference_eq

example : ∀ (d : TimeEvolution (Operator := A)) (a : A) (u : unitary A) (t : Real),
    ‖star (u : A) * evolve d t a * u - evolve d t a‖ = commutatorNorm d a u t :=
  unitary_readout_difference_norm

example : ∀ (d : TimeEvolution (Operator := A)) (a : A) (u : unitary A) (t b : Real),
    commutatorNorm d a u t ≤ b → ∀ f : A →L[Complex] Complex, ‖f‖ ≤ 1 →
      ‖f (star (u : A) * evolve d t a * u) - f (evolve d t a)‖ ≤ b :=
  commutator_bound_controls_unitary_readout

example : ∀ (u : unitary A) (a : A), Commute a (u : A) → star (u : A) * a * u = a :=
  a_commuting_unitary_preserves_the_observable

#print axioms commutator_bound_controls_unitary_readout
