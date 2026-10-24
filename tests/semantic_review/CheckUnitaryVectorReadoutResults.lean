import PhysicsLogic.Framework.SpectralGapClustering

open PhysicsLogic.Framework.QuantumCommutator PhysicsLogic.Framework.QuantumGroundSector
open scoped ComplexOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace Complex H] [CompleteSpace H]

example : ∀ (v : H) (u : unitary (Operator H)) (a : Operator H),
    vectorState ((u : Operator H) v) a = vectorState v (star (u : Operator H) * a * u) :=
  vector_state_after_unitary

example : ∀ v : H, ‖v‖ = 1 →
    ∀ (d : TimeEvolution (Operator := Operator H)) (a : Operator H)
      (u : unitary (Operator H)) (t b : Real), commutatorNorm d a u t ≤ b →
      ‖vectorState ((u : Operator H) v) (evolve d t a) - vectorState v (evolve d t a)‖ ≤ b :=
  normalized_vector_intervention_bound

example : ∀ v : H, ‖v‖ = 1 → ∀ u : unitary (Operator H),
    ‖(u : Operator H) v‖ = 1 ∧ vectorState ((u : Operator H) v) 1 = 1 ∧
      ∀ a : Operator H, 0 ≤ vectorState ((u : Operator H) v) (star a * a) :=
  a_unitary_preserves_vector_state_normalization

#print axioms normalized_vector_intervention_bound
