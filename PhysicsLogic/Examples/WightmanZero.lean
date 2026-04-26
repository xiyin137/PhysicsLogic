import PhysicsLogic.QFT.Wightman.WightmanFunctions

/-!
# Zero Wightman-Theory Validation Example

This file gives a small concrete model for the Wightman-function interface.  It
is intentionally simple, but it is not paper-organized: the purpose is to verify
that the core physics logic can instantiate a distributional theory together
with a boundary-value representative tied to the same distribution.
-/

set_option autoImplicit false

namespace PhysicsLogic.Examples.WightmanZero

open PhysicsLogic.Quantum
open PhysicsLogic.QFT.Wightman
open scoped SchwartzMap

universe u

/-- The zero Schwartz test function, with an empty support proxy. -/
noncomputable def zeroSchwartzFunction (d : ℕ) : SchwartzFunction d where
  profile := 0
  support := ∅
  support_contains_nonzero := by
    intro x hx
    simp at hx

/-- The zero smeared field operator on the full Hilbert/state space. -/
noncomputable def zeroSmearedFieldOperator
    (H : Type u) [QuantumStateSpace H] (d : ℕ) :
    SmearedFieldOperator H d where
  domain := Set.univ
  domain_nonempty := ⟨0, by simp⟩
  domain_dense := by simp
  domain_smul_add := by simp
  apply := fun _ => 0
  preserves_domain := by simp
  linear_on_domain := by simp
  linear := by simp

/-- The zero operator-valued distribution. -/
noncomputable def zeroFieldDistribution
    (H : Type u) [QuantumStateSpace H] (d : ℕ) :
    FieldDistribution H d where
  toSmeared := fun _ => zeroSmearedFieldOperator H d

/-- All Wightman distributions vanish in the zero model. -/
noncomputable def zeroWightmanDistribution
    (H : Type u) [QuantumStateSpace H] (d : ℕ) :
    FieldDistribution H d → (n : ℕ) →
      ContinuousMultilinearMap ℝ
        (fun _ : Fin n => SchwartzMap (Fin d → ℝ) ℂ) ℂ :=
  fun _ _ => 0

/-- Pointwise boundary-value notation for the zero model.  Every configuration
is regular, and the boundary value is the limit of the same zero distribution. -/
noncomputable def zeroPointwiseBoundaryValueRepresentative
    (H : Type u) [QuantumStateSpace H] (d : ℕ) :
    PointwiseBoundaryValueRepresentative H d (zeroWightmanDistribution H d) where
  value := fun _ _ _ => 0
  regularityDomain := fun _ => Set.univ
  approximationTests := fun _ _ _ _ _ => zeroSchwartzFunction d
  distributional_boundary_limit := by
    intro phi n points hregular
    simp [zeroWightmanDistribution]

/-- A concrete Wightman-function theory whose primary distribution vanishes. -/
noncomputable def zeroWightmanFunctionTheory
    (H : Type u) [QuantumStateSpace H] (d : ℕ) :
    WightmanFunctionTheory H d where
  wightmanDistribution := zeroWightmanDistribution H d
  feynmanTwoPointFunctional := fun _ _ _ => 0
  pointwiseBoundaryValueRep := zeroPointwiseBoundaryValueRepresentative H d

theorem zero_pointwiseBoundaryValue_eq
    (H : Type u) [QuantumStateSpace H] (d : ℕ)
    (phi : FieldDistribution H d) (n : ℕ)
    (points : Fin n → (Fin d → ℝ)) :
    (zeroWightmanFunctionTheory H d).pointwiseBoundaryValue phi n points = 0 :=
  rfl

theorem zero_wightmanFunctional_eq
    (H : Type u) [QuantumStateSpace H] (d : ℕ)
    (phi : FieldDistribution H d) (n : ℕ)
    (tests : Fin n → SchwartzFunction d) :
    (zeroWightmanFunctionTheory H d).wightmanFunctional phi n tests = 0 := by
  rfl

end PhysicsLogic.Examples.WightmanZero
