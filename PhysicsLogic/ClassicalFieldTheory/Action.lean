import PhysicsLogic.ClassicalFieldTheory.Fields
import PhysicsLogic.Units
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace PhysicsLogic.ClassicalFieldTheory

open MeasureTheory
open SpaceTime

/-- Typed data needed to state the Legendre-transform relation in a general
field-theory presentation.

For arbitrary field value type `F`, the library cannot assume a built-in
multiplication between canonical momentum and field velocity.  This record
therefore exposes both the selected time derivative and the density pairing
used in the Legendre term `π φdot`.  `ActionTheory` below then requires that
this data reproduce the Hamiltonian density. -/
structure LegendreTransformPresentation (F : Type*) where
  /-- Time derivative of the field configuration in the chosen presentation. -/
  fieldVelocity : ClassicalField F → ClassicalField F
  /-- Density pairing for canonical momentum and field velocity. -/
  momentumVelocityDensity :
    ClassicalField F → ClassicalField F → SpaceTimePoint → DensityScale

/-- Structure for action principle and Hamiltonian formulation -/
structure ActionTheory (F : Type*) where
  /-- Measure on spacetime used to integrate the Lagrangian density. -/
  spacetimeMeasure : Measure SpaceTimePoint
  /-- Action functional S[φ] = ∫ L d⁴x -/
  Action : ClassicalField F → ActionScale
  /-- Lagrangian density L(φ, ∂φ) -/
  lagrangianDensity : ClassicalField F → SpaceTimePoint → DensityScale
  /-- The action is the spacetime integral of the Lagrangian density in the
      chosen measure/coordinate presentation. -/
  action_eq_lagrangian_integral : ∀ phi : ClassicalField F,
    (Action phi).value = ∫ x, (lagrangianDensity phi x).value ∂spacetimeMeasure
  /-- Hamiltonian density H(φ, π) -/
  hamiltonianDensity : ClassicalField F → SpaceTimePoint → DensityScale
  /-- Canonical momentum π = ∂L/∂(∂_t φ) -/
  canonicalMomentum : ClassicalField F → ClassicalField F
  /-- Typed Legendre-transform presentation for the selected field variables. -/
  legendreTransform : LegendreTransformPresentation F
  /-- Legendre-transform law: `H = π φdot - L` density by density. -/
  legendre_transform_density : ∀ (phi : ClassicalField F) (x : SpaceTimePoint),
    hamiltonianDensity phi x =
      legendreTransform.momentumVelocityDensity
        (canonicalMomentum phi) (legendreTransform.fieldVelocity phi) x -
      lagrangianDensity phi x

/-- Poisson bracket structure on a space of observables over field configurations. -/
structure PoissonStructure (F : Type*) where
  /-- Type of classical observables on the field-configuration space. -/
  Observable : Type*
  /-- Evaluation of an observable on a field configuration. -/
  eval : Observable → ClassicalField F → ScalingDimension
  /-- Zero observable. -/
  zero : Observable
  /-- Addition of observables. -/
  add : Observable → Observable → Observable
  /-- Additive inverse of an observable. -/
  neg : Observable → Observable
  /-- Scalar multiplication of observables. -/
  smul : ℝ → Observable → Observable
  /-- Product of observables. -/
  mul : Observable → Observable → Observable
  /-- Poisson bracket maps two observables to an observable. -/
  poissonBracket : Observable → Observable → Observable
  /-- Evaluation of zero observable. -/
  eval_zero : ∀ phi, eval zero phi = 0
  /-- Evaluation of addition. -/
  eval_add : ∀ A B phi, eval (add A B) phi = eval A phi + eval B phi
  /-- Evaluation of negation. -/
  eval_neg : ∀ A phi, eval (neg A) phi = -eval A phi
  /-- Evaluation of scalar multiplication. -/
  eval_smul : ∀ c A phi, eval (smul c A) phi = c * eval A phi
  /-- Evaluation of products. -/
  eval_mul : ∀ A B phi, eval (mul A B) phi = eval A phi * eval B phi
  /-- Addition is associative. -/
  add_assoc : ∀ A B C, add (add A B) C = add A (add B C)
  /-- Addition is commutative. -/
  add_comm : ∀ A B, add A B = add B A
  /-- Zero is a left additive unit. -/
  zero_add : ∀ A, add zero A = A
  /-- Zero is a right additive unit. -/
  add_zero : ∀ A, add A zero = A
  /-- Additive inverse. -/
  add_left_neg : ∀ A, add (neg A) A = zero
  /-- Scalar multiplication distributes over observable addition. -/
  smul_add : ∀ c A B, smul c (add A B) = add (smul c A) (smul c B)
  /-- Scalar addition distributes over observable scalar multiplication. -/
  add_smul : ∀ c d A, smul (c + d) A = add (smul c A) (smul d A)
  /-- Scalar multiplication is associative. -/
  smul_assoc : ∀ c d A, smul c (smul d A) = smul (c * d) A
  /-- Unit scalar acts trivially. -/
  one_smul : ∀ A, smul 1 A = A
  /-- Product is associative. -/
  mul_assoc : ∀ A B C, mul (mul A B) C = mul A (mul B C)
  /-- Classical observables multiply commutatively. -/
  mul_comm : ∀ A B, mul A B = mul B A
  /-- Product distributes over addition on the left. -/
  mul_add : ∀ A B C, mul A (add B C) = add (mul A B) (mul A C)
  /-- Product distributes over addition on the right. -/
  add_mul : ∀ A B C, mul (add A B) C = add (mul A C) (mul B C)
  /-- Scalars factor through multiplication on the left. -/
  smul_mul_left : ∀ c A B, mul (smul c A) B = smul c (mul A B)
  /-- Scalars factor through multiplication on the right. -/
  smul_mul_right : ∀ c A B, mul A (smul c B) = smul c (mul A B)
  /-- Poisson bracket is antisymmetric. -/
  bracket_antisym : ∀ A B, poissonBracket A B = neg (poissonBracket B A)
  /-- Jacobi identity for the Poisson bracket. -/
  bracket_jacobi : ∀ A B C,
    add (poissonBracket A (poissonBracket B C))
      (add (poissonBracket B (poissonBracket C A))
        (poissonBracket C (poissonBracket A B))) = zero
  /-- Leibniz rule: `{A, BC} = {A, B}C + B{A, C}`. -/
  bracket_leibniz : ∀ A B C,
    poissonBracket A (mul B C) =
      add (mul (poissonBracket A B) C) (mul B (poissonBracket A C))
  /-- Left-linearity of the bracket. -/
  bracket_add_left : ∀ A B C,
    poissonBracket (add A B) C =
      add (poissonBracket A C) (poissonBracket B C)
  /-- Left homogeneity of the bracket. -/
  bracket_smul_left : ∀ c A B,
    poissonBracket (smul c A) B = smul c (poissonBracket A B)
  /-- Right-linearity of the bracket. -/
  bracket_add_right : ∀ A B C,
    poissonBracket A (add B C) =
      add (poissonBracket A B) (poissonBracket A C)
  /-- Right homogeneity of the bracket. -/
  bracket_smul_right : ∀ c A B,
    poissonBracket A (smul c B) = smul c (poissonBracket A B)

end PhysicsLogic.ClassicalFieldTheory
