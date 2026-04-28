import PhysicsLogic.FluidMechanics.Basic
import PhysicsLogic.FluidMechanics.Conservation

namespace PhysicsLogic.FluidMechanics

set_option autoImplicit false

/- ============= COMPRESSIBLE FLOW ============= -/

variable {ops : DifferentialOperators}
variable (md : MaterialDerivative ops)

/-- Subsonic: V < c -/
def isSubsonic (v : VelocityField) (c : ScalarField) : Prop :=
  ∀ x t, Real.sqrt (∑ i : Fin 3, (v x t i)^2) < c x t

/-- Supersonic: V > c -/
def isSupersonic (v : VelocityField) (c : ScalarField) : Prop :=
  ∀ x t, Real.sqrt (∑ i : Fin 3, (v x t i)^2) > c x t

/-- Transonic flow: some regions subsonic, some supersonic -/
def isTransonic (v : VelocityField) (c : ScalarField) : Prop :=
  (∃ x t, Real.sqrt (∑ i : Fin 3, (v x t i)^2) < c x t) ∧
  (∃ x t, Real.sqrt (∑ i : Fin 3, (v x t i)^2) > c x t)

/-- Rankine-Hugoniot jump conditions across shock -/
def rankineHugoniotConditions
  (v_up v_down : Fin 3 → ℝ)
  (ρ_up ρ_down : ℝ)
  (p_up p_down : ℝ)
  (normal : Fin 3 → ℝ) : Prop :=
  let v_n_up := ∑ i, v_up i * normal i
  let v_n_down := ∑ i, v_down i * normal i
  (ρ_up * v_n_up = ρ_down * v_n_down) ∧
  (p_up + ρ_up * v_n_up^2 = p_down + ρ_down * v_n_down^2)

/-- Isentropic: Ds/Dt = 0 -/
def isIsentropic (v : VelocityField) (s : ScalarField) : Prop :=
  ∀ x t, md.materialDerivativeScalar v s x t = 0

end PhysicsLogic.FluidMechanics
