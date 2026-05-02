import PhysicsLogic.FluidMechanics.Basic
import PhysicsLogic.FluidMechanics.Conservation

namespace PhysicsLogic.FluidMechanics

set_option autoImplicit false

/- ============= COMPRESSIBLE FLOW ============= -/

variable {ops : DifferentialOperators}
variable (md : MaterialDerivative ops)

/-- Subsonic: V < c -/
structure isSubsonic (v : VelocityField) (c : ScalarField) : Prop where
  speed_lt_sound : ∀ x t, Real.sqrt (∑ i : Fin 3, (v x t i)^2) < c x t

/-- Supersonic: V > c -/
structure isSupersonic (v : VelocityField) (c : ScalarField) : Prop where
  speed_gt_sound : ∀ x t, Real.sqrt (∑ i : Fin 3, (v x t i)^2) > c x t

/-- Witness data for transonic flow: displayed subsonic and supersonic
spacetime points for the same velocity and sound-speed fields. -/
structure TransonicFlowWitness (v : VelocityField) (c : ScalarField) where
  subsonicPoint : SpatialPoint
  subsonicTime : ℝ
  subsonic_speed_lt_sound :
    Real.sqrt (∑ i : Fin 3, (v subsonicPoint subsonicTime i)^2) <
      c subsonicPoint subsonicTime
  supersonicPoint : SpatialPoint
  supersonicTime : ℝ
  supersonic_speed_gt_sound :
    Real.sqrt (∑ i : Fin 3, (v supersonicPoint supersonicTime i)^2) >
      c supersonicPoint supersonicTime

/-- Transonic flow: a typed witness exhibits both subsonic and supersonic
spacetime points. -/
abbrev isTransonic (v : VelocityField) (c : ScalarField) : Prop :=
  Nonempty (TransonicFlowWitness v c)

/-- Rankine-Hugoniot jump conditions across a shock, expressed as named
normal mass-flux and normal-momentum continuity laws. -/
structure rankineHugoniotConditions
  (v_up v_down : Fin 3 → ℝ)
  (ρ_up ρ_down : ℝ)
  (p_up p_down : ℝ)
  (normal : Fin 3 → ℝ) : Prop where
  massFlux_continuity :
    let v_n_up := ∑ i, v_up i * normal i
    let v_n_down := ∑ i, v_down i * normal i
    ρ_up * v_n_up = ρ_down * v_n_down
  normalMomentum_continuity :
    let v_n_up := ∑ i, v_up i * normal i
    let v_n_down := ∑ i, v_down i * normal i
    p_up + ρ_up * v_n_up^2 = p_down + ρ_down * v_n_down^2

/-- Isentropic: Ds/Dt = 0 -/
structure isIsentropic (v : VelocityField) (s : ScalarField) : Prop where
  entropy_material_derivative_zero : ∀ x t, md.materialDerivativeScalar v s x t = 0

end PhysicsLogic.FluidMechanics
