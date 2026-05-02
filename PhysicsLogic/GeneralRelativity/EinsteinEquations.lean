import PhysicsLogic.SpaceTime.Curvature
import PhysicsLogic.ClassicalFieldTheory.EnergyMomentum
import PhysicsLogic.Units
import Mathlib.Tactic

namespace PhysicsLogic.GeneralRelativity

open SpaceTime ClassicalFieldTheory

/-- Structure for fundamental constants of general relativity -/
structure GRConstants where
  /-- Newton's gravitational constant G -/
  G : GravitationalCouplingScale
  /-- G is positive -/
  G_pos : G > 0
  /-- Speed of light c -/
  c : SpeedScale
  /-- c is positive -/
  c_pos : c > 0
  /-- Cosmological constant Λ -/
  Λ : CosmologicalConstantScale

variable {metric : SpacetimeMetric}

/-- Coupling multiplying the stress-energy tensor in the Einstein field
equations, `(8πG/c⁴)`. -/
noncomputable def einsteinStressCoupling (consts : GRConstants) : ℝ :=
  8 * Real.pi * consts.G / consts.c^4

/-- The Einstein stress coupling is nonzero for positive `G` and positive `c`. -/
theorem einsteinStressCoupling_ne_zero (consts : GRConstants) :
    einsteinStressCoupling consts ≠ 0 := by
  dsimp [einsteinStressCoupling]
  have hG : consts.G.value ≠ 0 := by
    have h : (0 : Units.Dimful).value < consts.G.value := consts.G_pos
    simpa [Units.Dimful.value_zero] using ne_of_gt h
  have hc : consts.c.value ≠ 0 := by
    have h : (0 : Units.Dimful).value < consts.c.value := consts.c_pos
    simpa [Units.Dimful.value_zero] using ne_of_gt h
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hG)
    (pow_ne_zero 4 hc)

/-- Einstein field equations: G_μν + Λg_μν = (8πG/c⁴) T_μν

    This is the DYNAMICS of General Relativity.
    Given matter distribution T_μν, determines spacetime geometry g_μν.
-/
structure satisfiesEFE (consts : GRConstants) (curv : CurvatureTheory metric)
    (T : TensorField 4 4) : Prop where
  einstein_equation :
    ∀ (x : SpaceTimePoint) (μ ν : Fin 4),
      einsteinTensor curv x μ ν + consts.Λ * metric.g x μ ν =
      einsteinStressCoupling consts * T x μ ν

/-- Vacuum Einstein equations: G_μν + Λg_μν = 0 -/
structure VacuumEFE (consts : GRConstants) (curv : CurvatureTheory metric) : Prop where
  vacuum_equation :
    ∀ (x : SpaceTimePoint) (μ ν : Fin 4),
      einsteinTensor curv x μ ν + consts.Λ * metric.g x μ ν = 0

/-- The zero stress-energy tensor used in vacuum Einstein equations. -/
def zeroStressEnergyTensor : TensorField 4 4 :=
  fun _ _ _ => 0

/-- A vacuum solution is an Einstein-equation solution with zero stress-energy
tensor. -/
theorem vacuumEFE_satisfiesEFE_zeroStress
    (consts : GRConstants) (curv : CurvatureTheory metric)
    (hVac : VacuumEFE consts curv) :
    satisfiesEFE consts curv zeroStressEnergyTensor := by
  constructor
  intro x μ ν
  rw [hVac.vacuum_equation x μ ν]
  simp [zeroStressEnergyTensor]

/-- Coordinate expression for the covariant divergence of a stress-energy
tensor with respect to the supplied connection. -/
noncomputable def stressEnergyDivergence
    (conn : ConnectionTheory metric) (T : TensorField 4 4)
    (x : SpaceTimePoint) (nu : Fin 4) : ℝ :=
  ∑ mu, conn.covariantDerivativeScalar (fun y => T y mu nu) mu x

/-- Stress-energy conservation in divergence form, `∇_μ T^μν = 0`. -/
structure StressEnergyConserved
    (conn : ConnectionTheory metric) (T : TensorField 4 4) : Prop where
  divergence_zero : ∀ x nu, stressEnergyDivergence conn T x nu = 0

/-- Contracted Bianchi identity plus the differentiated Einstein equation imply
stress-energy conservation:
    `∇_μ G^μν = 0` and `∇_μ G^μν = (8πG/c⁴)∇_μT^μν`
    imply `∇_μT^μν = 0`, because `8πG/c⁴` is nonzero.

The differentiated relation is still an explicit hypothesis because the current
tensor-calculus layer does not yet derive it from differentiating `satisfiesEFE`.
-/
theorem stress_energy_conservation_from_efe (consts : GRConstants)
    (conn : ConnectionTheory metric)
    (curv : CurvatureTheory metric)
    (T : TensorField 4 4)
    (hdiv : ∀ x nu,
      curv.covariantDivergenceEinstein x nu =
        einsteinStressCoupling consts * stressEnergyDivergence conn T x nu) :
    StressEnergyConserved conn T := by
  constructor
  intro x nu
  have hBianchi := curv.contracted_bianchi x nu
  have hRelation := hdiv x nu
  rw [hBianchi] at hRelation
  exact (mul_eq_zero.mp hRelation.symm).resolve_left
    (einsteinStressCoupling_ne_zero consts)

end PhysicsLogic.GeneralRelativity
