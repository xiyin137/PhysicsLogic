import PhysicsLogic.GeneralRelativity.EinsteinEquations
import PhysicsLogic.ClassicalFieldTheory.EnergyMomentum
import Mathlib.Tactic

namespace PhysicsLogic.GeneralRelativity

open SpaceTime ClassicalFieldTheory
open scoped BigOperators

/-- Metric quadratic form `g(v,v)` at a spacetime point. -/
noncomputable def metricQuadratic
    (metric : SpacetimeMetric) (x : SpaceTimePoint) (v : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, metric.g x μ ν * v μ * v ν

/-- Coordinate contraction used by the current covariant perfect-fluid
interface.  This is the displayed `u_μ v^μ` pairing for the stored covariant
velocity components. -/
noncomputable def coordinateContraction (a b : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, a μ * b μ

/-- Quadratic contraction `T(v,v)` of a covariant stress tensor. -/
noncomputable def stressQuadratic
    (T : TensorField 4 4) (x : SpaceTimePoint) (v : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, T x μ ν * v μ * v ν

/-- Weak energy condition: T_μν t^μ t^ν ≥ 0 for all timelike t^μ

    Physical meaning: energy density non-negative in any frame
-/
def WeakEnergyCondition (metric : SpacetimeMetric) (T : TensorField 4 4) : Prop :=
  ∀ (x : SpaceTimePoint) (t : Fin 4 → ℝ),
    metricQuadratic metric x t < 0 →
    stressQuadratic T x t ≥ 0

/-- Null energy condition: T_μν k^μ k^ν ≥ 0 for all null k^μ

    Weaker than WEC, needed for singularity theorems
-/
def NullEnergyCondition (metric : SpacetimeMetric) (T : TensorField 4 4) : Prop :=
  ∀ (x : SpaceTimePoint) (k : Fin 4 → ℝ),
    metricQuadratic metric x k = 0 →
    stressQuadratic T x k ≥ 0

/-- Strong energy condition: (T_μν - ½T g_μν) t^μ t^ν ≥ 0 for all timelike t^μ

    Implies gravity is always attractive (violated by dark energy)
-/
def StrongEnergyCondition (metric : SpacetimeMetric) (T : TensorField 4 4) : Prop :=
  ∀ (x : SpaceTimePoint) (t : Fin 4 → ℝ),
    metricQuadratic metric x t < 0 →
    let traceT := ∑ μ : Fin 4, ∑ ν : Fin 4, metric.inverseMetric x μ ν * T x μ ν
    (∑ μ : Fin 4, ∑ ν : Fin 4, (T x μ ν - (1/2) * traceT * metric.g x μ ν) * t μ * t ν) ≥ 0

/-- Dominant energy condition: energy doesn't flow faster than light

    WEC + for any future-directed timelike t^μ, the energy-momentum flux
    j^μ = g^{μρ} T_{ρν} t^ν is causal (timelike or null): g_μν j^μ j^ν ≤ 0
-/
def DominantEnergyCondition (metric : SpacetimeMetric) (T : TensorField 4 4) : Prop :=
  WeakEnergyCondition metric T ∧
  ∀ (x : SpaceTimePoint) (t : Fin 4 → ℝ),
    metricQuadratic metric x t < 0 →
    let j : Fin 4 → ℝ := fun μ => ∑ ρ : Fin 4, ∑ ν : Fin 4,
      metric.inverseMetric x μ ρ * T x ρ ν * t ν
    metricQuadratic metric x j ≤ 0

/-- Algebraic contraction formula for a perfect-fluid stress tensor. -/
theorem perfectFluidStressEnergy_quadratic
    (metric : SpacetimeMetric)
    (ρ p : SpaceTimePoint → ℝ)
    (u : SpaceTimePoint → Fin 4 → ℝ)
    (x : SpaceTimePoint) (v : Fin 4 → ℝ) :
    stressQuadratic (perfectFluidStressEnergy metric ρ p u) x v =
      (ρ x + p x) * (coordinateContraction (u x) v)^2 +
        p x * metricQuadratic metric x v := by
  simp [stressQuadratic, perfectFluidStressEnergy, coordinateContraction,
    metricQuadratic, Fin.sum_univ_four]
  ring

/-- The remaining Lorentz-frame input needed for WEC in this coordinate
interface.  In a future orthonormal-frame development this should be derived
from `g(u,u) = -1`, future-directedness, and the reverse Cauchy-Schwarz
inequality rather than supplied as data. -/
def PerfectFluidWeakEnergyFrameCondition
    (metric : SpacetimeMetric)
    (ρ p : SpaceTimePoint → ℝ)
    (u : SpaceTimePoint → Fin 4 → ℝ) : Prop :=
  ∀ (x : SpaceTimePoint) (t : Fin 4 → ℝ),
    metricQuadratic metric x t < 0 →
      0 ≤ (ρ x + p x) * (coordinateContraction (u x) t)^2 +
        p x * metricQuadratic metric x t

/-- Explicit hypotheses under which the displayed perfect-fluid tensor satisfies
the WEC and NEC in the current coordinate interface. -/
structure PerfectFluidEnergyConditionData
    (metric : SpacetimeMetric)
    (ρ p : SpaceTimePoint → ℝ)
    (u : SpaceTimePoint → Fin 4 → ℝ) where
  density_nonnegative : ∀ x, 0 ≤ ρ x
  density_pressure_nonnegative : ∀ x, 0 ≤ ρ x + p x
  weak_frame_condition : PerfectFluidWeakEnergyFrameCondition metric ρ p u

/-- The null energy condition follows algebraically from `ρ+p ≥ 0` because
`g(k,k)=0` removes the pressure term and leaves a nonnegative square. -/
theorem perfectFluid_satisfies_nullEnergyCondition
    (metric : SpacetimeMetric)
    (ρ p : SpaceTimePoint → ℝ)
    (u : SpaceTimePoint → Fin 4 → ℝ)
    (hρp : ∀ x, 0 ≤ ρ x + p x) :
    NullEnergyCondition metric (perfectFluidStressEnergy metric ρ p u) := by
  intro x k hk
  change 0 ≤ stressQuadratic (perfectFluidStressEnergy metric ρ p u) x k
  rw [perfectFluidStressEnergy_quadratic, hk]
  simpa using mul_nonneg (hρp x) (sq_nonneg (coordinateContraction (u x) k))

/-- WEC from the explicit Lorentz-frame quadratic condition for the same
perfect-fluid tensor. -/
theorem perfectFluid_satisfies_weakEnergyCondition
    (metric : SpacetimeMetric)
    (ρ p : SpaceTimePoint → ℝ)
    (u : SpaceTimePoint → Fin 4 → ℝ)
    (hframe : PerfectFluidWeakEnergyFrameCondition metric ρ p u) :
    WeakEnergyCondition metric (perfectFluidStressEnergy metric ρ p u) := by
  intro x t ht
  change 0 ≤ stressQuadratic (perfectFluidStressEnergy metric ρ p u) x t
  rw [perfectFluidStressEnergy_quadratic]
  exact hframe x t ht

/-- Perfect-fluid WEC and NEC derived from explicit pointwise hypotheses, with
no global assumption token. -/
theorem perfectFluid_satisfies_energyConditions
    (metric : SpacetimeMetric)
    (ρ p : SpaceTimePoint → ℝ)
    (u : SpaceTimePoint → Fin 4 → ℝ)
    (data : PerfectFluidEnergyConditionData metric ρ p u) :
    WeakEnergyCondition metric (perfectFluidStressEnergy metric ρ p u) ∧
      NullEnergyCondition metric (perfectFluidStressEnergy metric ρ p u) :=
  ⟨perfectFluid_satisfies_weakEnergyCondition metric ρ p u data.weak_frame_condition,
    perfectFluid_satisfies_nullEnergyCondition metric ρ p u data.density_pressure_nonnegative⟩

end PhysicsLogic.GeneralRelativity
