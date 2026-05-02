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
structure WeakEnergyCondition (metric : SpacetimeMetric) (T : TensorField 4 4) :
    Prop where
  timelike_stress_nonnegative :
    ∀ (x : SpaceTimePoint) (t : Fin 4 → ℝ),
      metricQuadratic metric x t < 0 →
      stressQuadratic T x t ≥ 0

/-- Null energy condition: T_μν k^μ k^ν ≥ 0 for all null k^μ

    Weaker than WEC, needed for singularity theorems
-/
structure NullEnergyCondition (metric : SpacetimeMetric) (T : TensorField 4 4) :
    Prop where
  null_stress_nonnegative :
    ∀ (x : SpaceTimePoint) (k : Fin 4 → ℝ),
      metricQuadratic metric x k = 0 →
      stressQuadratic T x k ≥ 0

/-- Strong energy condition: (T_μν - ½T g_μν) t^μ t^ν ≥ 0 for all timelike t^μ

    Implies gravity is always attractive (violated by dark energy)
-/
structure StrongEnergyCondition (metric : SpacetimeMetric) (T : TensorField 4 4) :
    Prop where
  timelike_trace_adjusted_nonnegative :
    ∀ (x : SpaceTimePoint) (t : Fin 4 → ℝ),
      metricQuadratic metric x t < 0 →
      let traceT := ∑ μ : Fin 4, ∑ ν : Fin 4, metric.inverseMetric x μ ν * T x μ ν
      (∑ μ : Fin 4, ∑ ν : Fin 4,
        (T x μ ν - (1/2) * traceT * metric.g x μ ν) * t μ * t ν) ≥ 0

/-- Dominant energy condition: energy doesn't flow faster than light

    WEC + for any future-directed timelike t^μ, the energy-momentum flux
    j^μ = g^{μρ} T_{ρν} t^ν is causal (timelike or null): g_μν j^μ j^ν ≤ 0
-/
structure DominantEnergyCondition (metric : SpacetimeMetric) (T : TensorField 4 4) :
    Prop where
  weak_energy : WeakEnergyCondition metric T
  causal_energy_flux :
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
  have hstress_sum :
      stressQuadratic (perfectFluidStressEnergy metric ρ p u) x v =
        Finset.sum Finset.univ
          (fun μ : Fin 4 =>
            Finset.sum Finset.univ
              (fun ν : Fin 4 =>
                (perfectFluidStressEnergy metric ρ p u) x μ ν * v μ * v ν)) := by
    rfl
  rw [hstress_sum]
  simp [perfectFluidStressEnergy, coordinateContraction,
    metricQuadratic, Fin.sum_univ_four]
  ring

/-- The remaining Lorentz-frame input needed for WEC in this coordinate
interface.  In a future orthonormal-frame development this should be derived
from `g(u,u) = -1`, future-directedness, and the reverse Cauchy-Schwarz
inequality rather than supplied as data. -/
structure PerfectFluidWeakEnergyFrameCondition
    (metric : SpacetimeMetric)
    (ρ p : SpaceTimePoint → ℝ)
    (u : SpaceTimePoint → Fin 4 → ℝ) : Prop where
  frame_quadratic_nonnegative :
    ∀ (x : SpaceTimePoint) (t : Fin 4 → ℝ),
      metricQuadratic metric x t < 0 →
        0 ≤ (ρ x + p x) * (coordinateContraction (u x) t)^2 +
          p x * metricQuadratic metric x t

/-- The null energy condition follows algebraically from `ρ+p ≥ 0` because
`g(k,k)=0` removes the pressure term and leaves a nonnegative square. -/
theorem perfectFluid_satisfies_nullEnergyCondition
    (metric : SpacetimeMetric)
    (ρ p : SpaceTimePoint → ℝ)
    (u : SpaceTimePoint → Fin 4 → ℝ)
    (hρp : ∀ x, 0 ≤ ρ x + p x) :
    NullEnergyCondition metric (perfectFluidStressEnergy metric ρ p u) := by
  constructor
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
  constructor
  intro x t ht
  change 0 ≤ stressQuadratic (perfectFluidStressEnergy metric ρ p u) x t
  rw [perfectFluidStressEnergy_quadratic]
  exact hframe.frame_quadratic_nonnegative x t ht

/-- Covariant rest-frame four-velocity for the standard Minkowski chart. -/
def minkowskiRestCovariantVelocity (_x : SpaceTimePoint) (μ : Fin 4) : ℝ :=
  if μ = 0 then -1 else 0

/-- In the standard Minkowski chart, the metric quadratic form has signature
`(-,+,+,+)`. -/
theorem metricQuadratic_minkowski
    (x : SpaceTimePoint) (v : Fin 4 → ℝ) :
    metricQuadratic minkowskiMetric x v =
      -(v 0)^2 + (v 1)^2 + (v 2)^2 + (v 3)^2 := by
  have hmetric_sum :
      metricQuadratic minkowskiMetric x v =
        Finset.sum Finset.univ
          (fun μ : Fin 4 =>
            Finset.sum Finset.univ
              (fun ν : Fin 4 => minkowskiMetric.g x μ ν * v μ * v ν)) := by
    rfl
  rw [hmetric_sum]
  simp [minkowskiMetric, Fin.sum_univ_four]
  ring

/-- The covariant rest velocity contracts with a vector as `-v⁰`. -/
theorem coordinateContraction_minkowskiRestCovariantVelocity
    (x : SpaceTimePoint) (v : Fin 4 → ℝ) :
    coordinateContraction (minkowskiRestCovariantVelocity x) v = -(v 0) := by
  simp [coordinateContraction, minkowskiRestCovariantVelocity]

/-- Perfect-fluid stress tensor for a constant-density, constant-pressure fluid
at rest in the standard Minkowski chart. -/
noncomputable def minkowskiRestPerfectFluidStressEnergy
    (ρ p : ℝ) : TensorField 4 4 :=
  perfectFluidStressEnergy minkowskiMetric (fun _ => ρ) (fun _ => p)
    minkowskiRestCovariantVelocity

/-- In the Minkowski rest frame, `T(v,v)` reduces to
`ρ(v⁰)^2 + p(|v⃗|^2)`. -/
theorem minkowskiRestPerfectFluid_stressQuadratic
    (ρ p : ℝ) (x : SpaceTimePoint) (v : Fin 4 → ℝ) :
    stressQuadratic (minkowskiRestPerfectFluidStressEnergy ρ p) x v =
      ρ * (v 0)^2 + p * ((v 1)^2 + (v 2)^2 + (v 3)^2) := by
  have hstress_sum :
      stressQuadratic (minkowskiRestPerfectFluidStressEnergy ρ p) x v =
        Finset.sum Finset.univ
          (fun μ : Fin 4 =>
            Finset.sum Finset.univ
              (fun ν : Fin 4 =>
                (minkowskiRestPerfectFluidStressEnergy ρ p) x μ ν * v μ * v ν)) := by
    rfl
  rw [minkowskiRestPerfectFluidStressEnergy, perfectFluidStressEnergy_quadratic]
  rw [coordinateContraction_minkowskiRestCovariantVelocity,
    metricQuadratic_minkowski]
  ring

/-- A rest-frame perfect fluid in Minkowski space satisfies the weak energy
condition from the standard pointwise hypotheses `ρ ≥ 0` and `ρ+p ≥ 0`.
The timelike inequality supplies the missing factor
`(v⁰)^2 - |v⃗|^2 ≥ 0`. -/
theorem minkowskiRestPerfectFluid_satisfies_weakEnergyCondition
    (ρ p : ℝ) (hρ : 0 ≤ ρ) (hρp : 0 ≤ ρ + p) :
    WeakEnergyCondition minkowskiMetric
      (minkowskiRestPerfectFluidStressEnergy ρ p) := by
  constructor
  intro x t ht
  have hmetric_sum :
      metricQuadratic minkowskiMetric x t =
        Finset.sum Finset.univ
          (fun μ : Fin 4 =>
            Finset.sum Finset.univ
              (fun ν : Fin 4 => minkowskiMetric.g x μ ν * t μ * t ν)) := by
    rfl
  change 0 ≤ stressQuadratic (minkowskiRestPerfectFluidStressEnergy ρ p) x t
  rw [minkowskiRestPerfectFluid_stressQuadratic]
  have ht0 : 0 ≤ (t 0)^2 := sq_nonneg (t 0)
  have ht1 : 0 ≤ (t 1)^2 := sq_nonneg (t 1)
  have ht2 : 0 ≤ (t 2)^2 := sq_nonneg (t 2)
  have ht3 : 0 ≤ (t 3)^2 := sq_nonneg (t 3)
  let spatialNorm : ℝ := (t 1)^2 + (t 2)^2 + (t 3)^2
  have hspace : 0 ≤ spatialNorm := by nlinarith
  have htimelike :
      -((t 0)^2) + (t 1)^2 + (t 2)^2 + (t 3)^2 < 0 := by
    rw [hmetric_sum] at ht
    simpa [minkowskiMetric, Fin.sum_univ_four, pow_two] using ht
  have hgap : 0 ≤ (t 0)^2 - spatialNorm := by nlinarith
  calc
    ρ * (t 0)^2 + p * ((t 1)^2 + (t 2)^2 + (t 3)^2)
        = ρ * ((t 0)^2 - spatialNorm) + (ρ + p) * spatialNorm := by
          simp [spatialNorm]
          ring
    _ ≥ 0 := add_nonneg (mul_nonneg hρ hgap) (mul_nonneg hρp hspace)

/-- The same concrete Minkowski rest fluid satisfies the null energy condition;
the null equality collapses the contraction to `(ρ+p)|k⃗|²`. -/
theorem minkowskiRestPerfectFluid_satisfies_nullEnergyCondition
    (ρ p : ℝ) (hρp : 0 ≤ ρ + p) :
    NullEnergyCondition minkowskiMetric
      (minkowskiRestPerfectFluidStressEnergy ρ p) := by
  constructor
  intro x k hk
  have hmetric_sum :
      metricQuadratic minkowskiMetric x k =
        Finset.sum Finset.univ
          (fun μ : Fin 4 =>
            Finset.sum Finset.univ
              (fun ν : Fin 4 => minkowskiMetric.g x μ ν * k μ * k ν)) := by
    rfl
  change 0 ≤ stressQuadratic (minkowskiRestPerfectFluidStressEnergy ρ p) x k
  rw [minkowskiRestPerfectFluid_stressQuadratic]
  have hk1 : 0 ≤ (k 1)^2 := sq_nonneg (k 1)
  have hk2 : 0 ≤ (k 2)^2 := sq_nonneg (k 2)
  have hk3 : 0 ≤ (k 3)^2 := sq_nonneg (k 3)
  let spatialNorm : ℝ := (k 1)^2 + (k 2)^2 + (k 3)^2
  have hspace : 0 ≤ spatialNorm := by nlinarith
  have hnull :
      -((k 0)^2) + (k 1)^2 + (k 2)^2 + (k 3)^2 = 0 := by
    rw [hmetric_sum] at hk
    simpa [minkowskiMetric, Fin.sum_univ_four, pow_two] using hk
  have htime_eq : (k 0)^2 = spatialNorm := by nlinarith
  calc
    ρ * (k 0)^2 + p * ((k 1)^2 + (k 2)^2 + (k 3)^2)
        = ρ * spatialNorm + p * spatialNorm := by
          rw [htime_eq]
    _ = (ρ + p) * spatialNorm := by ring
    _ ≥ 0 := mul_nonneg hρp hspace

end PhysicsLogic.GeneralRelativity
