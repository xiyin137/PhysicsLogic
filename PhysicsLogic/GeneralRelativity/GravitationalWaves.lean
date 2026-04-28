import PhysicsLogic.GeneralRelativity.EinsteinEquations
import PhysicsLogic.SpaceTime.Minkowski
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace PhysicsLogic.GeneralRelativity

open SpaceTime ClassicalFieldTheory

/-- Perturbed metric: g_μν = η_μν + h_μν where |h| ≪ 1 -/
structure PerturbedMetric where
  background : SpacetimeMetric
  perturbation : TensorField 4 4
  perturbation_symmetric : ∀ x μ ν, perturbation x μ ν = perturbation x ν μ
  small : ∀ x μ ν, |perturbation x μ ν| < 1

/-- Linearized metric tensor `η_μν + h_μν` in a Minkowski background.

This is a first-order coordinate expression, not by itself a full
`SpacetimeMetric`: the inverse and determinant must come from a genuine metric
object or remain at the linearized-equation level. -/
noncomputable def linearizedMetricTensor (h : TensorField 4 4) :
    TensorField 4 4 :=
  fun x μ ν => minkowskiMetric.g x μ ν + h x μ ν

/-- First-order inverse ansatz `η^μν - h^μν`.  It is kept as an approximation
formula, not as a proof that `η - h` is the exact inverse of `η + h`. -/
noncomputable def linearizedInverseMetricTensor (h : TensorField 4 4) :
    TensorField 4 4 :=
  fun x μ ν => minkowskiMetric.inverseMetric x μ ν - h x μ ν

/-- Symmetric perturbations give a symmetric linearized metric tensor. -/
theorem linearizedMetricTensor_symmetric
    (h : TensorField 4 4)
    (h_symm : ∀ x μ ν, h x μ ν = h x ν μ)
    (x : SpaceTimePoint) (μ ν : Fin 4) :
    linearizedMetricTensor h x μ ν = linearizedMetricTensor h x ν μ := by
  dsimp [linearizedMetricTensor]
  rw [minkowskiMetric.symmetric x μ ν, h_symm x μ ν]

/-- Data required to identify a genuine metric whose coordinate tensor is
`η + h` on the selected linearized-gravity patch.

The old constructor asserted that `η - h` was an exact inverse and that the
Minkowski determinant remained exact.  This package instead keeps the exact
metric object separate from first-order perturbation formulas. -/
structure MinkowskiPerturbationMetricData (h : TensorField 4 4) where
  perturbation_symmetric : ∀ x μ ν, h x μ ν = h x ν μ
  small : ∀ x μ ν, |h x μ ν| < 1
  metric : SpacetimeMetric
  metric_agrees : ∀ x μ ν, metric.g x μ ν = linearizedMetricTensor h x μ ν

/-- The genuine metric supplied by perturbation data. -/
noncomputable def metricPerturbation (h : TensorField 4 4)
    (data : MinkowskiPerturbationMetricData h) :
    SpacetimeMetric :=
  data.metric

/-- Linearized Einstein equations: □h̄_μν = -(16πG/c⁴)T_μν

    where h̄_μν = h_μν - ½η_μν h is trace-reversed perturbation
-/
def satisfiesLinearizedEFE (consts : GRConstants) (scalarOps : ScalarFieldOperators)
    (h : TensorField 4 4) (T : TensorField 4 4) : Prop :=
  ∀ x μ ν,
    let h_trace := ∑ ρ : Fin 4, ∑ σ : Fin 4, minkowskiMetric.inverseMetric x ρ σ * h x ρ σ
    let h_bar := fun x' μ' ν' => h x' μ' ν' - (1/2) * minkowskiMetric.g x' μ' ν' * h_trace
    scalarOps.dalembertian (h_bar · μ ν) x = -(16 * Real.pi * consts.G / consts.c^4) * T x μ ν

/-- Gravitational wave: vacuum perturbation satisfying □h̄_μν = 0 -/
def isGravitationalWave (consts : GRConstants) (scalarOps : ScalarFieldOperators)
    (h : TensorField 4 4) : Prop :=
  satisfiesLinearizedEFE consts scalarOps h (fun _ _ _ => 0)

/-- Transverse-traceless (TT) gauge:
    - h^μ_μ = 0 (traceless)
    - ∂^μ h_μν = 0 (transverse)
    - h_0μ = 0 (no time components)
-/
def satisfiesTTGauge (scalarOps : ScalarFieldOperators) (h : TensorField 4 4) : Prop :=
  (∀ x, ∑ μ : Fin 4, minkowskiMetric.inverseMetric x μ μ * h x μ μ = 0) ∧
  (∀ x ν, ∑ μ : Fin 4, scalarOps.derivatives.partialDerivative (fun y => h y μ ν) μ x = 0) ∧
  (∀ x μ, h x 0 μ = 0)

/-- Gravitational wave polarizations -/
inductive GWPolarization
  | Plus      -- h₊: stretches in x-y directions
  | Cross     -- h×: stretches at 45° to x-y

/-- Plane wave solution: h_μν = A_μν exp(ik^ρx_ρ) -/
noncomputable def planeWave (A : Fin 4 → Fin 4 → ℂ)
    (k : Fin 4 → DimensionlessMomentum) : TensorField 4 4 :=
  fun x μ ν => (A μ ν * Complex.exp (Complex.I * (∑ ρ : Fin 4, k ρ * x ρ))).re

/-- Binary inspiral: two masses spiraling toward merger -/
structure BinarySystem where
  m1 : InvariantMass
  m2 : InvariantMass
  m1_pos : m1 > 0
  m2_pos : m2 > 0
  separation : TimeScale → LengthScale
  orbital_frequency : TimeScale → FrequencyScale

/-- Chirp mass `M_c = (m₁m₂)^(3/5)/(m₁+m₂)^(1/5)` for a compact binary. -/
noncomputable def binaryChirpMass (m1 m2 : InvariantMass) : InvariantMass :=
  ((Real.rpow (m1.value * m2.value) (3 / 5 : ℝ)) /
    (Real.rpow (m1.value + m2.value) (1 / 5 : ℝ)) : InvariantMass)

/-- Positive component masses give a positive chirp mass. -/
theorem binaryChirpMass_pos (m1 m2 : InvariantMass)
    (hm1 : m1 > 0) (hm2 : m2 > 0) :
    binaryChirpMass m1 m2 > 0 := by
  change (0 : Units.Dimful).value < (binaryChirpMass m1 m2).value
  dsimp [binaryChirpMass]
  simp only [Units.Dimful.value_zero]
  have hm1v : 0 < m1.value := by
    change (0 : Units.Dimful).value < m1.value at hm1
    simpa [Units.Dimful.value_zero] using hm1
  have hm2v : 0 < m2.value := by
    change (0 : Units.Dimful).value < m2.value at hm2
    simpa [Units.Dimful.value_zero] using hm2
  positivity

/-- Leading gravitational-wave frequency for a circular binary, `f_GW = 2 f_orb`. -/
noncomputable def binaryGWFrequency (binary : BinarySystem) (t : TimeScale) :
    FrequencyScale :=
  2 * binary.orbital_frequency t

/-- Plus-polarized spatial strain tensor with nonzero `xx` and `yy`
components. -/
def plusPolarizationTensor (amplitude : ℝ) : TensorField 4 4 :=
  fun _ μ ν =>
    if μ = 1 ∧ ν = 1 then amplitude
    else if μ = 2 ∧ ν = 2 then -amplitude
    else 0

/-- Cross-polarized spatial strain tensor with nonzero `xy` and `yx`
components. -/
def crossPolarizationTensor (amplitude : ℝ) : TensorField 4 4 :=
  fun _ μ ν =>
    if (μ = 1 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 1) then amplitude else 0

/-- Ideal plus-arm detector tensor on the transverse spatial plane. -/
noncomputable def plusDetectorOrientation : Fin 3 → Fin 3 → ℝ :=
  fun i j =>
    if i = 0 ∧ j = 0 then (1 / 2 : ℝ)
    else if i = 1 ∧ j = 1 then -(1 / 2 : ℝ)
    else 0

/-- Ideal cross-arm detector tensor on the transverse spatial plane. -/
noncomputable def crossDetectorOrientation : Fin 3 → Fin 3 → ℝ :=
  fun i j =>
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (1 / 2 : ℝ) else 0

/-- Interferometer response obtained by contracting a spatial detector tensor
with the spatial part of a strain perturbation. -/
noncomputable def detectorTensorResponse
    (h : TensorField 4 4) (orientation : Fin 3 → Fin 3 → ℝ)
    (x : SpaceTimePoint) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, orientation i j * h x i.succ j.succ

/-- The plus detector returns the plus-polarization amplitude. -/
theorem detectorTensorResponse_plusPolarization
    (amplitude : ℝ) (x : SpaceTimePoint) :
    detectorTensorResponse (plusPolarizationTensor amplitude) plusDetectorOrientation x =
      amplitude := by
  simp [detectorTensorResponse, plusPolarizationTensor, plusDetectorOrientation,
    Fin.sum_univ_three]
  ring

/-- The cross detector returns the cross-polarization amplitude. -/
theorem detectorTensorResponse_crossPolarization
    (amplitude : ℝ) (x : SpaceTimePoint) :
    detectorTensorResponse (crossPolarizationTensor amplitude) crossDetectorOrientation x =
      amplitude := by
  simp [detectorTensorResponse, crossPolarizationTensor, crossDetectorOrientation,
    Fin.sum_univ_three]
  ring

end PhysicsLogic.GeneralRelativity
