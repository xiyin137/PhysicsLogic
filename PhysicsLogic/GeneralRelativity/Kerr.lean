import PhysicsLogic.GeneralRelativity.Schwarzschild
import Mathlib.Tactic

namespace PhysicsLogic.GeneralRelativity

open SpaceTime

/-- Rotating black hole parameters -/
structure KerrBlackHoleParams (consts : GRConstants) where
  mass : InvariantMass
  mass_pos : mass > 0
  angularMomentum : LengthScale  -- Specific angular momentum a = J/M
  bound : |angularMomentum.value| ≤ (consts.G * mass / consts.c^2).value  -- Extremality bound

/-- Mass-length parameter `GM/c²` in the Kerr horizon quadratic. -/
noncomputable def kerrMassLengthValue (consts : GRConstants) (M : MassScale) : ℝ :=
  (consts.G * M / consts.c^2).value

/-- Discriminant of the Kerr radial horizon quadratic. -/
noncomputable def kerrHorizonDiscriminant
    (consts : GRConstants) (M : MassScale) (a : LengthScale) : ℝ :=
  (kerrMassLengthValue consts M)^2 - a.value^2

/-- Outer (event) horizon radius -/
noncomputable def kerrOuterHorizon
    (consts : GRConstants) (M : MassScale) (a : LengthScale) : LengthScale :=
  (kerrMassLengthValue consts M +
    Real.sqrt (kerrHorizonDiscriminant consts M a) : ℝ)

/-- Inner (Cauchy) horizon radius -/
noncomputable def kerrInnerHorizon
    (consts : GRConstants) (M : MassScale) (a : LengthScale) : LengthScale :=
  (kerrMassLengthValue consts M -
    Real.sqrt (kerrHorizonDiscriminant consts M a) : ℝ)

/-- When the Kerr horizon discriminant vanishes, the inner and outer horizon
radii coincide. -/
theorem kerrHorizons_coincide_of_zero_discriminant
    (consts : GRConstants) (M : MassScale) (a : LengthScale)
    (hdisc : kerrHorizonDiscriminant consts M a = 0) :
    (kerrInnerHorizon consts M a).value = (kerrOuterHorizon consts M a).value := by
  dsimp [kerrInnerHorizon, kerrOuterHorizon]
  rw [hdisc, Real.sqrt_zero]
  ring

/-- Ergosphere outer boundary -/
noncomputable def ergoregionBoundary (consts : GRConstants) (M : MassScale) (a : LengthScale)
    (θ : ℝ) : LengthScale :=
  (kerrMassLengthValue consts M +
    Real.sqrt ((kerrMassLengthValue consts M)^2 - a.value^2 * (Real.cos θ)^2) : ℝ)

/-- Structure for Kerr spacetime theory -/
structure KerrTheory (consts : GRConstants) (M : MassScale) (a : LengthScale) where
  /-- The Kerr metric -/
  metric : SpacetimeMetric
  /-- Connection theory for Kerr metric -/
  connection : ConnectionTheory metric
  /-- Curvature theory for Kerr metric -/
  curvature : CurvatureTheory metric
  /-- Kerr metric solves vacuum Einstein equations -/
  solves_vacuum_efe : VacuumEFE consts curvature
  /-- Timelike Killing vector (time translation) -/
  timeKilling : SpaceTimePoint → Fin 4 → ℝ
  /-- Axial Killing vector (axial symmetry) -/
  axialKilling : SpaceTimePoint → Fin 4 → ℝ
  /-- Time translation is Killing -/
  time_is_killing : KillingVector connection timeKilling
  /-- Axial is Killing -/
  axial_is_killing : KillingVector connection axialKilling
  /-- Kerr reduces to Schwarzschild when a = 0 -/
  reduces_to_schwarzschild : a = 0 →
    ∀ (hM : M > 0)
      (chart : SchwarzschildMetricChartData consts M hM),
      metric = schwarzschildMetric consts M hM chart
  /-- Frame dragging frequency (Lense-Thirring effect) -/
  frameDraggingFrequency : LengthScale → FrequencyScale  -- as function of radius

/-- Ergosphere: region where all observers must co-rotate with black hole -/
def Ergosphere (consts : GRConstants) (kt : KerrTheory consts M a) : Set SpaceTimePoint :=
  {x | (∑ μ : Fin 4, ∑ ν : Fin 4,
         kt.metric.g x μ ν * kt.timeKilling x μ * kt.timeKilling x ν) > 0}

/-- Extremal Kerr: a = GM/c² (maximal rotation) -/
def IsExtremalKerr (consts : GRConstants) (params : KerrBlackHoleParams consts) : Prop :=
  |params.angularMomentum.value| = (consts.G * params.mass / consts.c^2).value

end PhysicsLogic.GeneralRelativity
