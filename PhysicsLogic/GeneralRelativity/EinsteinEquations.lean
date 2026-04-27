import PhysicsLogic.SpaceTime.Curvature
import PhysicsLogic.ClassicalFieldTheory.EnergyMomentum
import PhysicsLogic.QFT.PathIntegral.ActionAndMeasure
import PhysicsLogic.Units
import Mathlib.Tactic

namespace PhysicsLogic.GeneralRelativity

open SpaceTime ClassicalFieldTheory QFT.PathIntegral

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
def satisfiesEFE (consts : GRConstants) (curv : CurvatureTheory metric)
    (T : TensorField 4 4) : Prop :=
  ∀ (x : SpaceTimePoint) (μ ν : Fin 4),
    einsteinTensor curv x μ ν + consts.Λ * metric.g x μ ν =
    einsteinStressCoupling consts * T x μ ν

/-- Vacuum Einstein equations: G_μν + Λg_μν = 0 -/
def VacuumEFE (consts : GRConstants) (curv : CurvatureTheory metric) : Prop :=
  ∀ (x : SpaceTimePoint) (μ ν : Fin 4),
    einsteinTensor curv x μ ν + consts.Λ * metric.g x μ ν = 0

/-- Structure for Einstein field equation theory -/
structure EFETheory (consts : GRConstants) (metric : SpacetimeMetric) where
  /-- Stress-energy tensor selected by the matter action and variational setup. -/
  stressEnergy : TensorField 4 4
  /-- Connection theory for this metric -/
  connection : ConnectionTheory metric
  /-- Curvature theory for this metric -/
  curvature : CurvatureTheory metric
  /-- Einstein-Hilbert action functional:
      `S_EH[g] = (c⁴/16πG) ∫ (R[g] - 2Λ) √(-g) d⁴x`. -/
  einsteinHilbertActionFunctional : ActionFunctional SpacetimeMetric
  /-- Matter action functional `S_matter[g, T]` in this abstraction layer. -/
  matterActionFunctional : ActionFunctional (TensorField 4 4 × SpacetimeMetric)
  /-- EFE from variational principle for the stress tensor associated with the
      chosen matter action. This must not quantify over arbitrary `T`; the
      curvature and metric determine only the stress tensor selected by the
      variational problem. -/
  efe_from_variational_principle : satisfiesEFE consts curvature stressEnergy

/-- Total action: S = S_EH + S_matter -/
noncomputable def totalAction
    (efe : EFETheory consts metric) : ActionScale :=
  efe.einsteinHilbertActionFunctional.eval metric +
    efe.matterActionFunctional.eval (efe.stressEnergy, metric)

/-- Coordinate expression for the covariant divergence of a stress-energy
tensor with respect to the supplied connection. -/
noncomputable def stressEnergyDivergence
    (conn : ConnectionTheory metric) (T : TensorField 4 4)
    (x : SpaceTimePoint) (nu : Fin 4) : ℝ :=
  ∑ mu, conn.covariantDerivativeScalar (fun y => T y mu nu) mu x

/-- Stress-energy conservation in divergence form, `∇_μ T^μν = 0`. -/
def StressEnergyConserved
    (conn : ConnectionTheory metric) (T : TensorField 4 4) : Prop :=
  ∀ x nu, stressEnergyDivergence conn T x nu = 0

/-- Differentiated Einstein-equation data needed to convert the contracted
Bianchi identity into stress-energy conservation.

The field `divergence_relation` is the differentiated EFE after metric
compatibility has removed the cosmological term.  Keeping it explicit is honest:
the current curvature layer stores the contracted Bianchi identity but does not
yet derive the differentiated EFE from tensor-calculus linearity. -/
structure DifferentiatedEFEConservationData
    (consts : GRConstants) (conn : ConnectionTheory metric)
    (curv : CurvatureTheory metric) (T : TensorField 4 4) where
  efe : satisfiesEFE consts curv T
  divergence_relation : ∀ x nu,
    curv.covariantDivergenceEinstein x nu =
      einsteinStressCoupling consts * stressEnergyDivergence conn T x nu

/-- Contracted Bianchi identity plus the differentiated EFE imply
stress-energy conservation:
    `∇_μ G^μν = 0` and `∇_μ G^μν = (8πG/c⁴)∇_μT^μν`
    imply `∇_μT^μν = 0`, because `8πG/c⁴` is nonzero.

    This is a THEOREM (follows from contracted Bianchi identity), not an axiom itself.
-/
theorem stress_energy_conservation_from_efe (consts : GRConstants)
    (conn : ConnectionTheory metric)
    (curv : CurvatureTheory metric)
    (T : TensorField 4 4)
    (data : DifferentiatedEFEConservationData consts conn curv T) :
    StressEnergyConserved conn T := by
  intro x nu
  have hBianchi := curv.contracted_bianchi x nu
  have hRelation := data.divergence_relation x nu
  rw [hBianchi] at hRelation
  exact (mul_eq_zero.mp hRelation.symm).resolve_left
    (einsteinStressCoupling_ne_zero consts)

end PhysicsLogic.GeneralRelativity
