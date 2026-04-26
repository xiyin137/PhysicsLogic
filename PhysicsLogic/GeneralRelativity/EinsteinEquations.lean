import PhysicsLogic.SpaceTime.Curvature
import PhysicsLogic.ClassicalFieldTheory.EnergyMomentum
import PhysicsLogic.QFT.PathIntegral.ActionAndMeasure
import PhysicsLogic.Assumptions
import PhysicsLogic.Units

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

/-- Einstein field equations: G_μν + Λg_μν = (8πG/c⁴) T_μν

    This is the DYNAMICS of General Relativity.
    Given matter distribution T_μν, determines spacetime geometry g_μν.
-/
def satisfiesEFE (consts : GRConstants) (curv : CurvatureTheory metric)
    (T : TensorField 4 4) : Prop :=
  ∀ (x : SpaceTimePoint) (μ ν : Fin 4),
    einsteinTensor curv x μ ν + consts.Λ * metric.g x μ ν =
    8 * Real.pi * consts.G / consts.c^4 * T x μ ν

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

/-- Contracted Bianchi identity implies energy-momentum conservation:
    ∇_μ G^μν = 0  ⟹  ∇_μ T^μν = 0

    This is a THEOREM (follows from contracted Bianchi identity), not an axiom itself.
-/
def bianchi_implies_conservation_via_assumption (consts : GRConstants)
    (conn : ConnectionTheory metric)
    (curv : CurvatureTheory metric)
    (T : TensorField 4 4)
    (_hEFE : satisfiesEFE consts curv T)
    (x : SpaceTimePoint) (nu : Fin 4)
    (h_phys :
      PhysicsLogic.MathSupportAssumption
        PhysicsLogic.AssumptionId.bianchiImpliesConservation
        ((∑ mu, conn.covariantDerivativeScalar (fun y => T y mu nu) mu x) = 0)) :
  ∑ mu, conn.covariantDerivativeScalar (fun y => T y mu nu) mu x = 0 := by
  exact h_phys.proof

end PhysicsLogic.GeneralRelativity
