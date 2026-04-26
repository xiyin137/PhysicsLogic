import PhysicsLogic.ClassicalFieldTheory.EulerLagrange

namespace PhysicsLogic.ClassicalFieldTheory

open SpaceTime

/-- Structure for Noether's theorem and conserved currents -/
structure NoetherTheory (F : Type*) (actionTheory : ActionTheory F)
    (eom : EquationsOfMotion F actionTheory)
    (scalarOps : ScalarFieldOperators) where
  /-- Noether current j^μ associated with continuous symmetry -/
  noetherCurrent :
    (phi : ClassicalField F) →
    (symmetry : ClassicalField F → ClassicalField F) →
    SpaceTimePoint → Fin 4 → ℝ
  /-- Conserved charge Q = ∫ j⁰ d³x -/
  conservedCharge :
    (phi : ClassicalField F) →
    (symmetry : ClassicalField F → ClassicalField F) → ℝ
  /-- Predicate that the transformation is a variational symmetry of the
      action, e.g. `δL = ∂_μ K^μ` on the relevant domain. -/
  isVariationalSymmetry :
    (phi : ClassicalField F) →
    (symmetry : ClassicalField F → ClassicalField F) → Prop
  /-- Distinguished time-translation transformation. -/
  timeTranslation : ClassicalField F → ClassicalField F
  /-- Distinguished spatial-translation transformation in direction `i`. -/
  spatialTranslation : Fin 3 → ClassicalField F → ClassicalField F
  /-- Noether's theorem: continuous symmetry → conserved current
      If δL = ∂_μ K^μ under symmetry transformation, then
      ∂_μ j^μ = 0 (on-shell) -/
  noether_theorem : ∀ (phi : ClassicalField F)
    (symmetry : ClassicalField F → ClassicalField F)
    (_h_symmetry : isVariationalSymmetry phi symmetry)
    (_h : eom.eulerLagrange phi)
    (x : SpaceTimePoint),
    ∑ mu, scalarOps.derivatives.partialDerivative (fun y => noetherCurrent phi symmetry y mu) mu x = 0
  /-- Time translation → energy conservation -/
  energy_from_time_translation : ∀ (phi : ClassicalField F) (x : SpaceTimePoint),
    isVariationalSymmetry phi timeTranslation →
      conservedCharge phi timeTranslation = noetherCurrent phi timeTranslation x 0
  /-- Spatial translation → momentum conservation -/
  momentum_from_spatial_translation : ∀ (phi : ClassicalField F) (i : Fin 3) (x : SpaceTimePoint),
    isVariationalSymmetry phi (spatialTranslation i) →
      conservedCharge phi (spatialTranslation i) =
        noetherCurrent phi (spatialTranslation i) x i.succ

end PhysicsLogic.ClassicalFieldTheory
