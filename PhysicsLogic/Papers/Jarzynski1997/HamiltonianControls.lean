import PhysicsLogic.Papers.Jarzynski1997.HamiltonianWork

/-! A constructed failure of the converse from endpoint work balance to
Hamiltonian motion. No canonical ensemble is claimed for this linear model. -/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Jarzynski1997.HamiltonianCountermodels

open HamiltonianWork MeasureTheory

noncomputable section

def momentumProjection : (Real × Phase 1) →L[Real] Real :=
  (ContinuousLinearMap.proj 0).comp
    ((ContinuousLinearMap.snd Real (Fin 1 → Real) (Fin 1 → Real)).comp
      (ContinuousLinearMap.snd Real Real (Phase 1)))

def linearHamiltonian : Hamiltonian 1 where
  energy := fun control point => control + point.2 0
  controlGradient := fun _ _ => 1
  positionGradient := fun _ _ _ => 0
  momentumGradient := fun _ _ _ => 1

def frozen : SwitchingHistory 1 where
  hamiltonian := linearHamiltonian
  duration := 1
  evolution := MeasurableEquiv.refl (Phase 1)
  trajectory := fun point _ => point

theorem the_control_gradients_are_actual (control : Real) (point : Phase 1) :
    linearHamiltonian.DifferentialAt control point := by
  have differential := ((ContinuousLinearMap.fst Real Real (Phase 1)) + momentumProjection).hasFDerivAt
    (x := (control, point))
  have calibrated := differential.congr_fderiv (g' := canonicalDifferential 1
    (fun _ : Fin 1 => 0) (fun _ => 1)) (by
      apply ContinuousLinearMap.ext
      intro variation
      simp [canonicalDifferential, momentumProjection])
  exact calibrated

def EndpointWorkConsistent : Prop :=
  0 < frozen.duration ∧ ∀ point,
    frozen.trajectory point 0 = frozen.evolution.symm point ∧
      frozen.trajectory point frozen.duration = point ∧
        (∀ time, frozen.hamiltonian.DifferentialAt (frozen.parameter time) (frozen.trajectory point time)) ∧
          IntervalIntegrable (frozen.power point) volume 0 frozen.duration ∧
            frozen.work point = frozen.hamiltonian.energy 1 point -
              frozen.hamiltonian.energy 0 (frozen.evolution.symm point)

theorem the_frozen_history_has_correct_endpoint_work : EndpointWorkConsistent := by
  refine ⟨by norm_num [frozen], fun point => ⟨rfl, rfl, ?_, ?_, ?_⟩⟩
  · intro time
    exact the_control_gradients_are_actual _ _
  · have power : frozen.power point = fun _ : Real => (1 : Real) := by
      funext time
      norm_num [SwitchingHistory.power, frozen, linearHamiltonian]
    rw [power]
    exact intervalIntegrable_const
  · simp [SwitchingHistory.work, SwitchingHistory.power, frozen, linearHamiltonian]

theorem correct_endpoint_work_does_not_establish_hamilton_equations :
    EndpointWorkConsistent ∧ ¬frozen.RealizesSwitching := by
  refine ⟨the_frozen_history_has_correct_endpoint_work, ?_⟩
  intro physical
  have motion := ((physical.2 (0 : Phase 1)).2.2.1 0 (by norm_num [frozen])).2
  have velocity := motion.unique (hasDerivAt_const (0 : Real) (0 : Phase 1))
  have coordinate := congrArg (fun point : Phase 1 => point.1 0) velocity
  norm_num [Hamiltonian.velocity, frozen, linearHamiltonian] at coordinate

end
end PhysicsLogic.Papers.Jarzynski1997.HamiltonianCountermodels
