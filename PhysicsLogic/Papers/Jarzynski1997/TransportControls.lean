import PhysicsLogic.Papers.Jarzynski1997.LiouvilleTransport
import Mathlib.Logic.Equiv.Bool
import Mathlib.Tactic

/-! A finite measure diagnostic of the phase-volume premise in the original
equations (6)-(8). It is not an isolated Hamiltonian trajectory. -/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Jarzynski1997.TransportCountermodels

open MeasureTheory

noncomputable section

local instance : MeasurableSpace Bool := ⊤
local instance : MeasurableSingletonClass Bool := ⟨fun _ => trivial⟩

def flip : Bool ≃ᵐ Bool where
  toEquiv := Equiv.boolNot
  measurable_toFun := by intro _ _; trivial
  measurable_invFun := by intro _ _; trivial

def unequalVolume : Measure Bool :=
  (Measure.dirac false + Measure.dirac true) + Measure.dirac true

def model : PhaseTransport Bool where
  phaseVolume := unequalVolume
  evolution := flip
  initialDensity := fun _ => 1 / 3

def testObservable (point : Bool) : Real := if point then 0 else 1

theorem the_phase_integral_has_unequal_weights (observable : Bool → Real) :
    ∫ point, observable point ∂unequalVolume = observable false + 2 * observable true := by
  rw [unequalVolume, integral_add_measure
    ((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))) (integrable_dirac (by simp)),
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
  simp only [integral_dirac]
  ring

theorem the_initial_density_is_normalized : model.ProbabilityDensityAt := by
  refine ⟨measurable_const, fun _ => by norm_num [model], ?_, ?_⟩
  · exact ((integrable_dirac (by simp)).add_measure (integrable_dirac (by simp))).add_measure
      (integrable_dirac (by simp))
  · change (∫ point, (1 / 3 : Real) ∂unequalVolume) = 1
    rw [the_phase_integral_has_unequal_weights]
    norm_num

theorem actual_pushforward_and_unmodified_density_disagree :
    (∫ point, testObservable point ∂model.finalLaw) = 2 / 3 ∧
      (∫ point, model.advectedDensity point * testObservable point ∂model.phaseVolume) = 1 / 3 := by
  constructor
  · rw [PhaseTransport.finalLaw, integral_map_equiv,
      model.initial_density_integrates_observables the_initial_density_is_normalized.1
        the_initial_density_is_normalized.2.1]
    change (∫ point, (1 / 3 : Real) * testObservable (flip point) ∂unequalVolume) = 2 / 3
    rw [the_phase_integral_has_unequal_weights]
    norm_num [testObservable, flip, Equiv.boolNot]
  · change (∫ point, (1 / 3 : Real) * testObservable point ∂unequalVolume) = 1 / 3
    rw [the_phase_integral_has_unequal_weights]
    norm_num [testObservable]

theorem invertible_probability_transport_does_not_supply_liouville_density_conservation :
    model.ProbabilityDensityAt ∧ IsProbabilityMeasure model.finalLaw ∧ ¬model.LiouvilleAt := by
  refine ⟨the_initial_density_is_normalized,
    model.actual_pushforward_preserves_probability the_initial_density_is_normalized, ?_⟩
  intro liouville
  have equality := model.liouville_transport_integrates_final_observables
    the_initial_density_is_normalized liouville testObservable
  rw [actual_pushforward_and_unmodified_density_disagree.1,
    actual_pushforward_and_unmodified_density_disagree.2] at equality
  norm_num at equality

end
end PhysicsLogic.Papers.Jarzynski1997.TransportCountermodels
