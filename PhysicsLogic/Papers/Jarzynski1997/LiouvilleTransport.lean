import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Ensemble Transport in Jarzynski 1997

The original author TeX, the isolated-system argument surrounding equations
(6)-(8), uses an invertible Hamiltonian trajectory map, conserved phase volume,
and transport of a normalized initial density. The same argument is applied
to the combined system and reservoir before equation (9). This module records
that finite-time measure mechanism; it does not infer it from determinism or
prove Hamiltonian ODE existence. It stays paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Jarzynski1997

open MeasureTheory
open scoped ENNReal

universe u

structure PhaseTransport (Phase : Type u) [MeasurableSpace Phase] where
  phaseVolume : Measure Phase
  evolution : Phase ≃ᵐ Phase
  initialDensity : Phase → Real

namespace PhaseTransport

variable {Phase : Type u} [MeasurableSpace Phase]

noncomputable section

def initialLaw (model : PhaseTransport Phase) : Measure Phase :=
  model.phaseVolume.withDensity (fun point => ENNReal.ofReal (model.initialDensity point))

def finalLaw (model : PhaseTransport Phase) : Measure Phase :=
  Measure.map model.evolution model.initialLaw

def advectedDensity (model : PhaseTransport Phase) (point : Phase) : Real :=
  model.initialDensity (model.evolution.symm point)

def ProbabilityDensityAt (model : PhaseTransport Phase) : Prop :=
  Measurable model.initialDensity ∧ (∀ point, 0 ≤ model.initialDensity point) ∧
    Integrable model.initialDensity model.phaseVolume ∧
      ∫ point, model.initialDensity point ∂model.phaseVolume = 1

def LiouvilleAt (model : PhaseTransport Phase) : Prop :=
  MeasurePreserving model.evolution model.phaseVolume model.phaseVolume

theorem initial_density_defines_a_probability_law (model : PhaseTransport Phase)
    (density : model.ProbabilityDensityAt) : IsProbabilityMeasure model.initialLaw := by
  apply isProbabilityMeasure_iff.mpr
  rw [initialLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal density.2.2.1 (Filter.Eventually.of_forall density.2.1),
    density.2.2.2, ENNReal.ofReal_one]

theorem actual_pushforward_preserves_probability (model : PhaseTransport Phase)
    (density : model.ProbabilityDensityAt) : IsProbabilityMeasure model.finalLaw := by
  letI := model.initial_density_defines_a_probability_law density
  exact Measure.isProbabilityMeasure_map model.evolution.measurable.aemeasurable

theorem initial_density_integrates_observables (model : PhaseTransport Phase)
    (measurable : Measurable model.initialDensity)
    (nonnegative : ∀ point, 0 ≤ model.initialDensity point) (observable : Phase → Real) :
    ∫ point, observable point ∂model.initialLaw =
      ∫ point, model.initialDensity point * observable point ∂model.phaseVolume := by
  rw [initialLaw, integral_withDensity_eq_integral_toReal_smul measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (nonnegative _), smul_eq_mul]

/-- The final ensemble is the actual pushforward. Phase-volume conservation
turns its density into the initial density evaluated at the inverse trajectory. -/
theorem liouville_transport_integrates_final_observables (model : PhaseTransport Phase)
    (density : model.ProbabilityDensityAt) (liouville : model.LiouvilleAt)
    (observable : Phase → Real) :
    ∫ point, observable point ∂model.finalLaw =
      ∫ point, model.advectedDensity point * observable point ∂model.phaseVolume := by
  rw [finalLaw, integral_map_equiv,
    model.initial_density_integrates_observables density.1 density.2.1]
  have transported := liouville.integral_comp'
    (fun point => model.advectedDensity point * observable point)
  simpa only [advectedDensity, MeasurableEquiv.symm_apply_apply] using transported

end
end PhaseTransport
end PhysicsLogic.Papers.Jarzynski1997
