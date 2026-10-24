import PhysicsLogic.Papers.Jarzynski1997

open PhysicsLogic.Framework PhysicsLogic.Papers.Jarzynski1997
open FiniteWorkSamplingPlan MeasureTheory ProbabilityTheory

universe u
variable {S : Type u} {e : ClassicalWorkEnsemble S}

example : ∀ (p : FiniteWorkSamplingPlan e) (b f : Real) (w : S → Real), 0 < b →
    referenceMean (ensemble := e) b w = Real.exp (-b * f) →
      0 < p.relativeTolerance → p.relativeTolerance < 1 →
        ∀ {n : Nat}, 0 < n → ∀ s : Fin n → S,
          |exponentialMean b w s - referenceMean (ensemble := e) b w| ≤
            p.relativeTolerance * referenceMean (ensemble := e) b w →
              f - Real.log (1 + p.relativeTolerance) / b ≤ freeEnergyEstimate b w s ∧
                freeEnergyEstimate b w s ≤ f - Real.log (1 - p.relativeTolerance) / b :=
  relative_exponential_accuracy_controls_the_free_energy_error

example : ∀ (p : FiniteWorkSamplingPlan e) (b : Real) (w : S → Real),
    e.NormalizedAt → p.IndependentRepetitions →
      (letI := e.measurableSpace; MemLp (fun s => Real.exp (-b * w s)) 2 e.measure) →
        p.ExponentialMeanConsistent b w :=
  finite_second_moment_and_independent_repetition_supply_consistency
