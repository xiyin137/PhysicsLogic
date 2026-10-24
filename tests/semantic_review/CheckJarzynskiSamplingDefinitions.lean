import PhysicsLogic.Papers.Jarzynski1997

open PhysicsLogic.Framework PhysicsLogic.Papers.Jarzynski1997 MeasureTheory
open scoped BigOperators

universe u
variable {S : Type u} (e : ClassicalWorkEnsemble S) (p : FiniteWorkSamplingPlan e)

example (b : Real) (w : S → Real) (n : Nat) (s : Fin n → S) :
    FiniteWorkSamplingPlan.exponentialMean b w s = (∑ i, Real.exp (-b * w (s i))) / n := rfl
example (b : Real) (w : S → Real) (n : Nat) (s : Fin n → S) :
    FiniteWorkSamplingPlan.freeEnergyEstimate b w s =
      -(b⁻¹) * Real.log ((∑ i, Real.exp (-b * w (s i))) / n) := rfl
example : p.IndependentRepetitions =
    (letI := e.measurableSpace; ∀ n, p.sampleLaw n = Measure.pi (fun _ : Fin n => e.measure)) := rfl
example (b : Real) (w : S → Real) : p.SamplingDomain b w =
    (letI := e.measurableSpace
     0 < b ∧ e.ExponentialWorkDomainAt b w ∧ Measurable w ∧
       (∀ n, IsProbabilityMeasure (p.sampleLaw n)) ∧ 0 < p.maxAffordableSamples ∧
         0 < p.relativeTolerance ∧ p.relativeTolerance < 1 ∧
           0 < p.failureAllowance ∧ p.failureAllowance < 1) := rfl
example (b : Real) (w : S → Real) (n : Nat) : p.ReliableAtCount b w n =
    (0 < n ∧ p.failureProbability b w n p.relativeTolerance ≤ ENNReal.ofReal p.failureAllowance) := rfl
example (b : Real) (w : S → Real) : p.ExponentialMeanConsistent b w =
    (letI := e.measurableSpace
     ∀ tolerance : Real, 0 < tolerance → ∀ allowance : Real, 0 < allowance →
       ∃ first : Nat, 0 < first ∧ ∀ n, first ≤ n →
         p.sampleLaw n {s | tolerance < |FiniteWorkSamplingPlan.exponentialMean b w s -
           FiniteWorkSamplingPlan.referenceMean (ensemble := e) b w|} ≤ ENNReal.ofReal allowance) := rfl
