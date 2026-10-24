import PhysicsLogic.Framework.SpectralGapClustering

open PhysicsLogic.Framework.QuantumGroundSector

variable {A : Type*} [CStarAlgebra A]

example (s : ProjectedCorrelationFunctional A) :
    s.NormalizedPositiveAt =
      (s.expectation 1 = 1 ∧ ∀ a : A,
        0 ≤ (s.expectation (star a * a)).re ∧ 0 = (s.expectation (star a * a)).im) := rfl

example (expectation : A →L[Complex] Complex)
    (ground : A →L[Complex] A →L[Complex] Complex) :
    (ProjectedCorrelationFunctional.mk expectation ground).expectation = expectation ∧
      (ProjectedCorrelationFunctional.mk expectation ground).groundTerm = ground := ⟨rfl, rfl⟩

example (s : ProjectedCorrelationFunctional A) {I : Type*}
    (finite : I -> ProjectedCorrelationFunctional A) (limit : Filter I) :
    s.WeakStarLimitAt finite limit =
      (Filter.Tendsto (fun i => StrongDual.toWeakDual (finite i).expectation) limit
        (nhds (StrongDual.toWeakDual s.expectation)) ∧
      ∀ a : A, Filter.Tendsto (fun i => StrongDual.toWeakDual ((finite i).groundTerm a))
        limit (nhds (StrongDual.toWeakDual (s.groundTerm a)))) := rfl
