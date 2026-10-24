import PhysicsLogic.Framework.CollisionlessKineticPoisson

open PhysicsLogic.Framework.ElectrostaticKinetic MeasureTheory
open scoped BigOperators

example : Distribution = (Real -> Real -> Real -> Real) := rfl
example : Potential = (Real -> Real -> Real) := rfl
example (particle : Species) : particle.Physical ↔ 0 < particle.mass := Iff.rfl
example (particle : Species) (f : Distribution) (potential : Potential) (t x v : Real) :
    residual particle f potential t x v =
      deriv (fun s => f s x v) t + v * deriv (fun y => f t y v) x -
        (particle.charge / particle.mass) * deriv (potential t) x * deriv (f t x) v := rfl
example (f : Distribution) (potential : Potential) (t x v : Real) :
    RegularAt f potential t x v ↔
      DifferentiableAt Real (fun s => f s x v) t ∧
      DifferentiableAt Real (fun y => f t y v) x ∧
      DifferentiableAt Real (f t x) v ∧ DifferentiableAt Real (potential t) x := Iff.rfl
example (particle : Species) (f : Distribution) (potential : Potential) (t x v : Real) :
    CollisionlessAt particle f potential t x v ↔ particle.Physical ∧
      RegularAt f potential t x v ∧ residual particle f potential t x v = 0 := Iff.rfl
example (k x : Real) : fourierPhase k x = Complex.exp (Complex.I * (k : Complex) * x) := rfl
example (k : Real) (initial : Real -> Complex) (t v : Real) :
    freeStreamingAmplitude k initial t v = fourierPhase (-k * v) t * initial v := rfl
example {S : Type*} [Fintype S] (model : FinitePlasma S) (t x : Real) :
    model.chargeDensity t x = model.fixedChargeDensity x +
      ∑ species, (model.particle species).charge * ∫ v : Real, model.density species t x v := rfl
example {S : Type*} [Fintype S] (model : FinitePlasma S) (t x : Real) :
    model.PoissonAt t x ↔ DifferentiableAt Real (model.potential t) x ∧
      DifferentiableAt Real (deriv (model.potential t)) x ∧
      deriv (deriv (model.potential t)) x = -4 * Real.pi * model.chargeDensity t x := Iff.rfl
example {S : Type*} [Fintype S] (model : FinitePlasma S) (t x : Real) :
    model.NonvacuousVlasovPoissonAt t x ↔
      (∃ species velocity, 0 < model.density species t x velocity) ∧
      (∀ species, Integrable (model.density species t x) ∧
        (∀ velocity, 0 ≤ model.density species t x velocity) ∧
        (∀ velocity, CollisionlessAt (model.particle species) (model.density species)
          model.potential t x velocity)) ∧ model.PoissonAt t x := Iff.rfl
