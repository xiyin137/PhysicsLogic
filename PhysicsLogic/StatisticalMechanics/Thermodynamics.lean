import PhysicsLogic.StatisticalMechanics.Dynamics

namespace PhysicsLogic.StatisticalMechanics

open scoped BigOperators

universe u v w

/-- Convex family of trial states.  Feasibility is represented by the trial
carrier itself, not by an unconstrained predicate over arbitrary states. -/
structure ConvexTrialFamily (A : OrderedObservableAlgebra.{u, v}) where
  /-- Trial witness type. -/
  Trial : Type w
  /-- State represented by a trial witness. -/
  trialState : Trial → AlgebraicState A
  /-- Convex combination operation on trial witnesses. -/
  convexCombination : ℝ → Trial → Trial → Trial
  /-- Expectations of convex-combined trials are convex combinations of
  expectations. -/
  convex_expectation_law :
    ∀ (lambda : ℝ) (left right : Trial) (observable : A.Observable),
      (trialState (convexCombination lambda left right)).expect observable =
        lambda * (trialState left).expect observable +
          (1 - lambda) * (trialState right).expect observable

/-- Variational principle over a displayed trial family and constraint values. -/
structure VariationalPrincipleRecord
    (A : OrderedObservableAlgebra.{u, v}) (constraintCount : ℕ) where
  /-- Trial family. -/
  family : ConvexTrialFamily.{u, v, w} A
  /-- Objective functional on trials. -/
  objective : family.Trial → ℝ
  /-- Constraint values carried by each trial. -/
  constraintValue : family.Trial → Fin constraintCount → ℝ
  /-- Target constraint values. -/
  targetConstraint : Fin constraintCount → ℝ
  /-- Minimizing trial. -/
  minimizer : family.Trial
  /-- The minimizer satisfies the displayed constraints. -/
  minimizer_constraints :
    ∀ i : Fin constraintCount,
      constraintValue minimizer i = targetConstraint i
  /-- Minimality over all trials satisfying the displayed constraints. -/
  minimality :
    ∀ trial : family.Trial,
      (∀ i : Fin constraintCount,
        constraintValue trial i = targetConstraint i) →
        objective minimizer ≤ objective trial

/-- Legendre-Fenchel dual pair.  This is the safe convex-duality primitive for
thermodynamic potentials; differentiable Legendre transforms require additional
theorem boundaries. -/
structure LegendreFenchelDualPair where
  /-- Primal variable carrier. -/
  Primal : Type u
  /-- Dual variable carrier. -/
  Dual : Type v
  /-- Pairing between primal and dual variables. -/
  pairing : Primal → Dual → ℝ
  /-- Primal convex potential. -/
  primalPotential : Primal → ℝ
  /-- Dual convex potential. -/
  dualPotential : Dual → ℝ
  /-- Young-Fenchel inequality for the displayed pair. -/
  young_fenchel :
    ∀ (x : Primal) (y : Dual),
      pairing x y ≤ primalPotential x + dualPotential y

/-- Thermodynamic representation for a scalable family of states. -/
structure ThermodynamicRepresentationRecord
    (A : OrderedObservableAlgebra.{u, v}) (variableCount : ℕ) where
  /-- Finite-size or regulator-indexed states. -/
  stateFamily : ℕ → AlgebraicState A
  /-- Thermodynamic variables at each finite size. -/
  thermoVariables : ℕ → Fin variableCount → ℝ
  /-- Thermodynamic potential at each finite size. -/
  potential : ℕ → ℝ
  /-- Displayed derivative or subgradient of the potential. -/
  potentialDerivative : ℕ → Fin variableCount → ℝ
  /-- Conjugate thermodynamic variable. -/
  conjugateVariable : ℕ → Fin variableCount → ℝ
  /-- Natural-variable law for the displayed potential. -/
  conjugate_eq_potentialDerivative :
    ∀ (N : ℕ) (i : Fin variableCount),
      conjugateVariable N i = potentialDerivative N i
  /-- Stability quadratic form, such as a Hessian or susceptibility matrix. -/
  stabilityMatrix : ℕ → Fin variableCount → Fin variableCount → ℝ
  /-- Stability is represented as a positive semidefinite quadratic form. -/
  stability_positive :
    ∀ (N : ℕ) (coeff : Fin variableCount → ℝ),
      0 ≤
        ∑ i : Fin variableCount,
          ∑ j : Fin variableCount,
            coeff i * stabilityMatrix N i j * coeff j

/-- Thermal contact between two thermodynamic representations. -/
structure ThermalContactRecord
    (left right : OrderedObservableAlgebra.{u, v}) where
  /-- Left canonical ensemble. -/
  leftEnsemble : FiniteCanonicalEnsemble left
  /-- Right canonical ensemble. -/
  rightEnsemble : FiniteCanonicalEnsemble right
  /-- Observable measuring energy exchange on the left side. -/
  leftExchangeObservable : left.Observable
  /-- Observable measuring energy exchange on the right side. -/
  rightExchangeObservable : right.Observable
  /-- Shared inverse temperature at equilibrium. -/
  betaEquilibrium : ℝ
  /-- Left ensemble has the shared inverse temperature. -/
  left_beta_eq : leftEnsemble.beta = betaEquilibrium
  /-- Right ensemble has the shared inverse temperature. -/
  right_beta_eq : rightEnsemble.beta = betaEquilibrium
  /-- Energy exchanged by one side is balanced by the other, in expectation. -/
  exchange_balance :
    leftEnsemble.gibbsState.expect leftExchangeObservable +
      rightEnsemble.gibbsState.expect rightExchangeObservable = 0

/-- Boundary for interchanging a thermodynamic limit with differentiation. -/
structure DerivativeLimitInterchangeBoundary where
  /-- Finite-size observable depending on a real control parameter. -/
  finiteObservable : ℕ → ℝ → ℝ
  /-- Limiting observable. -/
  limitObservable : ℝ → ℝ
  /-- Finite derivative values. -/
  finiteDerivative : ℕ → ℝ → ℝ
  /-- Derivative of the limiting observable. -/
  derivativeOfLimit : ℝ → ℝ
  /-- Limit of finite derivatives. -/
  limitOfDerivatives : ℝ → ℝ
  /-- The displayed interchange law. -/
  derivative_limit_interchange :
    ∀ parameter : ℝ,
      derivativeOfLimit parameter = limitOfDerivatives parameter

theorem ThermalContactRecord.left_beta_matches_right
    {left right : OrderedObservableAlgebra.{u, v}}
    (contact : ThermalContactRecord left right) :
    contact.leftEnsemble.beta = contact.rightEnsemble.beta := by
  rw [contact.left_beta_eq, contact.right_beta_eq]

end PhysicsLogic.StatisticalMechanics
