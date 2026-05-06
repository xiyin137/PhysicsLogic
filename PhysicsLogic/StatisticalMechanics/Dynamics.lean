import PhysicsLogic.StatisticalMechanics.Foundations

namespace PhysicsLogic.StatisticalMechanics

universe u v

/-- Time evolution on algebraic states. -/
structure StateEvolution (A : OrderedObservableAlgebra.{u, v}) where
  /-- Evolve a state by a real time. -/
  evolve : ℝ → AlgebraicState A → AlgebraicState A
  /-- Evolution at time zero is the identity on states. -/
  at_zero : ∀ state : AlgebraicState A, evolve 0 state = state
  /-- Group law for reversible state evolution. -/
  composition :
    ∀ (s t : ℝ) (state : AlgebraicState A),
      evolve (s + t) state = evolve s (evolve t state)

/-- Stationary state for a displayed evolution. -/
structure StationaryState
    {A : OrderedObservableAlgebra.{u, v}}
    (evolution : StateEvolution A) (state : AlgebraicState A) : Prop where
  /-- The state is invariant under all displayed times. -/
  invariant : ∀ t : ℝ, evolution.evolve t state = state

/-- Observable-level diagnostic used for equilibration and thermalization
statements. -/
structure ObservableDiagnostic (A : OrderedObservableAlgebra.{u, v}) where
  /-- Observable whose expectation is monitored. -/
  observable : A.Observable
  /-- Target expectation value. -/
  targetValue : ℝ
  /-- Allowed error. -/
  tolerance : ℝ
  /-- The tolerance is nonnegative. -/
  tolerance_nonnegative : 0 ≤ tolerance

/-- Equilibration record for one displayed diagnostic and finite time window.
This keeps equilibration separate from exact stationarity or thermalization. -/
structure EquilibrationRecord (A : OrderedObservableAlgebra.{u, v}) where
  /-- State evolution being studied. -/
  evolution : StateEvolution A
  /-- Initial state. -/
  initialState : AlgebraicState A
  /-- Candidate equilibrium state. -/
  equilibriumState : AlgebraicState A
  /-- Diagnostic observable and tolerance. -/
  diagnostic : ObservableDiagnostic A
  /-- Start of the claimed equilibration window. -/
  windowStart : ℝ
  /-- End of the claimed equilibration window. -/
  windowEnd : ℝ
  /-- The window is ordered. -/
  window_order : windowStart ≤ windowEnd
  /-- The equilibrium state realizes the diagnostic target. -/
  equilibrium_target :
    equilibriumState.expect diagnostic.observable = diagnostic.targetValue
  /-- In the displayed window, evolved expectations stay within tolerance of
  the diagnostic target. -/
  close_on_window :
    ∀ t : ℝ,
      windowStart ≤ t →
        t ≤ windowEnd →
          |(evolution.evolve t initialState).expect diagnostic.observable -
            diagnostic.targetValue| ≤ diagnostic.tolerance

/-- Thermalization record relative to a finite canonical ensemble. -/
structure ThermalizationClaimRecord
    (A : OrderedObservableAlgebra.{u, v}) where
  /-- Underlying evolution. -/
  evolution : StateEvolution A
  /-- Initial state. -/
  initialState : AlgebraicState A
  /-- Canonical ensemble proposed as thermal target. -/
  canonicalTarget : FiniteCanonicalEnsemble A
  /-- Diagnostic observable and tolerance. -/
  diagnostic : ObservableDiagnostic A
  /-- Time after which the diagnostic is thermal. -/
  thermalizationTime : ℝ
  /-- Thermalization time is nonnegative. -/
  thermalizationTime_nonnegative : 0 ≤ thermalizationTime
  /-- The canonical target realizes the diagnostic target. -/
  canonical_target :
    canonicalTarget.gibbsState.expect diagnostic.observable = diagnostic.targetValue
  /-- For all later times, the evolved diagnostic expectation remains near the
  canonical expectation. -/
  eventually_thermal :
    ∀ t : ℝ,
      thermalizationTime ≤ t →
        |(evolution.evolve t initialState).expect diagnostic.observable -
          canonicalTarget.gibbsState.expect diagnostic.observable| ≤
          diagnostic.tolerance

/-- Ergodicity boundary for one observable: the displayed time average equals
the ensemble expectation in the invariant state. -/
structure ErgodicityBoundary
    (A : OrderedObservableAlgebra.{u, v}) where
  /-- Evolution being averaged. -/
  evolution : StateEvolution A
  /-- Invariant state used for the ensemble average. -/
  invariantState : AlgebraicState A
  /-- Invariance law for the state. -/
  stationary : StationaryState evolution invariantState
  /-- Observable being tested. -/
  observable : A.Observable
  /-- Displayed time-average value. -/
  timeAverage : ℝ
  /-- Time average equals the invariant-state expectation. -/
  timeAverage_eq_ensemble :
    timeAverage = invariantState.expect observable

/-- Mixing boundary for two observables and a displayed late-time correlation
limit. -/
structure MixingBoundary
    (A : OrderedObservableAlgebra.{u, v}) where
  /-- Evolution used to transport states. -/
  evolution : StateEvolution A
  /-- Invariant state. -/
  invariantState : AlgebraicState A
  /-- First observable. -/
  observableLeft : A.Observable
  /-- Second observable. -/
  observableRight : A.Observable
  /-- Finite-time correlation function. -/
  correlation : ℝ → ℝ
  /-- Factorized late-time value. -/
  factorizedLimit : ℝ
  /-- Factorized value equals product of invariant expectations. -/
  factorizedLimit_eq :
    factorizedLimit =
      invariantState.expect observableLeft * invariantState.expect observableRight
  /-- Named convergence boundary for the displayed correlation function. -/
  convergenceBoundary : Type v

/-- Discrete effective Markov dynamics on algebraic states. -/
structure MarkovEffectiveDynamics
    (A : OrderedObservableAlgebra.{u, v}) where
  /-- State after a displayed number of effective Markov steps. -/
  stepEvolution : ℕ → AlgebraicState A → AlgebraicState A
  /-- Zero steps leave the state unchanged. -/
  zero_steps : ∀ state : AlgebraicState A, stepEvolution 0 state = state
  /-- Semigroup law for the effective dynamics. -/
  semigroup :
    ∀ (m k : ℕ) (state : AlgebraicState A),
      stepEvolution (m + k) state =
        stepEvolution m (stepEvolution k state)
  /-- Stationary state for the effective dynamics. -/
  stationaryState : AlgebraicState A
  /-- The stationary state is fixed by every displayed step count. -/
  stationary_fixed :
    ∀ steps : ℕ, stepEvolution steps stationaryState = stationaryState

/-- Dephasing channel boundary: a projection-like effective channel that fixes
chosen macroscopic expectations. -/
structure DephasingChannelRecord
    (A : OrderedObservableAlgebra.{u, v}) where
  /-- Effective dephasing channel. -/
  channel : AlgebraicState A → AlgebraicState A
  /-- Applying the channel twice equals applying it once. -/
  idempotent : ∀ state : AlgebraicState A, channel (channel state) = channel state
  /-- Observable whose expectation is preserved by dephasing. -/
  preservedObservable : A.Observable
  /-- The displayed observable expectation is preserved. -/
  preserves_expectation :
    ∀ state : AlgebraicState A,
      (channel state).expect preservedObservable =
        state.expect preservedObservable

theorem StateEvolution.evolve_zero
    {A : OrderedObservableAlgebra.{u, v}} (evolution : StateEvolution A)
    (state : AlgebraicState A) :
    evolution.evolve 0 state = state :=
  evolution.at_zero state

theorem MarkovEffectiveDynamics.zero_step_law
    {A : OrderedObservableAlgebra.{u, v}} (markov : MarkovEffectiveDynamics A)
    (state : AlgebraicState A) :
    markov.stepEvolution 0 state = state :=
  markov.zero_steps state

end PhysicsLogic.StatisticalMechanics
