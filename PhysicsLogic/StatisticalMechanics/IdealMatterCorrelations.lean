import PhysicsLogic.StatisticalMechanics.Thermodynamics

namespace PhysicsLogic.StatisticalMechanics

open scoped BigOperators

universe u v w

/-- Ideal benchmark with finitely many modes and additive energy
expectations. -/
structure IdealBenchmarkRecord
    (A : OrderedObservableAlgebra.{u, v}) (Mode : Type w) [Fintype Mode] where
  /-- State used for the benchmark. -/
  state : AlgebraicState A
  /-- Occupation observable for each mode. -/
  occupationObservable : Mode → A.Observable
  /-- Energy of each mode. -/
  modeEnergy : Mode → ℝ
  /-- Total energy observable. -/
  totalEnergyObservable : A.Observable
  /-- Expected total energy decomposes into the displayed finite mode sum. -/
  totalEnergy_expectation_law :
    state.expect totalEnergyObservable =
      ∑ mode : Mode,
        modeEnergy mode * state.expect (occupationObservable mode)

/-- Continuum density-of-states approximation boundary.  The approximation is
tracked with an explicit finite sum, continuum value, and remainder. -/
structure ContinuumDensityOfStatesApproximation where
  /-- Finite regulated sum. -/
  finiteSum : ℕ → ℝ
  /-- Continuum approximation value. -/
  continuumValue : ℝ
  /-- Regulator-dependent remainder. -/
  remainder : ℕ → ℝ
  /-- Positive error budget. -/
  errorBudget : ℕ → ℝ
  /-- The finite sum splits into continuum value plus remainder. -/
  approximation_law :
    ∀ cutoff : ℕ,
      finiteSum cutoff = continuumValue + remainder cutoff
  /-- The remainder is bounded by the displayed error budget. -/
  remainder_bound :
    ∀ cutoff : ℕ,
      |remainder cutoff| ≤ errorBudget cutoff

/-- Correlation diagnostic with full, product, and connected correlators. -/
structure CorrelationDiagnosticRecord
    (A : OrderedObservableAlgebra.{u, v}) (Site : Type w) where
  /-- State in which correlations are measured. -/
  state : AlgebraicState A
  /-- Observable assigned to each site. -/
  observableAt : Site → A.Observable
  /-- Displayed distance between sites. -/
  distance : Site → Site → ℝ
  /-- Full two-point correlator. -/
  twoPoint : Site → Site → ℝ
  /-- Product of one-point expectations. -/
  productPart : Site → Site → ℝ
  /-- Connected correlator. -/
  connected : Site → Site → ℝ
  /-- Product part is the product of displayed one-point expectations. -/
  productPart_law :
    ∀ x y : Site,
      productPart x y =
        state.expect (observableAt x) * state.expect (observableAt y)
  /-- Connected correlator is full minus product. -/
  connected_law :
    ∀ x y : Site,
      connected x y = twoPoint x y - productPart x y
  /-- Correlation length or decay scale. -/
  decayScale : ℝ
  /-- Decay scale is positive. -/
  decayScale_positive : 0 < decayScale
  /-- Displayed long-distance bound. -/
  connected_bound :
    ∀ x y : Site,
      |connected x y| ≤ decayScale / (1 + distance x y * distance x y)

/-- Virial expansion boundary with explicit partial sums and remainder
control. -/
structure VirialExpansionBoundary where
  /-- Virial coefficient. -/
  coefficient : ℕ → ℝ
  /-- Density parameter. -/
  density : ℝ
  /-- Partial sum through a given order. -/
  partialSum : ℕ → ℝ
  /-- Remainder after truncation. -/
  remainder : ℕ → ℝ
  /-- Target pressure or equation-of-state value. -/
  targetValue : ℝ
  /-- Partial sum is represented by the finite coefficient polynomial. -/
  partialSum_law :
    ∀ order : ℕ,
      partialSum order =
        ∑ k : Fin (order + 1),
          coefficient k.val * density ^ k.val
  /-- Target value equals partial sum plus displayed remainder. -/
  target_eq_partial_plus_remainder :
    ∀ order : ℕ,
      targetValue = partialSum order + remainder order

/-- Cluster expansion regime with a convergence boundary. -/
structure ClusterExpansionRegime
    (Polymer : Type u) [Fintype Polymer] where
  /-- Weight of each polymer. -/
  polymerWeight : Polymer → ℝ
  /-- Absolute summability budget. -/
  summabilityBudget : ℝ
  /-- Positive summability budget. -/
  summabilityBudget_positive : 0 < summabilityBudget
  /-- Displayed finite summability estimate. -/
  finite_summability :
    ∑ polymer : Polymer, |polymerWeight polymer| ≤ summabilityBudget
  /-- Convergence theorem or support boundary for the full cluster expansion. -/
  convergenceBoundary : Type v

theorem IdealBenchmarkRecord.totalEnergy_expectation
    {A : OrderedObservableAlgebra.{u, v}} {Mode : Type w} [Fintype Mode]
    (ideal : IdealBenchmarkRecord A Mode) :
    ideal.state.expect ideal.totalEnergyObservable =
      ∑ mode : Mode,
        ideal.modeEnergy mode * ideal.state.expect (ideal.occupationObservable mode) :=
  ideal.totalEnergy_expectation_law

end PhysicsLogic.StatisticalMechanics
