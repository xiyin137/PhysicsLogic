import PhysicsLogic.Units
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace PhysicsLogic.StatisticalMechanics

open scoped BigOperators

universe u v

/-- Observable algebra interface used by the statistical-mechanics substrate.

The positive cone is represented by explicit witnesses instead of an arbitrary
`Observable → Prop` predicate.  A concrete algebra can choose witnesses such as
squares, positive matrices, or positive functions. -/
structure OrderedObservableAlgebra where
  /-- Observable carrier. -/
  Observable : Type u
  /-- Zero observable. -/
  zero : Observable
  /-- Addition of observables. -/
  add : Observable → Observable → Observable
  /-- Real scalar multiplication of observables. -/
  smul : ℝ → Observable → Observable
  /-- Unit observable. -/
  unit : Observable
  /-- Witness type for positive observables. -/
  PositiveWitness : Type v
  /-- Observable represented by a positivity witness. -/
  positiveObservable : PositiveWitness → Observable

/-- A statistical state is a positive normalized expectation functional on an
ordered observable algebra. -/
structure AlgebraicState (A : OrderedObservableAlgebra.{u, v}) where
  /-- Expectation value. -/
  expect : A.Observable → ℝ
  /-- Expectation of the zero observable. -/
  expect_zero : expect A.zero = 0
  /-- Linearity over observable addition. -/
  expect_add :
    ∀ O₁ O₂ : A.Observable, expect (A.add O₁ O₂) = expect O₁ + expect O₂
  /-- Linearity over real scalar multiplication. -/
  expect_smul :
    ∀ (a : ℝ) (O : A.Observable), expect (A.smul a O) = a * expect O
  /-- Positivity on witness-presented positive observables. -/
  positive :
    ∀ w : A.PositiveWitness, 0 ≤ expect (A.positiveObservable w)
  /-- Normalization on the unit observable. -/
  normalized : expect A.unit = 1

/-- Density representation of an algebraic state by a trace-pairing formula.
This is a representation theorem boundary, not the primitive definition of a
state. -/
structure DensityRepresentation
    (A : OrderedObservableAlgebra.{u, v}) (state : AlgebraicState A) where
  /-- Density object inside the displayed observable algebra. -/
  density : A.Observable
  /-- Trace or integration pairing used by the representation. -/
  tracePairing : A.Observable → A.Observable → ℝ
  /-- Expectation is represented by pairing the density with each observable. -/
  representation_law :
    ∀ O : A.Observable, state.expect O = tracePairing density O
  /-- Density is a positive observable in the displayed positive cone. -/
  density_positive :
    ∃ w : A.PositiveWitness, A.positiveObservable w = density
  /-- Density is normalized by the same trace pairing. -/
  density_normalized : tracePairing density A.unit = 1

/-- Entropy families must state which entropy notion they encode. -/
inductive EntropyKind where
  | vonNeumann
  | shannonGibbs
  | boltzmann
  | coarseGrained
  | thermodynamic
  | entanglement
deriving DecidableEq, Repr

/-- Entropy functional on algebraic states, tagged by entropy kind. -/
structure EntropyFunctional (A : OrderedObservableAlgebra.{u, v}) where
  /-- Entropy notion being represented. -/
  kind : EntropyKind
  /-- Entropy value on states. -/
  value : AlgebraicState A → EntropyMeasure
  /-- Entropy values are nonnegative in this interface. -/
  nonnegative : ∀ state : AlgebraicState A, 0 ≤ value state

/-- Finite probability model used as the commutative finite benchmark. -/
structure FiniteProbabilityModel (Ω : Type u) [Fintype Ω] where
  /-- Probability weight for each outcome. -/
  weight : Ω → ℝ
  /-- Weights are nonnegative. -/
  weight_nonnegative : ∀ ω : Ω, 0 ≤ weight ω
  /-- Weights sum to one. -/
  normalized : ∑ ω : Ω, weight ω = 1

/-- Expectation of a real random variable in a finite probability model. -/
noncomputable def finiteExpectation
    {Ω : Type u} [Fintype Ω] (model : FiniteProbabilityModel Ω)
    (X : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, model.weight ω * X ω

theorem finiteExpectation_const_one
    {Ω : Type u} [Fintype Ω] (model : FiniteProbabilityModel Ω) :
    finiteExpectation model (fun _ => (1 : ℝ)) = 1 := by
  simpa [finiteExpectation] using model.normalized

/-- Tensor/factorization data for a finite composite statistical system. -/
structure CompositeSystemRecord
    (left right composite : OrderedObservableAlgebra.{u, v}) where
  /-- Elementary tensor observable map. -/
  tensorObservable :
    left.Observable → right.Observable → composite.Observable
  /-- Left unit tensor right unit gives the composite unit. -/
  tensor_unit :
    tensorObservable left.unit right.unit = composite.unit
  /-- Product state induced by displayed subsystem states. -/
  productState :
    AlgebraicState left → AlgebraicState right → AlgebraicState composite
  /-- Product expectations factor on elementary tensor observables. -/
  product_expectation_law :
    ∀ (ρL : AlgebraicState left) (ρR : AlgebraicState right)
      (OL : left.Observable) (OR : right.Observable),
      (productState ρL ρR).expect (tensorObservable OL OR) =
        ρL.expect OL * ρR.expect OR

/-- Coarse graining with a representative map and an expectation-tolerance
certificate. -/
structure CoarseGrainingRecord
    (micro macroAlg : OrderedObservableAlgebra.{u, v}) where
  /-- Map from microscopic observables to macroscopic observables. -/
  coarseMap : micro.Observable → macroAlg.Observable
  /-- Representative microscopic observable for each macroscopic observable. -/
  representative : macroAlg.Observable → micro.Observable
  /-- Microscopic state being represented. -/
  microState : AlgebraicState micro
  /-- Macroscopic state after coarse graining. -/
  macroState : AlgebraicState macroAlg
  /-- Tolerance for expectation comparison. -/
  tolerance : ℝ
  /-- Tolerance is nonnegative. -/
  tolerance_nonnegative : 0 ≤ tolerance
  /-- Macroscopic expectations agree with representative microscopic
  expectations up to the displayed tolerance. -/
  expectation_error_bound :
    ∀ O : macroAlg.Observable,
      |microState.expect (representative O) - macroState.expect O| ≤ tolerance

/-- Finite microcanonical-family record.  Thermodynamic meaning is kept
separate from the finite counting data and enters through explicit limit
records later. -/
structure FiniteMicrocanonicalFamilyRecord
    (A : OrderedObservableAlgebra.{u, v}) where
  /-- Finite-size microcanonical state. -/
  microcanonicalState : ℕ → AlgebraicState A
  /-- Energy observable used to define the window. -/
  energyObservable : A.Observable
  /-- Energy window width or tolerance at finite size. -/
  energyWindow : ℕ → ℝ
  /-- Density of states convention at finite size. -/
  densityOfStates : ℕ → ℝ
  /-- Entropy assigned by the displayed density-of-states convention. -/
  entropy : ℕ → EntropyMeasure
  /-- Positive density of states gives the finite entropy formula. -/
  entropy_eq_log_density :
    ∀ N : ℕ, 0 < densityOfStates N →
      entropy N = Real.log (densityOfStates N)

/-- Finite canonical ensemble data. -/
structure FiniteCanonicalEnsemble
    (A : OrderedObservableAlgebra.{u, v}) where
  /-- Inverse temperature. -/
  beta : ℝ
  /-- Positive inverse temperature regime. -/
  beta_positive : 0 < beta
  /-- Partition function. -/
  partitionFunction : ℝ
  /-- The finite partition function is positive. -/
  partition_positive : 0 < partitionFunction
  /-- Gibbs state at this finite size/regulator. -/
  gibbsState : AlgebraicState A
  /-- Free energy convention. -/
  freeEnergy : ℝ
  /-- Displayed finite free-energy relation. -/
  freeEnergy_eq :
    freeEnergy = -Real.log partitionFunction / beta

/-- Static response coefficient in terms of a displayed covariance form. -/
structure StaticResponseCoefficient
    (A : OrderedObservableAlgebra.{u, v}) where
  /-- Equilibrium state. -/
  equilibriumState : AlgebraicState A
  /-- Observable coupled to the perturbation. -/
  perturbingObservable : A.Observable
  /-- Observable whose response is measured. -/
  responseObservable : A.Observable
  /-- Response coefficient. -/
  coefficient : ℝ
  /-- Covariance or correlation form used by the finite model. -/
  covarianceForm : A.Observable → A.Observable → ℝ
  /-- Coefficient is computed from the displayed covariance form. -/
  coefficient_eq_covariance :
    coefficient = covarianceForm responseObservable perturbingObservable

/-- Quantum/noncommutative response boundary using a Duhamel or Kubo-Mori form
instead of a naive equal-time covariance. -/
structure DuhamelResponseForm
    (A : OrderedObservableAlgebra.{u, v}) where
  /-- Inverse temperature. -/
  beta : ℝ
  /-- Positive inverse temperature. -/
  beta_positive : 0 < beta
  /-- Imaginary-time evolution of observables. -/
  imaginaryTimeEvolution : ℝ → A.Observable → A.Observable
  /-- Bilinear response form. -/
  form : A.Observable → A.Observable → ℝ
  /-- Integral or imported theorem boundary evaluating the response form. -/
  duhamelIntegral : A.Observable → A.Observable → ℝ
  /-- The response form is the displayed Duhamel/Kubo-Mori integral boundary. -/
  form_eq_duhamelIntegral :
    ∀ O₁ O₂ : A.Observable, form O₁ O₂ = duhamelIntegral O₁ O₂

theorem StaticResponseCoefficient.coefficient_law
    {A : OrderedObservableAlgebra.{u, v}} (χ : StaticResponseCoefficient A) :
    χ.coefficient = χ.covarianceForm χ.responseObservable χ.perturbingObservable :=
  χ.coefficient_eq_covariance

end PhysicsLogic.StatisticalMechanics
