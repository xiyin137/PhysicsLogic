import PhysicsLogic.Framework.AmplitudeOutcomeProbability
import PhysicsLogic.Framework.StateDispersionUncertainty
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Formal Logic of Kennard 1927

This module parses E. H. Kennard's *Zur Quantenmechanik einfacher
Bewegungstypen*. It separates the transformation-amplitude probability
setup, Kennard's doubled-variance precision convention, the Gaussian
equality calculation, the general positivity proof of equation (27), two
measurement interpretations, and the restricted conclusion about simple
motions with classically formed equations.

The Fourier moment identities, Gaussian width calculation, integration by
parts, and dynamical solutions remain explicit calculation hypotheses.
Means, doubled variances, the actual Gaussian factorization, and its
derivative remainder are formulas. Lean derives the cancellation, positivity,
and final product bound rather than assuming that bound as a calculation.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Kennard1927

open PhysicsLogic.Framework
open PhysicsLogic.Philosophy.ProbabilityRoles
open PhysicsLogic.Paradigm.ScaleAndRegime
open MeasureTheory
open scoped Topology

/-- Numerical normalization, not a label attached to an amplitude. -/
def NormalizedAmplitude (amplitude : Real → Complex) : Prop :=
  Integrable (fun x => Complex.normSq (amplitude x)) ∧
    (∫ x : Real, Complex.normSq (amplitude x)) = 1

/-- The first moment exists and has the selected value. -/
def AmplitudeMeanFormula
    (amplitude : Real → Complex) (mean : Real) : Prop :=
  Integrable (fun x => x * Complex.normSq (amplitude x)) ∧
    mean = ∫ x : Real, x * Complex.normSq (amplitude x)

/-- Equation (25): the square of Kennard's precision is twice the variance. -/
def AmplitudePrecisionFormula
    (amplitude : Real → Complex) (mean precision : Real) : Prop :=
  0 ≤ precision ∧
    Integrable (fun x => (x - mean) ^ 2 * Complex.normSq (amplitude x)) ∧
      precision ^ 2 =
        2 * ∫ x : Real, (x - mean) ^ 2 * Complex.normSq (amplitude x)

/-- Actual functions and selected numerical readouts for pp. 337-339. -/
structure CanonicalAmplitudePair where
  planckConstant : Real
  coordinateAmplitude : Real → Complex
  momentumAmplitude : Real → Complex
  coordinateMean : Real
  momentumMean : Real
  coordinatePrecision : Real
  momentumPrecision : Real
  referenceConstant : Complex

namespace CanonicalAmplitudePair

/-- Equation (26), with the source's positive Fourier exponent and `h`,
not `hbar`. The integrability clause excludes an undefined Bochner integral. -/
def FourierAmplitudeFormula (pair : CanonicalAmplitudePair) : Prop :=
  ∀ p : Real,
    Integrable (fun q : Real =>
      pair.coordinateAmplitude q *
        Complex.exp (((2 * Real.pi * p * q / pair.planckConstant : Real) : Complex) *
          Complex.I)) ∧
      pair.momentumAmplitude p =
        (1 / (Real.sqrt pair.planckConstant : Complex)) *
          ∫ q : Real, pair.coordinateAmplitude q *
            Complex.exp (((2 * Real.pi * p * q / pair.planckConstant : Real) : Complex) *
              Complex.I)

noncomputable def coordinateNorm (pair : CanonicalAmplitudePair) : Real :=
  ∫ q : Real, Complex.normSq (pair.coordinateAmplitude q)

noncomputable def coordinateVariance (pair : CanonicalAmplitudePair) : Real :=
  ∫ q : Real, (q - pair.coordinateMean) ^ 2 *
    Complex.normSq (pair.coordinateAmplitude q)

noncomputable def carrierWaveNumber (pair : CanonicalAmplitudePair) : Real :=
  2 * Real.pi * pair.momentumMean / pair.planckConstant

/-- The comparison amplitude on p. 339 uses the SAME `q_m`, `q_i`, and
`p_m` as the original amplitude. Its linear phase has the source's sign. -/
noncomputable def referenceGaussian
    (pair : CanonicalAmplitudePair) (q : Real) : Complex :=
  pair.referenceConstant * Complex.exp
    (((-(q - pair.coordinateMean) ^ 2 /
        (2 * pair.coordinatePrecision ^ 2) : Real) : Complex) -
      ((pair.carrierWaveNumber * q : Real) : Complex) * Complex.I)

noncomputable def factor
    (pair : CanonicalAmplitudePair) (q : Real) : Complex :=
  pair.coordinateAmplitude q / pair.referenceGaussian q

noncomputable def derivativeNorm (pair : CanonicalAmplitudePair) : Real :=
  ∫ q : Real, Complex.normSq (deriv pair.coordinateAmplitude q)

/-- The real imaginary-part form of half the source's antisymmetric current. -/
noncomputable def currentMoment (pair : CanonicalAmplitudePair) : Real :=
  ∫ q : Real,
    (star (pair.coordinateAmplitude q) * deriv pair.coordinateAmplitude q).im

noncomputable def factorCurrentDensity
    (pair : CanonicalAmplitudePair) (q : Real) : Real :=
  (star (pair.factor q) * deriv pair.factor q).im *
    Complex.normSq (pair.referenceGaussian q)

noncomputable def factorCurrent (pair : CanonicalAmplitudePair) : Real :=
  ∫ q : Real, pair.factorCurrentDensity q

noncomputable def remainderDensity
    (pair : CanonicalAmplitudePair) (q : Real) : Real :=
  Complex.normSq (deriv pair.factor q) *
    Complex.normSq (pair.referenceGaussian q)

noncomputable def remainder (pair : CanonicalAmplitudePair) : Real :=
  ∫ q : Real, pair.remainderDensity q

def FactorizationAt (pair : CanonicalAmplitudePair) : Prop :=
  ∀ q, pair.coordinateAmplitude q = pair.factor q * pair.referenceGaussian q

theorem reference_gaussian_ne_zero
    (pair : CanonicalAmplitudePair) (constant : pair.referenceConstant ≠ 0)
    (q : Real) : pair.referenceGaussian q ≠ 0 :=
  mul_ne_zero constant (Complex.exp_ne_zero _)

theorem division_by_reference_gaussian_gives_factorization
    (pair : CanonicalAmplitudePair) (constant : pair.referenceConstant ≠ 0) :
    pair.FactorizationAt := by
  intro q
  exact (div_mul_cancel₀ _ (pair.reference_gaussian_ne_zero constant q)).symm

theorem remainder_density_nonnegative (pair : CanonicalAmplitudePair) (q : Real) :
    0 ≤ pair.remainderDensity q :=
  mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

theorem remainder_nonnegative (pair : CanonicalAmplitudePair) :
    0 ≤ pair.remainder :=
  integral_nonneg pair.remainder_density_nonnegative

/-- The finite-moment and nonzero-width domain of the selected derivation.
This is not a claim that every normalized `L2` amplitude has finite moments. -/
def MomentSetup (pair : CanonicalAmplitudePair) : Prop :=
  0 < pair.planckConstant ∧
    0 < pair.coordinatePrecision ∧
      pair.referenceConstant ≠ 0 ∧
        NormalizedAmplitude pair.coordinateAmplitude ∧
          NormalizedAmplitude pair.momentumAmplitude ∧
            AmplitudeMeanFormula pair.coordinateAmplitude pair.coordinateMean ∧
              AmplitudeMeanFormula pair.momentumAmplitude pair.momentumMean ∧
                AmplitudePrecisionFormula pair.coordinateAmplitude
                  pair.coordinateMean pair.coordinatePrecision ∧
                  AmplitudePrecisionFormula pair.momentumAmplitude
                    pair.momentumMean pair.momentumPrecision

/-- Explicit analytical domain obligations for the integrations on p. 339.
They prevent totalized derivatives/integrals from standing in for calculus. -/
def FactorizationRegularity (pair : CanonicalAmplitudePair) : Prop :=
  Differentiable Real pair.coordinateAmplitude ∧
    Differentiable Real pair.factor ∧
      Integrable (fun q => Complex.normSq (deriv pair.coordinateAmplitude q)) ∧
        Integrable (fun q =>
          (star (pair.coordinateAmplitude q) * deriv pair.coordinateAmplitude q).im) ∧
          Integrable pair.factorCurrentDensity ∧
            Integrable pair.remainderDensity ∧
              Filter.Tendsto
                (fun q => (q - pair.coordinateMean) *
                  Complex.normSq (pair.coordinateAmplitude q))
                Filter.atTop (nhds 0) ∧
                Filter.Tendsto
                  (fun q => (q - pair.coordinateMean) *
                    Complex.normSq (pair.coordinateAmplitude q))
                  Filter.atBot (nhds 0)

/-- P. 338: Fourier first and second moments, in the selected positive-sign
convention. These are imported calculation outputs, not an uncertainty bound. -/
def FourierMomentIdentities (pair : CanonicalAmplitudePair) : Prop :=
  pair.momentumMean =
      -(pair.planckConstant / (2 * Real.pi)) * pair.currentMoment ∧
    pair.momentumPrecision ^ 2 + 2 * pair.momentumMean ^ 2 =
      pair.planckConstant ^ 2 / (2 * Real.pi ^ 2) * pair.derivativeNorm

/-- P. 339, before the mean-current cancellation: factorization and
integration by parts reduce the two actual derivative integrals. -/
def IntegratedFactorizationIdentities (pair : CanonicalAmplitudePair) : Prop :=
  pair.currentMoment =
      pair.factorCurrent - pair.carrierWaveNumber * pair.coordinateNorm ∧
    pair.derivativeNorm =
      1 / pair.coordinatePrecision ^ 2 * pair.coordinateNorm -
        1 / pair.coordinatePrecision ^ 4 * pair.coordinateVariance +
        pair.carrierWaveNumber ^ 2 * pair.coordinateNorm -
        2 * pair.carrierWaveNumber * pair.factorCurrent + pair.remainder

def FactorizationCalculation (pair : CanonicalAmplitudePair) : Prop :=
  pair.FactorizationRegularity ∧
    pair.FourierMomentIdentities ∧ pair.IntegratedFactorizationIdentities

def RemainderBalance (pair : CanonicalAmplitudePair) : Prop :=
  pair.momentumPrecision ^ 2 =
    pair.planckConstant ^ 2 / (2 * Real.pi ^ 2) *
      (1 / (2 * pair.coordinatePrecision ^ 2) + pair.remainder)

def GeneralFactorizationOutput (pair : CanonicalAmplitudePair) : Prop :=
  pair.FactorizationAt ∧ pair.factorCurrent = 0 ∧ pair.RemainderBalance

/-- The comparison Gaussian is matched to the selected momentum mean.
This is what cancels the phase-current term; positivity alone does not. -/
theorem matched_mean_cancels_factor_current
    (pair : CanonicalAmplitudePair) (setup : pair.MomentSetup)
    (calculation : pair.FactorizationCalculation) :
    pair.factorCurrent = 0 := by
  have normalized : pair.coordinateNorm = 1 := setup.2.2.2.1.2
  have mean := calculation.2.1.1
  rw [calculation.2.2.1, normalized] at mean
  dsimp [carrierWaveNumber] at mean
  field_simp [ne_of_gt setup.1, Real.pi_ne_zero] at mean
  nlinarith [setup.1]

theorem factorization_calculation_derives_remainder_balance
    (pair : CanonicalAmplitudePair) (setup : pair.MomentSetup)
    (calculation : pair.FactorizationCalculation) :
    pair.RemainderBalance := by
  have normalized : pair.coordinateNorm = 1 := setup.2.2.2.1.2
  have variance : pair.coordinateVariance = pair.coordinatePrecision ^ 2 / 2 := by
    have precision := setup.2.2.2.2.2.2.2.1.2.2
    change pair.coordinatePrecision ^ 2 = 2 * pair.coordinateVariance at precision
    linarith
  have current := pair.matched_mean_cancels_factor_current setup calculation
  have energy := calculation.2.2.2
  rw [normalized, variance, current] at energy
  have reduced : pair.derivativeNorm =
      1 / (2 * pair.coordinatePrecision ^ 2) +
        pair.carrierWaveNumber ^ 2 + pair.remainder := by
    rw [energy]
    field_simp [ne_of_gt setup.2.1]
    ring
  have meanTerm :
      pair.planckConstant ^ 2 / (2 * Real.pi ^ 2) *
        pair.carrierWaveNumber ^ 2 = 2 * pair.momentumMean ^ 2 := by
    dsimp [carrierWaveNumber]
    field_simp [ne_of_gt setup.1, Real.pi_ne_zero]
  have moment := calculation.2.1.2
  rw [reduced] at moment
  dsimp [RemainderBalance]
  nlinarith [meanTerm]

/-- The exact gap retains the remainder, including the factor of two from
Kennard's definition, before taking nonnegative square roots. -/
theorem remainder_balance_gives_squared_product_gap
    (pair : CanonicalAmplitudePair) (width : 0 < pair.coordinatePrecision)
    (balance : pair.RemainderBalance) :
    (pair.coordinatePrecision * pair.momentumPrecision) ^ 2 -
        (pair.planckConstant / (2 * Real.pi)) ^ 2 =
      pair.planckConstant ^ 2 / (2 * Real.pi ^ 2) *
        pair.coordinatePrecision ^ 2 * pair.remainder := by
  change pair.momentumPrecision ^ 2 = _ at balance
  rw [mul_pow, balance]
  field_simp [ne_of_gt width, Real.pi_ne_zero]
  ring

theorem remainder_balance_derives_precision_product_bound
    (pair : CanonicalAmplitudePair) (setup : pair.MomentSetup)
    (balance : pair.RemainderBalance) :
    pair.planckConstant / (2 * Real.pi) ≤
      pair.coordinatePrecision * pair.momentumPrecision := by
  have gap := pair.remainder_balance_gives_squared_product_gap setup.2.1 balance
  have positiveRemainder :
      0 ≤ pair.planckConstant ^ 2 / (2 * Real.pi ^ 2) *
        pair.coordinatePrecision ^ 2 * pair.remainder :=
    mul_nonneg (by positivity) pair.remainder_nonnegative
  have momentumNonnegative := setup.2.2.2.2.2.2.2.2.1
  exact (sq_le_sq₀ (div_nonneg (le_of_lt setup.1) (by positivity))
    (mul_nonneg (le_of_lt setup.2.1) momentumNonnegative)).mp (by linarith)

theorem factorization_calculation_derives_precision_product_bound
    (pair : CanonicalAmplitudePair) (setup : pair.MomentSetup)
    (calculation : pair.FactorizationCalculation) :
    pair.planckConstant / (2 * Real.pi) ≤
      pair.coordinatePrecision * pair.momentumPrecision :=
  pair.remainder_balance_derives_precision_product_bound setup
    (pair.factorization_calculation_derives_remainder_balance setup calculation)

/-- A positive actual derivative remainder makes the state-dispersion
bound strict. No claim about apparatus disturbance is involved. -/
theorem positive_remainder_makes_precision_product_strict
    (pair : CanonicalAmplitudePair) (setup : pair.MomentSetup)
    (balance : pair.RemainderBalance) (remainder : 0 < pair.remainder) :
    pair.planckConstant / (2 * Real.pi) <
      pair.coordinatePrecision * pair.momentumPrecision := by
  have gap := pair.remainder_balance_gives_squared_product_gap setup.2.1 balance
  have planck := setup.1
  have width := setup.2.1
  have positiveGap :
      0 < pair.planckConstant ^ 2 / (2 * Real.pi ^ 2) *
        pair.coordinatePrecision ^ 2 * pair.remainder := by positivity
  have momentumNonnegative := setup.2.2.2.2.2.2.2.2.1
  exact (sq_lt_sq₀ (div_nonneg (le_of_lt planck) (by positivity))
    (mul_nonneg (le_of_lt width) momentumNonnegative)).mp (by linarith)

/-- The unchirped Gaussian width obtained from (26). It is a separate
Gaussian calculation, not the general factorization argument. -/
def GaussianWidthCalculation (pair : CanonicalAmplitudePair) : Prop :=
  pair.momentumPrecision ^ 2 =
    pair.planckConstant ^ 2 /
      (4 * Real.pi ^ 2 * pair.coordinatePrecision ^ 2)

theorem gaussian_width_calculation_derives_minimum
    (pair : CanonicalAmplitudePair) (setup : pair.MomentSetup)
    (widthCalculation : pair.GaussianWidthCalculation) :
    pair.coordinatePrecision * pair.momentumPrecision =
      pair.planckConstant / (2 * Real.pi) := by
  have squares :
      (pair.coordinatePrecision * pair.momentumPrecision) ^ 2 =
        (pair.planckConstant / (2 * Real.pi)) ^ 2 := by
    rw [mul_pow, widthCalculation]
    field_simp [ne_of_gt setup.2.1, Real.pi_ne_zero]
    ring
  have momentumNonnegative := setup.2.2.2.2.2.2.2.2.1
  exact (sq_eq_sq₀
    (mul_nonneg (le_of_lt setup.2.1) momentumNonnegative)
    (div_nonneg (le_of_lt setup.1) (by positivity))).mp squares

end CanonicalAmplitudePair

universe
  uDescription uSystem uState uObservable uAmplitude uProbabilityCurve
  uMean uDispersion uBound uRegime uObservation uMotion

inductive KennardTheory where
  | transformationAndWaveMechanics

inductive KennardWorld where
  | selectedCanonicalQuantumSystem

/-- Typed name for Kennard's transformation and exact-observation route. -/
inductive KennardAmplitudeProbabilityDerivation where
  | transformationAndAlternativeExactObservation
deriving DecidableEq, Repr

/-- Typed name for Kennard's general nonnegative-remainder bound route. -/
inductive KennardStateDispersionDerivation where
  | generalAmplitudeFactorizationWithNonnegativeRemainder
deriving DecidableEq, Repr

structure KennardTypes where
  Description : Type uDescription
  System : Type uSystem
  State : Type uState
  Observable : Type uObservable
  Amplitude : Type uAmplitude
  ProbabilityCurve : Type uProbabilityCurve
  Mean : Type uMean
  Dispersion : Type uDispersion
  Bound : Type uBound
  Regime : Type uRegime
  Observation : Type uObservation
  Motion : Type uMotion

structure KennardFramework (T : KennardTypes) where
  selectedDescription : T.Description
  selectedSystem : T.System
  selectedState : T.State
  coordinate : T.Observable
  momentum : T.Observable
  coordinateAmplitude : T.Amplitude
  momentumAmplitude : T.Amplitude
  coordinateProbabilityCurve : T.ProbabilityCurve
  momentumProbabilityCurve : T.ProbabilityCurve
  coordinateMean : T.Mean
  momentumMean : T.Mean
  coordinatePrecision : T.Dispersion
  momentumPrecision : T.Dispersion
  canonicalLowerBound : T.Bound
  selectedRegime : T.Regime
  exactCoordinateObservation : T.Observation
  exactMomentumObservation : T.Observation
  jointLimitedObservation : T.Observation

  validity : ValidityContext T.Description T.Regime
  statePreparedAt :
    T.State → T.Description → T.System → T.Regime → Prop
  observableSelectedAt :
    T.Observable → T.Description → T.System → T.Regime → Prop
  canonicalConjugateAt :
    T.Observable → T.Observable → T.Description → T.Regime → Prop

  amplitudeRepresentsStateInObservableAt :
    T.Amplitude → T.State → T.Observable → T.Regime → Prop
  amplitudeValueAt : T.Amplitude → Real → Complex
  probabilityCurveDensityAt : T.ProbabilityCurve → Real → Real
  meanValueAt : T.Mean → Real
  precisionValueAt : T.Dispersion → Real
  boundValueAt : T.Bound → Real
  planckConstant : Real
  referenceGaussianConstant : Complex
  gaussianQuadraticPhase : Real
  probabilityCurveGeneratedByAt :
    T.ProbabilityCurve → T.Amplitude → T.Observable →
      T.State → T.Regime → Prop

  exactObservationOfAt :
    T.Observation → T.Observable → T.System → T.Regime → Prop
  exactObservationsMutuallyExclusiveAt :
    T.Observation → T.Observation → T.State → T.Regime → Prop
  probabilityCurvePredictsAlternativeExactObservationAt :
    T.ProbabilityCurve → T.Observation → T.Observable →
      T.State → T.Regime → Prop
  simultaneousLimitedObservationOfAt :
    T.Observation → T.Observable → T.Observable →
      T.System → T.Regime → Prop
  jointObservationDisturbsAt :
    T.Observation → T.System → T.Regime → Prop
  classicalErrorConceptRequiresTrueValuesAt :
    T.Observation → T.Observable → T.Observable → T.Regime → Prop
  arrangementIndependentTrueValuesHavePhysicalMeaningAt :
    T.Observable → T.Observable → T.State → T.Regime → Prop
  jointObservationPrecisionsObeyKennardBoundAt :
    T.Observation → T.Dispersion → T.Dispersion → T.Bound →
      T.Regime → Prop
  measurementErrorMergedWithStatisticalSpreadAt :
    T.Observation → T.Observable → T.Observable → T.Regime → Prop

  simpleMotionInPaper : T.Motion → Prop
  quantumEquationHasClassicalFormAt :
    T.Motion → T.Regime → Prop
  packetCenterFollowsClassicalMotionAt :
    T.Motion → T.State → T.Regime → Prop
  packetPrecisionPropagatesClassicallyAt :
    T.Motion → T.State → T.Regime → Prop
  initialCanonicalDispersionIsUnavoidableAt :
    T.Motion → T.State → T.Regime → Prop
  noncommutativeMultiplicationChangesEquationFormAt :
    T.Motion → T.Regime → Prop
  additionalQuantumDepartureExpectedAt :
    T.Motion → T.Regime → Prop
  departureNotObtainedBySimpleUncertaintyTransferAt :
    T.Motion → T.Regime → Prop

namespace KennardFramework

variable {T : KennardTypes}

/-- Select numerical data from the SAME amplitudes and readouts used by
the paper's semantic context. No independent surrogate moments are stored. -/
def canonicalAmplitudePair
    (framework : KennardFramework T) : CanonicalAmplitudePair where
  planckConstant := framework.planckConstant
  coordinateAmplitude := framework.amplitudeValueAt framework.coordinateAmplitude
  momentumAmplitude := framework.amplitudeValueAt framework.momentumAmplitude
  coordinateMean := framework.meanValueAt framework.coordinateMean
  momentumMean := framework.meanValueAt framework.momentumMean
  coordinatePrecision := framework.precisionValueAt framework.coordinatePrecision
  momentumPrecision := framework.precisionValueAt framework.momentumPrecision
  referenceConstant := framework.referenceGaussianConstant

def amplitudeNormalizedAt (framework : KennardFramework T)
    (amplitude : T.Amplitude) (_regime : T.Regime) : Prop :=
  NormalizedAmplitude (framework.amplitudeValueAt amplitude)

def amplitudesTransformationRelatedAt (framework : KennardFramework T)
    (coordinateAmplitude momentumAmplitude : T.Amplitude)
    (_coordinate _momentum : T.Observable) (_regime : T.Regime) : Prop :=
  { framework.canonicalAmplitudePair with
      coordinateAmplitude := framework.amplitudeValueAt coordinateAmplitude
      momentumAmplitude := framework.amplitudeValueAt momentumAmplitude
    }.FourierAmplitudeFormula

def meanCalculatedAt (framework : KennardFramework T)
    (mean : T.Mean) (amplitude : T.Amplitude)
    (_observable : T.Observable) (_state : T.State) (_regime : T.Regime) : Prop :=
  AmplitudeMeanFormula (framework.amplitudeValueAt amplitude)
    (framework.meanValueAt mean)

def kennardPrecisionRepresentsDoubledVarianceAt (framework : KennardFramework T)
    (precision : T.Dispersion) (mean : T.Mean) (amplitude : T.Amplitude)
    (_observable : T.Observable) (_state : T.State) (_regime : T.Regime) : Prop :=
  AmplitudePrecisionFormula (framework.amplitudeValueAt amplitude)
    (framework.meanValueAt mean) (framework.precisionValueAt precision)

def canonicalLowerBoundAt (framework : KennardFramework T)
    (bound : T.Bound) (coordinate momentum : T.Observable) (_state : T.State)
    (description : T.Description) (_system : T.System) (regime : T.Regime) : Prop :=
  framework.canonicalConjugateAt coordinate momentum description regime ∧
    0 < framework.planckConstant ∧
      framework.boundValueAt bound = framework.planckConstant / (2 * Real.pi)

def boundStrictlyPositiveAt (framework : KennardFramework T)
    (bound : T.Bound) (_regime : T.Regime) : Prop :=
  0 < framework.boundValueAt bound

def precisionProductBoundedBelowAt (framework : KennardFramework T)
    (left right : T.Dispersion) (bound : T.Bound) (_state : T.State)
    (_description : T.Description) (_system : T.System) (_regime : T.Regime) : Prop :=
  framework.boundValueAt bound ≤
    framework.precisionValueAt left * framework.precisionValueAt right

/-- An explicit Gaussian family. The coefficient is the ACTUAL quadratic
phase, not a silent identification of the conflicting printed `b` and `b²`.
Only the unambiguous zero-phase branch is used for Gaussian saturation. -/
def gaussianAmplitudeAt (framework : KennardFramework T)
    (amplitude : T.Amplitude) (_state : T.State) (_regime : T.Regime) : Prop :=
  ∀ q : Real, framework.amplitudeValueAt amplitude q =
    framework.canonicalAmplitudePair.referenceGaussian q * Complex.exp
      (((framework.gaussianQuadraticPhase *
          (q - framework.meanValueAt framework.coordinateMean) ^ 2 : Real) : Complex) *
        Complex.I)

def gaussianParametersAdmissibleAt (framework : KennardFramework T)
    (_amplitude : T.Amplitude) (_regime : T.Regime) : Prop :=
  0 < framework.precisionValueAt framework.coordinatePrecision ∧
    framework.referenceGaussianConstant ≠ 0

def gaussianPrecisionProductEqualsBoundAt (framework : KennardFramework T)
    (left right : T.Dispersion) (bound : T.Bound)
    (_state : T.State) (_regime : T.Regime) : Prop :=
  framework.precisionValueAt left * framework.precisionValueAt right =
    framework.boundValueAt bound

def generalAmplitudeFactorizationCalculatedAt (framework : KennardFramework T)
    (amplitude : T.Amplitude) (_state : T.State) (_regime : T.Regime) : Prop :=
  { framework.canonicalAmplitudePair with
      coordinateAmplitude := framework.amplitudeValueAt amplitude
    }.GeneralFactorizationOutput

def positivityRemainderNonnegativeAt (framework : KennardFramework T)
    (amplitude : T.Amplitude) (_state : T.State) (_regime : T.Regime) : Prop :=
  0 ≤ { framework.canonicalAmplitudePair with
      coordinateAmplitude := framework.amplitudeValueAt amplitude
    }.remainder

/--
Original journal pp. 326-327: the probability for an interval is
`M M* dx`; p. 340 names `M(q) M*(q)` the probability curve. This retains
the density equality before any imported integration or normalization
calculation.
-/
def ProbabilityCurveDensityFormulaAt
    (framework : KennardFramework T)
    (curve : T.ProbabilityCurve) (amplitude : T.Amplitude)
    (_observable : T.Observable) (_state : T.State) (_regime : T.Regime) :
    Prop :=
  ∀ value : Real,
    framework.probabilityCurveDensityAt curve value =
      Complex.normSq (framework.amplitudeValueAt amplitude value)

/-- A curve whose density is Kennard's square modulus is pointwise
nonnegative, without importing a normalization or integration theorem. -/
theorem probability_curve_density_formula_is_nonnegative
    (framework : KennardFramework T)
    (curve : T.ProbabilityCurve) (amplitude : T.Amplitude)
    (observable : T.Observable) (state : T.State) (regime : T.Regime)
    (formula :
      framework.ProbabilityCurveDensityFormulaAt
        curve amplitude observable state regime)
    (value : Real) :
    0 ≤ framework.probabilityCurveDensityAt curve value := by
  rw [formula value]
  exact Complex.normSq_nonneg _

def TransformationProbabilitySetup
    (framework : KennardFramework T) : Prop :=
  framework.validity.validAt
      framework.selectedDescription framework.selectedRegime ∧
    framework.statePreparedAt
        framework.selectedState framework.selectedDescription
          framework.selectedSystem framework.selectedRegime ∧
      framework.observableSelectedAt
          framework.coordinate framework.selectedDescription
            framework.selectedSystem framework.selectedRegime ∧
        framework.observableSelectedAt
            framework.momentum framework.selectedDescription
              framework.selectedSystem framework.selectedRegime ∧
          framework.canonicalConjugateAt
              framework.coordinate framework.momentum
                framework.selectedDescription framework.selectedRegime ∧
            framework.amplitudeNormalizedAt
                framework.coordinateAmplitude framework.selectedRegime ∧
              framework.amplitudeNormalizedAt
                framework.momentumAmplitude framework.selectedRegime ∧
                framework.amplitudeRepresentsStateInObservableAt
                    framework.coordinateAmplitude framework.selectedState
                      framework.coordinate framework.selectedRegime ∧
                  framework.amplitudeRepresentsStateInObservableAt
                    framework.momentumAmplitude framework.selectedState
                      framework.momentum framework.selectedRegime

def TransformationProbabilityCalculation
    (framework : KennardFramework T) : Prop :=
  framework.TransformationProbabilitySetup →
    framework.amplitudesTransformationRelatedAt
        framework.coordinateAmplitude framework.momentumAmplitude
          framework.coordinate framework.momentum framework.selectedRegime ∧
      framework.probabilityCurveGeneratedByAt
          framework.coordinateProbabilityCurve framework.coordinateAmplitude
            framework.coordinate framework.selectedState
              framework.selectedRegime ∧
        framework.ProbabilityCurveDensityFormulaAt
          framework.coordinateProbabilityCurve framework.coordinateAmplitude
            framework.coordinate framework.selectedState
              framework.selectedRegime ∧
          framework.probabilityCurveGeneratedByAt
            framework.momentumProbabilityCurve framework.momentumAmplitude
              framework.momentum framework.selectedState
                framework.selectedRegime ∧
            framework.ProbabilityCurveDensityFormulaAt
              framework.momentumProbabilityCurve framework.momentumAmplitude
                framework.momentum framework.selectedState
                  framework.selectedRegime

def EstablishedDualProbabilityDescription
    (framework : KennardFramework T) : Prop :=
  framework.TransformationProbabilitySetup ∧
    framework.amplitudesTransformationRelatedAt
        framework.coordinateAmplitude framework.momentumAmplitude
          framework.coordinate framework.momentum framework.selectedRegime ∧
      framework.probabilityCurveGeneratedByAt
          framework.coordinateProbabilityCurve framework.coordinateAmplitude
            framework.coordinate framework.selectedState
              framework.selectedRegime ∧
        framework.ProbabilityCurveDensityFormulaAt
          framework.coordinateProbabilityCurve framework.coordinateAmplitude
            framework.coordinate framework.selectedState
              framework.selectedRegime ∧
          framework.probabilityCurveGeneratedByAt
            framework.momentumProbabilityCurve framework.momentumAmplitude
              framework.momentum framework.selectedState
                framework.selectedRegime ∧
            framework.ProbabilityCurveDensityFormulaAt
              framework.momentumProbabilityCurve framework.momentumAmplitude
                framework.momentum framework.selectedState
                  framework.selectedRegime

theorem transformation_amplitudes_define_alternative_probability_curves
    (framework : KennardFramework T)
    (setup : framework.TransformationProbabilitySetup)
    (calculation : framework.TransformationProbabilityCalculation) :
    framework.EstablishedDualProbabilityDescription :=
  ⟨setup, calculation setup⟩

/-- The established dual probability description retains Kennard's displayed
square-modulus density relation for both selected representations. -/
theorem dual_probability_description_retains_density_formulas
    (framework : KennardFramework T)
    (dual : framework.EstablishedDualProbabilityDescription) :
    framework.ProbabilityCurveDensityFormulaAt
        framework.coordinateProbabilityCurve framework.coordinateAmplitude
          framework.coordinate framework.selectedState
            framework.selectedRegime ∧
      framework.ProbabilityCurveDensityFormulaAt
        framework.momentumProbabilityCurve framework.momentumAmplitude
          framework.momentum framework.selectedState
            framework.selectedRegime :=
  ⟨dual.2.2.2.1, dual.2.2.2.2.2⟩

def PrecisionLocalSetup
    (framework : KennardFramework T) : Prop :=
  framework.meanCalculatedAt
      framework.coordinateMean framework.coordinateAmplitude
        framework.coordinate framework.selectedState
          framework.selectedRegime ∧
    framework.meanCalculatedAt
        framework.momentumMean framework.momentumAmplitude
          framework.momentum framework.selectedState
            framework.selectedRegime ∧
      framework.kennardPrecisionRepresentsDoubledVarianceAt
          framework.coordinatePrecision framework.coordinateMean
            framework.coordinateAmplitude framework.coordinate
              framework.selectedState framework.selectedRegime ∧
        framework.kennardPrecisionRepresentsDoubledVarianceAt
            framework.momentumPrecision framework.momentumMean
              framework.momentumAmplitude framework.momentum
                framework.selectedState framework.selectedRegime ∧
          framework.canonicalLowerBoundAt
              framework.canonicalLowerBound framework.coordinate
                framework.momentum framework.selectedState
                  framework.selectedDescription framework.selectedSystem
                    framework.selectedRegime ∧
            framework.boundStrictlyPositiveAt
                framework.canonicalLowerBound framework.selectedRegime ∧
              0 < framework.precisionValueAt framework.coordinatePrecision ∧
                framework.referenceGaussianConstant ≠ 0

def PrecisionSetup
    (framework : KennardFramework T) : Prop :=
  framework.EstablishedDualProbabilityDescription ∧
    framework.PrecisionLocalSetup

theorem dual_probability_and_local_precision_definitions_establish_setup
    (framework : KennardFramework T)
    (dual : framework.EstablishedDualProbabilityDescription)
    (localSetup : framework.PrecisionLocalSetup) :
    framework.PrecisionSetup :=
  ⟨dual, localSetup⟩

theorem precision_setup_selects_actual_moments
    (framework : KennardFramework T) (setup : framework.PrecisionSetup) :
    framework.canonicalAmplitudePair.MomentSetup := by
  rcases setup.2 with
    ⟨coordinateMean, momentumMean, coordinatePrecision, momentumPrecision,
      canonicalBound, _positiveBound, width, constant⟩
  exact ⟨canonicalBound.2.1, width, constant,
    setup.1.1.2.2.2.2.2.1, setup.1.1.2.2.2.2.2.2.1,
    coordinateMean, momentumMean, coordinatePrecision, momentumPrecision⟩

def GaussianMinimumLocalSetup
    (framework : KennardFramework T) : Prop :=
  framework.gaussianAmplitudeAt
      framework.coordinateAmplitude framework.selectedState
        framework.selectedRegime ∧
    framework.gaussianParametersAdmissibleAt
        framework.coordinateAmplitude framework.selectedRegime ∧
      framework.gaussianQuadraticPhase = 0

def GaussianMinimumSetup
    (framework : KennardFramework T) : Prop :=
  framework.PrecisionSetup ∧
    framework.GaussianMinimumLocalSetup

theorem precision_and_local_gaussian_choice_establish_minimum_setup
    (framework : KennardFramework T)
    (precision : framework.PrecisionSetup)
    (localSetup : framework.GaussianMinimumLocalSetup) :
    framework.GaussianMinimumSetup :=
  ⟨precision, localSetup⟩

theorem gaussian_minimum_setup_uses_reference_amplitude
    (framework : KennardFramework T) (setup : framework.GaussianMinimumSetup) :
    ∀ q, framework.amplitudeValueAt framework.coordinateAmplitude q =
      framework.canonicalAmplitudePair.referenceGaussian q := by
  intro q
  have amplitude := setup.2.1 q
  rw [setup.2.2.2] at amplitude
  simpa using amplitude

def GaussianMinimumCalculation
    (framework : KennardFramework T) : Prop :=
  framework.GaussianMinimumSetup →
    framework.canonicalAmplitudePair.GaussianWidthCalculation

def EstablishedGaussianMinimum
    (framework : KennardFramework T) : Prop :=
  framework.GaussianMinimumSetup ∧
    framework.gaussianPrecisionProductEqualsBoundAt
        framework.coordinatePrecision framework.momentumPrecision
          framework.canonicalLowerBound framework.selectedState
            framework.selectedRegime ∧
      framework.precisionProductBoundedBelowAt
        framework.coordinatePrecision framework.momentumPrecision
          framework.canonicalLowerBound framework.selectedState
            framework.selectedDescription framework.selectedSystem
              framework.selectedRegime

theorem gaussian_amplitude_saturates_kennard_bound
    (framework : KennardFramework T)
    (setup : framework.GaussianMinimumSetup)
    (calculation : framework.GaussianMinimumCalculation) :
    framework.EstablishedGaussianMinimum := by
  have equality := framework.canonicalAmplitudePair.gaussian_width_calculation_derives_minimum
    (framework.precision_setup_selects_actual_moments setup.1) (calculation setup)
  have boundValue := setup.1.2.2.2.2.2.1.2.2
  have minimum :
      framework.gaussianPrecisionProductEqualsBoundAt
        framework.coordinatePrecision framework.momentumPrecision
          framework.canonicalLowerBound framework.selectedState
            framework.selectedRegime := by
    change _ = framework.boundValueAt framework.canonicalLowerBound
    rw [boundValue]
    exact equality
  exact ⟨setup, minimum, le_of_eq minimum.symm⟩

/--
The actual Fourier moment and integrated factorization identities on
pp. 338-339. The analytic inputs do NOT supply the product bound or even
the simplified remainder balance; both are deduced below.
-/
def GeneralPositivityCalculation
    (framework : KennardFramework T) : Prop :=
  framework.PrecisionSetup →
    framework.canonicalAmplitudePair.FactorizationCalculation

def EstablishedGeneralKennardInequality
    (framework : KennardFramework T) : Prop :=
  framework.PrecisionSetup ∧
    framework.generalAmplitudeFactorizationCalculatedAt
        framework.coordinateAmplitude framework.selectedState
          framework.selectedRegime ∧
      framework.positivityRemainderNonnegativeAt
          framework.coordinateAmplitude framework.selectedState
            framework.selectedRegime ∧
        framework.precisionProductBoundedBelowAt
          framework.coordinatePrecision framework.momentumPrecision
            framework.canonicalLowerBound framework.selectedState
              framework.selectedDescription framework.selectedSystem
                framework.selectedRegime

theorem positivity_calculation_establishes_general_kennard_inequality
    (framework : KennardFramework T)
    (setup : framework.PrecisionSetup)
    (calculation : framework.GeneralPositivityCalculation) :
    framework.EstablishedGeneralKennardInequality := by
  have moments := framework.precision_setup_selects_actual_moments setup
  have analytical := calculation setup
  have factorization := framework.canonicalAmplitudePair
    |>.division_by_reference_gaussian_gives_factorization moments.2.2.1
  have current := framework.canonicalAmplitudePair
    |>.matched_mean_cancels_factor_current moments analytical
  have balance := framework.canonicalAmplitudePair
    |>.factorization_calculation_derives_remainder_balance moments analytical
  have bound := framework.canonicalAmplitudePair
    |>.remainder_balance_derives_precision_product_bound moments balance
  refine ⟨setup, ⟨factorization, current, balance⟩,
    framework.canonicalAmplitudePair.remainder_nonnegative, ?_⟩
  change framework.boundValueAt framework.canonicalLowerBound ≤ _
  rw [setup.2.2.2.2.2.1.2.2]
  exact bound

def toStateDispersionUncertaintyContext
    (framework : KennardFramework T) :
    StateDispersionUncertaintyContext
      T.Description T.System T.State T.Observable
        T.Dispersion T.Bound T.Regime where
  selectedDescription := framework.selectedDescription
  selectedSystem := framework.selectedSystem
  selectedState := framework.selectedState
  selectedLeftObservable := framework.coordinate
  selectedRightObservable := framework.momentum
  selectedLeftDispersion := framework.coordinatePrecision
  selectedRightDispersion := framework.momentumPrecision
  selectedLowerBound := framework.canonicalLowerBound
  selectedRegime := framework.selectedRegime
  validity := framework.validity
  statePreparedAt := framework.statePreparedAt
  observableSelectedAt := framework.observableSelectedAt
  dispersionRepresentsStateSpreadAt :=
    fun dispersion observable state _ _ regime =>
      ∃ mean amplitude,
        framework.meanCalculatedAt mean amplitude observable state regime ∧
          framework.kennardPrecisionRepresentsDoubledVarianceAt
            dispersion mean amplitude observable state regime
  lowerBoundForPairInStateAt := framework.canonicalLowerBoundAt
  dispersionProductBoundedBelowAt :=
    framework.precisionProductBoundedBelowAt
  strictlyPositiveBoundAt := framework.boundStrictlyPositiveAt

def sharedStateDispersionModel
    (framework : KennardFramework T) :
    StateDispersionUncertaintyModel
      T.Description T.System T.State T.Observable
        T.Dispersion T.Bound T.Regime :=
  framework.toStateDispersionUncertaintyContext.selectedModel

theorem state_dispersion_uncertainty_model_retains_paper_semantics
    (framework : KennardFramework T) :
    framework.toStateDispersionUncertaintyContext
      |>.SelectedStateDispersionUncertaintySemanticsAt
        framework.sharedStateDispersionModel :=
  rfl

theorem kennard_inputs_make_shared_dispersion_route_applicable
    (framework : KennardFramework T)
    (precision : framework.PrecisionSetup)
    (calculation : framework.GeneralPositivityCalculation) :
    framework.toStateDispersionUncertaintyContext
      |>.StateDispersionUncertaintyRouteApplicableAt
        framework.sharedStateDispersionModel := by
  let context := framework.toStateDispersionUncertaintyContext
  let model := framework.sharedStateDispersionModel
  have selected :
      context.SelectedStateDispersionUncertaintySemanticsAt model :=
    framework.state_dispersion_uncertainty_model_retains_paper_semantics
  have setup :
      context.SelectedStateObservableSetupAt model :=
    ⟨precision.1.1.1, precision.1.1.2.1,
      precision.1.1.2.2.1, precision.1.1.2.2.2.1⟩
  have dispersionCalculation :
      context.DispersionReadoutCalculationAt model := by
    intro _
    exact
      ⟨⟨framework.coordinateMean, framework.coordinateAmplitude,
          precision.2.1, precision.2.2.2.1⟩,
        ⟨framework.momentumMean, framework.momentumAmplitude,
          precision.2.2.1, precision.2.2.2.2.1⟩⟩
  have lowerBoundCalculation :
      context.LowerBoundCalculationAt model := by
    intro _
    exact precision.2.2.2.2.2.1
  have productCalculation :
      context.DispersionProductCalculationAt model := by
    intro _ _ _ _
    exact (framework.positivity_calculation_establishes_general_kennard_inequality
      precision calculation).2.2.2
  exact
    context.setup_and_calculations_make_dispersion_route_applicable
      selected setup dispersionCalculation lowerBoundCalculation
        productCalculation

/--
Kennard's prepared-state precision setup and nonnegative-remainder calculation
structurally explain the selected state-dispersion product bound. The adapter
starts from the source-local route and does not consume the established shared
uncertainty endpoint.
-/
theorem
    kennard_general_inequality_realizes_structural_state_dispersion_bound_explanation
    (framework : KennardFramework T)
    (precision : framework.PrecisionSetup)
    (calculation : framework.GeneralPositivityCalculation) :
    framework.toStateDispersionUncertaintyContext
      |>.RouteStructuralStateDispersionBoundExplanationAt
        framework.sharedStateDispersionModel :=
  framework.toStateDispersionUncertaintyContext
    |>.applicable_route_realizes_structural_state_dispersion_bound_explanation
      (framework.kennard_inputs_make_shared_dispersion_route_applicable
        precision calculation)

/-!
Kennard's source relation preserves the route on journal pp. 338-339: the
prepared canonical-pair precision setup and the general amplitude
factorization whose remainder is nonnegative.
-/
def kennardStateDispersionDerivationObtains
    (framework : KennardFramework T) :
    KennardStateDispersionDerivation -> Prop
  | .generalAmplitudeFactorizationWithNonnegativeRemainder =>
      framework.PrecisionSetup ∧
        framework.GeneralPositivityCalculation

/-!
The nonnegative-remainder calculation realizes Kennard's source-sensitive
state-dispersion explanation. It consumes neither the established shared
uncertainty nor the ordinary structural explanation.
-/
theorem
    general_amplitude_factorization_realizes_source_structural_state_dispersion_bound_explanation
    (framework : KennardFramework T)
    (precision : framework.PrecisionSetup)
    (calculation : framework.GeneralPositivityCalculation) :
    framework.toStateDispersionUncertaintyContext
      |>.RouteSourceStructuralStateDispersionBoundExplanationAt
        framework.sharedStateDispersionModel
          .generalAmplitudeFactorizationWithNonnegativeRemainder
            framework.kennardStateDispersionDerivationObtains := by
  exact
    framework.toStateDispersionUncertaintyContext
      |>.source_derivation_and_applicable_route_realize_source_structural_state_dispersion_bound_explanation
        .generalAmplitudeFactorizationWithNonnegativeRemainder
          framework.kennardStateDispersionDerivationObtains
            ⟨precision, calculation⟩
              (framework.kennard_inputs_make_shared_dispersion_route_applicable
                precision calculation)

theorem
    established_general_inequality_realizes_shared_state_dispersion_uncertainty
    (framework : KennardFramework T)
    (general : framework.EstablishedGeneralKennardInequality) :
    framework.toStateDispersionUncertaintyContext
      |>.EstablishedStateDispersionUncertaintyAt
        framework.sharedStateDispersionModel := by
  rcases general with
    ⟨precision, _factorization, _nonnegative, productBound⟩
  have selected :=
    framework.state_dispersion_uncertainty_model_retains_paper_semantics
  have leftSpread :
      framework.sharedStateDispersionModel.dispersionRepresentsStateSpreadAt
        framework.sharedStateDispersionModel.leftDispersion
        framework.sharedStateDispersionModel.leftObservable
        framework.sharedStateDispersionModel.state
        framework.sharedStateDispersionModel.description
        framework.sharedStateDispersionModel.system
        framework.sharedStateDispersionModel.regime :=
    ⟨framework.coordinateMean, framework.coordinateAmplitude,
      precision.2.1, precision.2.2.2.1⟩
  have rightSpread :
      framework.sharedStateDispersionModel.dispersionRepresentsStateSpreadAt
        framework.sharedStateDispersionModel.rightDispersion
        framework.sharedStateDispersionModel.rightObservable
        framework.sharedStateDispersionModel.state
        framework.sharedStateDispersionModel.description
        framework.sharedStateDispersionModel.system
        framework.sharedStateDispersionModel.regime :=
    ⟨framework.momentumMean, framework.momentumAmplitude,
      precision.2.2.1, precision.2.2.2.2.1⟩
  exact
    ⟨selected,
      precision.1.1.1, precision.1.1.2.1,
      precision.1.1.2.2.1, precision.1.1.2.2.2.1,
      leftSpread, rightSpread, precision.2.2.2.2.2.1,
      productBound⟩

theorem kennard_general_inequality_realizes_shared_state_dispersion_uncertainty
    (framework : KennardFramework T)
    (precision : framework.PrecisionSetup)
    (calculation : framework.GeneralPositivityCalculation) :
    framework.toStateDispersionUncertaintyContext
      |>.EstablishedStateDispersionUncertaintyAt
        framework.sharedStateDispersionModel := by
  exact
    framework.established_general_inequality_realizes_shared_state_dispersion_uncertainty
      (framework
        |>.positivity_calculation_establishes_general_kennard_inequality
          precision calculation)

/--
Kennard's original journal pp. 338-339 first identifies the two precision
values and then derives equation (27) from the nonnegative remainder in the
general amplitude factorization. This adapter records only the shared direct
prepared-state dispersion conclusion after that paper-local route has been
consumed.
-/
theorem
    kennard_general_inequality_exhibits_nonvacuous_shared_state_dispersion_uncertainty
    (framework : KennardFramework T)
    (precision : framework.PrecisionSetup)
    (calculation : framework.GeneralPositivityCalculation) :
    framework.sharedStateDispersionModel
      |>.NonvacuousStateDispersionUncertaintyAt := by
  exact
    framework.toStateDispersionUncertaintyContext
      |>.established_uncertainty_exhibits_nonvacuous_state_dispersion_uncertainty
        (framework
          |>.kennard_general_inequality_realizes_shared_state_dispersion_uncertainty
            precision calculation)

def toStateDispersionUncertaintyInterpretation
    (framework : KennardFramework T) :
    StateDispersionUncertaintyInterpretation
      KennardTheory KennardWorld
      T.Description T.System T.State T.Observable
        T.Dispersion T.Bound T.Regime where
  theoryUsesStateDispersionModel := fun theory model =>
    theory = .transformationAndWaveMechanics ∧
      model = framework.sharedStateDispersionModel
  stateDispersionModelRepresentsWorld := fun model world =>
    world = .selectedCanonicalQuantumSystem ∧
      model = framework.sharedStateDispersionModel
  theoryClaim := fun _ model claim =>
    framework.toStateDispersionUncertaintyContext.SharedClaimHoldsAt
      model claim
  physicalClaim := fun _ model claim =>
    framework.toStateDispersionUncertaintyContext.SharedClaimHoldsAt
      model claim

theorem kennard_state_dispersion_model_inputs_establish_theory_model_grounding
    (framework : KennardFramework T)
    (setup :
      framework.toStateDispersionUncertaintyContext
        |>.SelectedStateObservableSetupAt
          framework.sharedStateDispersionModel) :
    framework.toStateDispersionUncertaintyContext
      |>.TheoryModelGroundingAt
        framework.toStateDispersionUncertaintyInterpretation
        .transformationAndWaveMechanics
        .selectedCanonicalQuantumSystem
        framework.sharedStateDispersionModel := by
  let context := framework.toStateDispersionUncertaintyContext
  let interpretation := framework.toStateDispersionUncertaintyInterpretation
  have theoryUse :
      interpretation.theoryUsesStateDispersionModel
        .transformationAndWaveMechanics
        framework.sharedStateDispersionModel :=
    ⟨rfl, rfl⟩
  have represents :
      interpretation.stateDispersionModelRepresentsWorld
        framework.sharedStateDispersionModel
        .selectedCanonicalQuantumSystem :=
    ⟨rfl, rfl⟩
  apply
    context.theory_model_inputs_establish_grounding
      interpretation .transformationAndWaveMechanics
        .selectedCanonicalQuantumSystem framework.sharedStateDispersionModel
  · exact
      ⟨framework.state_dispersion_uncertainty_model_retains_paper_semantics,
        setup⟩
  · exact theoryUse
  · exact represents
  · intro _claim modelClaim
    exact modelClaim
  · intro _claim modelClaim
    exact modelClaim

theorem kennard_general_inequality_establishes_grounded_shared_uncertainty
    (framework : KennardFramework T)
    (precision : framework.PrecisionSetup)
    (calculation : framework.GeneralPositivityCalculation) :
    framework.toStateDispersionUncertaintyContext
      |>.TheoryModelGroundedStateDispersionUncertaintyAt
        framework.toStateDispersionUncertaintyInterpretation
        .transformationAndWaveMechanics
        .selectedCanonicalQuantumSystem
        framework.sharedStateDispersionModel := by
  have established :=
    framework
      |>.kennard_general_inequality_realizes_shared_state_dispersion_uncertainty
        precision calculation
  have setup :
      framework.toStateDispersionUncertaintyContext
        |>.SelectedStateObservableSetupAt
          framework.sharedStateDispersionModel :=
    ⟨precision.1.1.1, precision.1.1.2.1,
      precision.1.1.2.2.1, precision.1.1.2.2.2.1⟩
  exact
    framework.toStateDispersionUncertaintyContext
      |>.established_result_and_grounding_establish_grounded_result
        framework.toStateDispersionUncertaintyInterpretation
        established
        (framework
          |>.kennard_state_dispersion_model_inputs_establish_theory_model_grounding
            setup)

theorem grounded_kennard_uncertainty_transfers_every_shared_claim
    (framework : KennardFramework T)
    (grounded :
      framework.toStateDispersionUncertaintyContext
        |>.TheoryModelGroundedStateDispersionUncertaintyAt
          framework.toStateDispersionUncertaintyInterpretation
          .transformationAndWaveMechanics
          .selectedCanonicalQuantumSystem
          framework.sharedStateDispersionModel) :
    ∀ claim,
      (framework.toStateDispersionUncertaintyContext
        |>.toTheoryModelContext
          framework.toStateDispersionUncertaintyInterpretation
        |>.theoryEntails
          (StateDispersionUncertaintyContext.theoryAt
            KennardTheory.transformationAndWaveMechanics
            framework.sharedStateDispersionModel)
          claim ()) ∧
        (framework.toStateDispersionUncertaintyContext
          |>.toTheoryModelContext
            framework.toStateDispersionUncertaintyInterpretation
          |>.trueIn
            (StateDispersionUncertaintyContext.worldAt
              KennardWorld.selectedCanonicalQuantumSystem
              framework.sharedStateDispersionModel)
            claim ()) :=
  framework.toStateDispersionUncertaintyContext
    |>.grounded_uncertainty_transfers_all_claims_to_theory_and_world
      framework.toStateDispersionUncertaintyInterpretation grounded

def AlternativeExactObservationLocalSetup
    (framework : KennardFramework T) : Prop :=
  framework.exactObservationOfAt
      framework.exactCoordinateObservation framework.coordinate
        framework.selectedSystem framework.selectedRegime ∧
    framework.exactObservationOfAt
      framework.exactMomentumObservation framework.momentum
        framework.selectedSystem framework.selectedRegime

def AlternativeExactObservationSetup
    (framework : KennardFramework T) : Prop :=
  framework.EstablishedDualProbabilityDescription ∧
    framework.AlternativeExactObservationLocalSetup

theorem dual_probability_and_local_exact_observations_establish_setup
    (framework : KennardFramework T)
    (dual : framework.EstablishedDualProbabilityDescription)
    (localSetup : framework.AlternativeExactObservationLocalSetup) :
    framework.AlternativeExactObservationSetup :=
  ⟨dual, localSetup⟩

def AlternativeExactObservationCalculation
    (framework : KennardFramework T) : Prop :=
  framework.AlternativeExactObservationSetup →
    framework.exactObservationsMutuallyExclusiveAt
        framework.exactCoordinateObservation
          framework.exactMomentumObservation framework.selectedState
            framework.selectedRegime ∧
      framework.probabilityCurvePredictsAlternativeExactObservationAt
          framework.coordinateProbabilityCurve
            framework.exactCoordinateObservation framework.coordinate
              framework.selectedState framework.selectedRegime ∧
        framework.probabilityCurvePredictsAlternativeExactObservationAt
          framework.momentumProbabilityCurve
            framework.exactMomentumObservation framework.momentum
              framework.selectedState framework.selectedRegime

def EstablishedAlternativeExactObservationInterpretation
    (framework : KennardFramework T) : Prop :=
  framework.AlternativeExactObservationSetup ∧
    framework.exactObservationsMutuallyExclusiveAt
        framework.exactCoordinateObservation
          framework.exactMomentumObservation framework.selectedState
            framework.selectedRegime ∧
      framework.probabilityCurvePredictsAlternativeExactObservationAt
          framework.coordinateProbabilityCurve
            framework.exactCoordinateObservation framework.coordinate
              framework.selectedState framework.selectedRegime ∧
        framework.probabilityCurvePredictsAlternativeExactObservationAt
          framework.momentumProbabilityCurve
            framework.exactMomentumObservation framework.momentum
              framework.selectedState framework.selectedRegime

theorem probability_curves_describe_mutually_exclusive_exact_observations
    (framework : KennardFramework T)
    (setup : framework.AlternativeExactObservationSetup)
    (calculation : framework.AlternativeExactObservationCalculation) :
    framework.EstablishedAlternativeExactObservationInterpretation :=
  ⟨setup, calculation setup⟩

/-! ## Shared amplitude-to-outcome-probability adapter -/

/--
The paper-local inputs needed to ground the coordinate-amplitude model. The
prepared state, selected representation, normalized amplitude, and exact
coordinate observation are included; generation of the probability curve and
its interpretation are not.
-/
def CoordinateAmplitudeProbabilitySetup
    (framework : KennardFramework T) : Prop :=
  framework.validity.validAt
      framework.selectedDescription framework.selectedRegime ∧
    framework.statePreparedAt
        framework.selectedState framework.selectedDescription
          framework.selectedSystem framework.selectedRegime ∧
      framework.observableSelectedAt
          framework.coordinate framework.selectedDescription
            framework.selectedSystem framework.selectedRegime ∧
        framework.exactObservationOfAt
            framework.exactCoordinateObservation framework.coordinate
              framework.selectedSystem framework.selectedRegime ∧
          framework.amplitudeRepresentsStateInObservableAt
              framework.coordinateAmplitude framework.selectedState
                framework.coordinate framework.selectedRegime ∧
            framework.amplitudeNormalizedAt
              framework.coordinateAmplitude framework.selectedRegime

/--
The exact source inputs for Kennard's amplitude-to-probability explanation.
They retain the transformation calculation and both exact-observation
selections separately from the later interpretation output.
-/
def KennardAmplitudeProbabilitySourceInputs
    (framework : KennardFramework T) : Prop :=
  framework.TransformationProbabilitySetup ∧
    framework.TransformationProbabilityCalculation ∧
      framework.exactObservationOfAt
          framework.exactCoordinateObservation framework.coordinate
            framework.selectedSystem framework.selectedRegime ∧
        framework.exactObservationOfAt
            framework.exactMomentumObservation framework.momentum
              framework.selectedSystem framework.selectedRegime ∧
          framework.AlternativeExactObservationCalculation

def kennardAmplitudeProbabilityDerivationObtains
    (framework : KennardFramework T) :
    KennardAmplitudeProbabilityDerivation -> Prop
  | .transformationAndAlternativeExactObservation =>
      framework.KennardAmplitudeProbabilitySourceInputs

theorem transformation_setup_and_exact_coordinate_observation_supply_amplitude_probability_setup
    (framework : KennardFramework T)
    (transformationSetup : framework.TransformationProbabilitySetup)
    (exactCoordinate :
      framework.exactObservationOfAt
        framework.exactCoordinateObservation framework.coordinate
          framework.selectedSystem framework.selectedRegime) :
    framework.CoordinateAmplitudeProbabilitySetup := by
  rcases transformationSetup with
    ⟨valid, prepared, coordinateSelected, _momentumSelected, _conjugate,
      coordinateNormalized, _momentumNormalized, coordinateRepresents,
      _momentumRepresents⟩
  exact
    ⟨valid, prepared, coordinateSelected, exactCoordinate,
      coordinateRepresents, coordinateNormalized⟩

theorem alternative_exact_observation_supplies_coordinate_amplitude_probability_setup
    (framework : KennardFramework T)
    (alternative : framework.EstablishedAlternativeExactObservationInterpretation) :
    framework.CoordinateAmplitudeProbabilitySetup := by
  rcases alternative with
    ⟨alternativeSetup, _exclusive, _coordinatePrediction,
      _momentumPrediction⟩
  rcases alternativeSetup with ⟨dual, exactCoordinate, _exactMomentum⟩
  rcases dual with
    ⟨transformationSetup, _transformation, _coordinateCurve,
      _coordinateFormula, _momentumCurve, _momentumFormula⟩
  exact
    framework
      |>.transformation_setup_and_exact_coordinate_observation_supply_amplitude_probability_setup
        transformationSetup exactCoordinate

def toSharedAmplitudeOutcomeProbabilityContext
    (framework : KennardFramework T) :
    AmplitudeOutcomeProbabilityContext
      T.Description T.System T.State T.Observable T.Amplitude T.Observation
        T.ProbabilityCurve T.Regime where
  selectedDescription := framework.selectedDescription
  selectedSystem := framework.selectedSystem
  selectedState := framework.selectedState
  selectedRepresentation := framework.coordinate
  selectedAmplitude := framework.coordinateAmplitude
  selectedOutcome := framework.exactCoordinateObservation
  selectedWeight := framework.coordinateProbabilityCurve
  selectedRegime := framework.selectedRegime
  validAt := framework.validity.validAt
  stateSelectedAt := framework.statePreparedAt
  representationSelectedAt := framework.observableSelectedAt
  outcomeSelectedAt := fun observation system regime =>
    framework.exactObservationOfAt
      observation framework.coordinate system regime
  amplitudeForStateAt :=
    framework.amplitudeRepresentsStateInObservableAt
  amplitudeAdmissibleAt := fun amplitude _observable regime =>
    framework.amplitudeNormalizedAt amplitude regime
  weightCalculatedFromAmplitudeAt :=
    fun probabilityCurve amplitude observation state observable regime =>
      observation = framework.exactCoordinateObservation ∧
        framework.probabilityCurveGeneratedByAt
          probabilityCurve amplitude observable state regime ∧
          framework.ProbabilityCurveDensityFormulaAt
            probabilityCurve amplitude observable state regime
  weightRepresentsOutcomeProbabilityAt :=
    fun probabilityCurve observation state description system regime =>
      description = framework.selectedDescription ∧
        system = framework.selectedSystem ∧
        framework.probabilityCurvePredictsAlternativeExactObservationAt
          probabilityCurve observation framework.coordinate state regime

def selectedAmplitudeOutcomeProbabilityModel
    (framework : KennardFramework T) :
    AmplitudeOutcomeProbabilityModel
      T.Description T.System T.State T.Observable T.Amplitude T.Observation
        T.ProbabilityCurve T.Regime :=
  framework.toSharedAmplitudeOutcomeProbabilityContext.modelAt

theorem shared_amplitude_probability_model_retains_paper_semantics
    (framework : KennardFramework T) :
    framework.toSharedAmplitudeOutcomeProbabilityContext
      |>.SelectedAmplitudeOutcomeSemanticsAt
        framework.selectedAmplitudeOutcomeProbabilityModel :=
  rfl

theorem coordinate_amplitude_probability_inputs_supply_shared_setup
    (framework : KennardFramework T)
    (paperSetup : framework.CoordinateAmplitudeProbabilitySetup) :
    framework.toSharedAmplitudeOutcomeProbabilityContext
      |>.SelectedAmplitudeOutcomeSetupAt
        framework.selectedAmplitudeOutcomeProbabilityModel := by
  rcases paperSetup with
    ⟨valid, prepared, coordinateSelected, exactCoordinate,
      coordinateRepresents, coordinateNormalized⟩
  exact
    ⟨framework.shared_amplitude_probability_model_retains_paper_semantics,
      valid, prepared, coordinateSelected, exactCoordinate,
      coordinateRepresents, coordinateNormalized⟩

theorem
    kennard_source_inputs_make_shared_amplitude_probability_route_applicable
    (framework : KennardFramework T)
    (transformationSetup : framework.TransformationProbabilitySetup)
    (transformationCalculation :
      framework.TransformationProbabilityCalculation)
    (exactCoordinate :
      framework.exactObservationOfAt
        framework.exactCoordinateObservation framework.coordinate
          framework.selectedSystem framework.selectedRegime)
    (exactMomentum :
      framework.exactObservationOfAt
        framework.exactMomentumObservation framework.momentum
          framework.selectedSystem framework.selectedRegime)
    (alternativeCalculation :
      framework.AlternativeExactObservationCalculation) :
    framework.toSharedAmplitudeOutcomeProbabilityContext
      |>.AmplitudeOutcomeProbabilityRouteApplicableAt
        framework.selectedAmplitudeOutcomeProbabilityModel := by
  let context := framework.toSharedAmplitudeOutcomeProbabilityContext
  let model := framework.selectedAmplitudeOutcomeProbabilityModel
  have dual : framework.EstablishedDualProbabilityDescription :=
    framework.transformation_amplitudes_define_alternative_probability_curves
      transformationSetup transformationCalculation
  have alternativeSetup : framework.AlternativeExactObservationSetup :=
    ⟨dual, exactCoordinate, exactMomentum⟩
  have paperSetup : framework.CoordinateAmplitudeProbabilitySetup :=
    framework
      |>.transformation_setup_and_exact_coordinate_observation_supply_amplitude_probability_setup
        transformationSetup exactCoordinate
  rcases transformationCalculation transformationSetup with
    ⟨_transformation, coordinateCurve, coordinateFormula,
      _momentumCurve, _momentumFormula⟩
  rcases alternativeCalculation alternativeSetup with
    ⟨_exclusive, coordinatePrediction, _momentumPrediction⟩
  have setup : context.SelectedAmplitudeOutcomeSetupAt model :=
    framework.coordinate_amplitude_probability_inputs_supply_shared_setup
      paperSetup
  have calculation : context.AmplitudeWeightCalculationAt model := by
    intro _
    exact ⟨rfl, coordinateCurve, coordinateFormula⟩
  have bridge : context.ProbabilityInterpretationBridgeAt model := by
    intro _ _
    exact ⟨rfl, rfl, coordinatePrediction⟩
  exact
    context.inputs_make_amplitude_probability_route_applicable
      setup calculation bridge

theorem kennard_inputs_make_shared_amplitude_probability_route_applicable
    (framework : KennardFramework T)
    (alternative :
      framework.EstablishedAlternativeExactObservationInterpretation) :
    framework.toSharedAmplitudeOutcomeProbabilityContext
      |>.AmplitudeOutcomeProbabilityRouteApplicableAt
        framework.selectedAmplitudeOutcomeProbabilityModel :=
  framework
    |>.kennard_source_inputs_make_shared_amplitude_probability_route_applicable
      alternative.1.1.1
      (fun _setup => alternative.1.1.2)
      alternative.1.2.1
      alternative.1.2.2
      (fun _setup => alternative.2)

/--
The raw transformation and exact-observation route realizes the ordinary
shared structural explanation without retaining which paper-local derivation
supplied it.
-/
theorem
    kennard_source_inputs_realize_structural_amplitude_probability_explanation
    (framework : KennardFramework T)
    (transformationSetup : framework.TransformationProbabilitySetup)
    (transformationCalculation :
      framework.TransformationProbabilityCalculation)
    (exactCoordinate :
      framework.exactObservationOfAt
        framework.exactCoordinateObservation framework.coordinate
          framework.selectedSystem framework.selectedRegime)
    (exactMomentum :
      framework.exactObservationOfAt
        framework.exactMomentumObservation framework.momentum
          framework.selectedSystem framework.selectedRegime)
    (alternativeCalculation :
      framework.AlternativeExactObservationCalculation) :
    framework.toSharedAmplitudeOutcomeProbabilityContext
      |>.DirectStructuralAmplitudeOutcomeProbabilityExplanationAt
        framework.selectedAmplitudeOutcomeProbabilityModel :=
  framework.toSharedAmplitudeOutcomeProbabilityContext
    |>.applicable_route_realizes_structural_amplitude_outcome_probability_explanation
      framework.selectedAmplitudeOutcomeProbabilityModel
      (framework
        |>.kennard_source_inputs_make_shared_amplitude_probability_route_applicable
          transformationSetup transformationCalculation exactCoordinate
            exactMomentum alternativeCalculation)

/--
Kennard's typed transformation/exact-observation derivation reconstructs the
raw shared route without storing an established amplitude-probability endpoint.
-/
theorem
    kennard_amplitude_probability_source_derivation_makes_shared_route_applicable
    (framework : KennardFramework T)
    (source :
      framework.kennardAmplitudeProbabilityDerivationObtains
        .transformationAndAlternativeExactObservation) :
    framework.toSharedAmplitudeOutcomeProbabilityContext
      |>.AmplitudeOutcomeProbabilityRouteApplicableAt
        framework.selectedAmplitudeOutcomeProbabilityModel := by
  rcases source with
    ⟨transformationSetup, transformationCalculation, exactCoordinate,
      exactMomentum, alternativeCalculation⟩
  exact
    framework.kennard_source_inputs_make_shared_amplitude_probability_route_applicable
      transformationSetup transformationCalculation exactCoordinate
        exactMomentum alternativeCalculation

/--
Journal pp. 326-328 and p. 340: the transformation rule generates the
coordinate probability curve from the selected amplitude, and the exact-
observation calculation interprets that curve as the prediction for the
alternative coordinate measurement. The typed source route realizes the
stronger source-sensitive explanation without using Born's scattering
argument.
-/
theorem
    transformation_and_alternative_exact_observation_realize_source_structural_amplitude_probability_explanation
    (framework : KennardFramework T)
    (source :
      framework.kennardAmplitudeProbabilityDerivationObtains
        .transformationAndAlternativeExactObservation) :
    framework.toSharedAmplitudeOutcomeProbabilityContext
      |>.DirectSourceStructuralAmplitudeOutcomeProbabilityExplanationAt
        framework.selectedAmplitudeOutcomeProbabilityModel
          .transformationAndAlternativeExactObservation
            framework.kennardAmplitudeProbabilityDerivationObtains :=
  framework.toSharedAmplitudeOutcomeProbabilityContext
    |>.source_derivation_and_applicable_route_realize_source_structural_amplitude_outcome_probability_explanation
      framework.selectedAmplitudeOutcomeProbabilityModel
      KennardAmplitudeProbabilityDerivation.transformationAndAlternativeExactObservation
      framework.kennardAmplitudeProbabilityDerivationObtains
      source
      (framework
        |>.kennard_amplitude_probability_source_derivation_makes_shared_route_applicable
          source)

theorem kennard_probability_curve_realizes_shared_amplitude_outcome_probability
    (framework : KennardFramework T)
    (alternative :
      framework.EstablishedAlternativeExactObservationInterpretation) :
    framework.toSharedAmplitudeOutcomeProbabilityContext
      |>.EstablishedAmplitudeOutcomeProbabilityAt
        framework.selectedAmplitudeOutcomeProbabilityModel :=
  framework.toSharedAmplitudeOutcomeProbabilityContext
    |>.applicable_route_establishes_amplitude_outcome_probability
      (framework
        |>.kennard_inputs_make_shared_amplitude_probability_route_applicable
          alternative)

/-- Kennard's selected exact-observation curve as a predictive role. -/
def coordinatePredictiveProbabilityContext
    (framework : KennardFramework T) :
    PredictiveProbabilityContext
      T.State T.Observation T.ProbabilityCurve T.Regime where
  predictiveProbability := fun state observation curve regime =>
    framework.probabilityCurvePredictsAlternativeExactObservationAt
      curve observation framework.coordinate state regime

/--
Kennard's original journal pp. 326-327 and p. 340 use the selected probability
curve to predict the alternative exact coordinate observation. The role is
predictive; no frequency or objective-chance interpretation is inferred.
-/
theorem kennard_shared_amplitude_probability_realizes_predictive_probability
    (framework : KennardFramework T)
    (alternative :
      framework.EstablishedAlternativeExactObservationInterpretation) :
    framework.coordinatePredictiveProbabilityContext
      |>.predictiveProbability
        framework.selectedState framework.exactCoordinateObservation
          framework.coordinateProbabilityCurve framework.selectedRegime := by
  apply
    framework.toSharedAmplitudeOutcomeProbabilityContext
      |>.established_amplitude_probability_with_predictive_role_realizes_predictive_probability
        framework.coordinatePredictiveProbabilityContext
        framework.selectedState
        (framework
          |>.kennard_probability_curve_realizes_shared_amplitude_outcome_probability
            alternative)
  intro assigned
  exact assigned.2.2

/--
Kennard's original journal pp. 326-327 interprets the probability amplitude
as a probability curve for exact observation, and p. 340 applies the same
curve to the selected alternative exact observation. The completed
paper-local route therefore exhibits one direct shared model where the
prepared state, coordinate amplitude, calculated curve, and outcome
interpretation all hold together.
-/
theorem
    kennard_probability_curve_exhibits_nonvacuous_shared_amplitude_outcome_probability
    (framework : KennardFramework T)
    (alternative :
      framework.EstablishedAlternativeExactObservationInterpretation) :
    framework.selectedAmplitudeOutcomeProbabilityModel
      |>.NonvacuousAmplitudeOutcomeProbabilityAt :=
  framework.toSharedAmplitudeOutcomeProbabilityContext
    |>.established_amplitude_probability_exhibits_nonvacuous_amplitude_outcome_probability
      (framework
        |>.kennard_probability_curve_realizes_shared_amplitude_outcome_probability
          alternative)

def toAmplitudeOutcomeProbabilityInterpretation
    (framework : KennardFramework T) :
    AmplitudeOutcomeProbabilityInterpretation
      KennardTheory KennardWorld
      T.Description T.System T.State T.Observable T.Amplitude T.Observation
        T.ProbabilityCurve T.Regime where
  theoryUsesAmplitudeOutcomeModel := fun theory model =>
    theory = .transformationAndWaveMechanics ∧
      model = framework.selectedAmplitudeOutcomeProbabilityModel
  amplitudeOutcomeModelRepresentsWorld := fun model world =>
    world = .selectedCanonicalQuantumSystem ∧
      model = framework.selectedAmplitudeOutcomeProbabilityModel
  theoryClaim := fun _ model claim =>
    framework.toSharedAmplitudeOutcomeProbabilityContext.ClaimHoldsAt
      model claim
  physicalClaim := fun _ model claim =>
    framework.toSharedAmplitudeOutcomeProbabilityContext.ClaimHoldsAt
      model claim

theorem kennard_amplitude_probability_model_inputs_establish_theory_model_grounding
    (framework : KennardFramework T)
    (setup : framework.CoordinateAmplitudeProbabilitySetup) :
    framework.toSharedAmplitudeOutcomeProbabilityContext
      |>.TheoryModelGroundingAt
        framework.toAmplitudeOutcomeProbabilityInterpretation
        .transformationAndWaveMechanics
        .selectedCanonicalQuantumSystem
        framework.selectedAmplitudeOutcomeProbabilityModel := by
  apply framework.toSharedAmplitudeOutcomeProbabilityContext
    |>.theory_model_inputs_establish_grounding
      framework.toAmplitudeOutcomeProbabilityInterpretation
  · exact framework.shared_amplitude_probability_model_retains_paper_semantics
  · exact
      framework.coordinate_amplitude_probability_inputs_supply_shared_setup setup
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro _ claim
    exact claim
  · intro _ claim
    exact claim

theorem kennard_probability_curve_establishes_grounded_shared_result
    (framework : KennardFramework T)
    (alternative :
      framework.EstablishedAlternativeExactObservationInterpretation) :
    framework.toSharedAmplitudeOutcomeProbabilityContext
      |>.TheoryModelGroundedAmplitudeOutcomeProbabilityAt
        framework.toAmplitudeOutcomeProbabilityInterpretation
        .transformationAndWaveMechanics
        .selectedCanonicalQuantumSystem
        framework.selectedAmplitudeOutcomeProbabilityModel :=
  framework.toSharedAmplitudeOutcomeProbabilityContext
    |>.established_and_grounding_establish_grounded_result
      (framework
        |>.kennard_probability_curve_realizes_shared_amplitude_outcome_probability
          alternative)
      (framework
        |>.kennard_amplitude_probability_model_inputs_establish_theory_model_grounding
          (framework
            |>.alternative_exact_observation_supplies_coordinate_amplitude_probability_setup
              alternative))

theorem grounded_kennard_amplitude_probability_transfers_every_shared_claim
    (framework : KennardFramework T)
    (grounded :
      framework.toSharedAmplitudeOutcomeProbabilityContext
        |>.TheoryModelGroundedAmplitudeOutcomeProbabilityAt
          framework.toAmplitudeOutcomeProbabilityInterpretation
          .transformationAndWaveMechanics
          .selectedCanonicalQuantumSystem
          framework.selectedAmplitudeOutcomeProbabilityModel) :
    forall claim,
      (framework.toSharedAmplitudeOutcomeProbabilityContext
        |>.toTheoryModelContext
          framework.toAmplitudeOutcomeProbabilityInterpretation
        |>.theoryEntails
          (AmplitudeOutcomeProbabilityContext.amplitudeOutcomeTheoryAt
            KennardTheory.transformationAndWaveMechanics
            framework.selectedAmplitudeOutcomeProbabilityModel)
          claim ()) ∧
      (framework.toSharedAmplitudeOutcomeProbabilityContext
        |>.toTheoryModelContext
          framework.toAmplitudeOutcomeProbabilityInterpretation
        |>.trueIn
          (AmplitudeOutcomeProbabilityContext.amplitudeOutcomeWorldAt
            KennardWorld.selectedCanonicalQuantumSystem
            framework.selectedAmplitudeOutcomeProbabilityModel)
          claim ()) :=
  framework.toSharedAmplitudeOutcomeProbabilityContext
    |>.grounded_amplitude_probability_transfers_all_claims grounded

def JointLimitedObservationSetup
    (framework : KennardFramework T) : Prop :=
  framework.simultaneousLimitedObservationOfAt
      framework.jointLimitedObservation framework.coordinate
        framework.momentum framework.selectedSystem framework.selectedRegime ∧
    framework.jointObservationDisturbsAt
        framework.jointLimitedObservation framework.selectedSystem
          framework.selectedRegime ∧
      framework.classicalErrorConceptRequiresTrueValuesAt
        framework.jointLimitedObservation framework.coordinate
          framework.momentum framework.selectedRegime ∧
        ¬framework.arrangementIndependentTrueValuesHavePhysicalMeaningAt
          framework.coordinate framework.momentum framework.selectedState
            framework.selectedRegime

def JointObservationInterpretationCalculation
    (framework : KennardFramework T) : Prop :=
  framework.JointLimitedObservationSetup →
    framework.precisionProductBoundedBelowAt
        framework.coordinatePrecision framework.momentumPrecision
          framework.canonicalLowerBound framework.selectedState
            framework.selectedDescription framework.selectedSystem
              framework.selectedRegime →
      framework.jointObservationPrecisionsObeyKennardBoundAt
          framework.jointLimitedObservation framework.coordinatePrecision
            framework.momentumPrecision framework.canonicalLowerBound
              framework.selectedRegime ∧
        framework.measurementErrorMergedWithStatisticalSpreadAt
          framework.jointLimitedObservation framework.coordinate
            framework.momentum framework.selectedRegime

def EstablishedJointObservationInterpretation
    (framework : KennardFramework T) : Prop :=
  framework.JointLimitedObservationSetup ∧
    framework.precisionProductBoundedBelowAt
        framework.coordinatePrecision framework.momentumPrecision
          framework.canonicalLowerBound framework.selectedState
            framework.selectedDescription framework.selectedSystem
              framework.selectedRegime ∧
      framework.jointObservationPrecisionsObeyKennardBoundAt
          framework.jointLimitedObservation framework.coordinatePrecision
            framework.momentumPrecision framework.canonicalLowerBound
              framework.selectedRegime ∧
        framework.measurementErrorMergedWithStatisticalSpreadAt
          framework.jointLimitedObservation framework.coordinate
            framework.momentum framework.selectedRegime

theorem limited_joint_observation_merges_error_with_statistical_uncertainty
    (framework : KennardFramework T)
    (general : framework.EstablishedGeneralKennardInequality)
    (setup : framework.JointLimitedObservationSetup)
    (calculation : framework.JointObservationInterpretationCalculation) :
    framework.EstablishedJointObservationInterpretation := by
  have result := calculation setup general.2.2.2
  exact ⟨setup, general.2.2.2, result.1, result.2⟩

def SimpleMotionSetup
    (framework : KennardFramework T) : Prop :=
  ∀ motion,
    framework.simpleMotionInPaper motion →
      framework.validity.validAt
        framework.selectedDescription framework.selectedRegime

def SimpleMotionCalculation
    (framework : KennardFramework T) : Prop :=
  framework.SimpleMotionSetup →
    ∀ motion,
      framework.simpleMotionInPaper motion →
        framework.quantumEquationHasClassicalFormAt
            motion framework.selectedRegime ∧
          framework.packetCenterFollowsClassicalMotionAt
              motion framework.selectedState framework.selectedRegime ∧
            framework.packetPrecisionPropagatesClassicallyAt
                motion framework.selectedState framework.selectedRegime ∧
              framework.initialCanonicalDispersionIsUnavoidableAt
                motion framework.selectedState framework.selectedRegime

def EstablishedSimpleMotionScope
    (framework : KennardFramework T) : Prop :=
  framework.SimpleMotionSetup ∧
    ∀ motion,
      framework.simpleMotionInPaper motion →
        framework.quantumEquationHasClassicalFormAt
            motion framework.selectedRegime ∧
          framework.packetCenterFollowsClassicalMotionAt
              motion framework.selectedState framework.selectedRegime ∧
            framework.packetPrecisionPropagatesClassicallyAt
                motion framework.selectedState framework.selectedRegime ∧
              framework.initialCanonicalDispersionIsUnavoidableAt
                motion framework.selectedState framework.selectedRegime

theorem simple_motion_classical_form_leaves_initial_dispersion_as_difference
    (framework : KennardFramework T)
    (setup : framework.SimpleMotionSetup)
    (calculation : framework.SimpleMotionCalculation) :
    framework.EstablishedSimpleMotionScope :=
  ⟨setup, calculation setup⟩

def NoncommutativeScopeCalculation
    (framework : KennardFramework T) : Prop :=
  ∀ motion,
    framework.noncommutativeMultiplicationChangesEquationFormAt
        motion framework.selectedRegime →
      framework.additionalQuantumDepartureExpectedAt
          motion framework.selectedRegime ∧
        framework.departureNotObtainedBySimpleUncertaintyTransferAt
          motion framework.selectedRegime

theorem changed_noncommutative_equation_form_supports_additional_departures
    (framework : KennardFramework T)
    (calculation : framework.NoncommutativeScopeCalculation)
    (motion : T.Motion)
    (changed :
      framework.noncommutativeMultiplicationChangesEquationFormAt
        motion framework.selectedRegime) :
    framework.additionalQuantumDepartureExpectedAt
        motion framework.selectedRegime ∧
      framework.departureNotObtainedBySimpleUncertaintyTransferAt
        motion framework.selectedRegime :=
  calculation motion changed

namespace Countermodels

/-!
Continuum diagnostics for the actual amplitude formulas. These normalized
coordinate-space states test density, moments, and derivative integrals.
They do not assert that the imported Fourier or integration-by-parts
identities have been proved for every state in the paper's domain.
-/

noncomputable def gaussianControlConstant : Real :=
  Real.sqrt ((Real.sqrt Real.pi)⁻¹)

noncomputable def gaussianControlReference (q : Real) : Complex :=
  (gaussianControlConstant : Complex) *
    Complex.exp (((-q ^ 2 / 2 : Real) : Complex))

noncomputable def gaussianControlPhase
    (chirp linear : Real) (q : Real) : Complex :=
  Complex.exp (((chirp * q ^ 2 + linear * q : Real) : Complex) * Complex.I)

noncomputable def gaussianControlAmplitude
    (chirp linear : Real) (q : Real) : Complex :=
  gaussianControlReference q * gaussianControlPhase chirp linear q

noncomputable def gaussianControlDensity (q : Real) : Real :=
  ProbabilityTheory.gaussianPDFReal 0 (1 / 2) q

theorem gaussian_control_density_formula (q : Real) :
    gaussianControlDensity q = (Real.sqrt Real.pi)⁻¹ * Real.exp (-q ^ 2) := by
  change (Real.sqrt (2 * Real.pi * ((1 / 2 : NNReal) : Real)))⁻¹ *
    Real.exp (-(q - 0) ^ 2 / (2 * ((1 / 2 : NNReal) : Real))) = _
  have variance : ((1 / 2 : NNReal) : Real) = 1 / 2 := by norm_num
  rw [variance, sub_zero, show (2 : Real) * (1 / 2) = 1 by norm_num, div_one,
    show 2 * Real.pi * (1 / 2) = Real.pi by ring]

theorem gaussian_control_reference_ne_zero (q : Real) :
    gaussianControlReference q ≠ 0 := by
  apply mul_ne_zero
  · exact_mod_cast (ne_of_gt (by
      dsimp [gaussianControlConstant]
      positivity : 0 < gaussianControlConstant))
  · exact Complex.exp_ne_zero _

theorem gaussian_control_reference_density (q : Real) :
    Complex.normSq (gaussianControlReference q) = gaussianControlDensity q := by
  rw [gaussianControlReference, Complex.normSq_mul, Complex.normSq_ofReal]
  have constant : gaussianControlConstant * gaussianControlConstant =
      (Real.sqrt Real.pi)⁻¹ :=
    Real.mul_self_sqrt (by positivity)
  rw [constant, Complex.normSq_eq_norm_sq, Complex.norm_exp, Complex.ofReal_re,
    ← Real.exp_nat_mul, gaussian_control_density_formula]
  congr 2
  norm_num
  ring

theorem gaussian_control_phase_has_unit_density
    (chirp linear q : Real) :
    Complex.normSq (gaussianControlPhase chirp linear q) = 1 := by
  rw [Complex.normSq_eq_norm_sq]
  change ‖Complex.exp (((chirp * q ^ 2 + linear * q : Real) : Complex) * Complex.I)‖ ^ 2 = 1
  rw [Complex.norm_exp_ofReal_mul_I]
  norm_num

theorem gaussian_control_density_is_phase_independent
    (chirp linear q : Real) :
    Complex.normSq (gaussianControlAmplitude chirp linear q) =
      gaussianControlDensity q := by
  rw [gaussianControlAmplitude, Complex.normSq_mul,
    gaussian_control_reference_density, gaussian_control_phase_has_unit_density, mul_one]

theorem gaussian_control_is_normalized (chirp linear : Real) :
    NormalizedAmplitude (gaussianControlAmplitude chirp linear) := by
  simp_rw [NormalizedAmplitude, gaussian_control_density_is_phase_independent]
  exact ⟨ProbabilityTheory.integrable_gaussianPDFReal 0 (1 / 2),
    ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 (by norm_num)⟩

theorem gaussian_control_density_first_moment :
    (∫ q : Real, q * gaussianControlDensity q) = 0 := by
  have mean := ProbabilityTheory.integral_id_gaussianReal (μ := 0) (v := 1 / 2)
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul (by norm_num)] at mean
  simpa [gaussianControlDensity, smul_eq_mul, mul_comm] using mean

theorem gaussian_control_density_second_moment :
    (∫ q : Real, q ^ 2 * gaussianControlDensity q) = 1 / 2 := by
  have variance := ProbabilityTheory.variance_fun_id_gaussianReal (μ := 0) (v := 1 / 2)
  rw [ProbabilityTheory.variance_eq_integral (by fun_prop)] at variance
  simp only [ProbabilityTheory.integral_id_gaussianReal, sub_zero] at variance
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul (by norm_num)] at variance
  simpa [gaussianControlDensity, smul_eq_mul, mul_comm] using variance

theorem gaussian_control_first_moment_integrable :
    Integrable (fun q : Real => q * gaussianControlDensity q) := by
  have gaussian := (integrable_mul_exp_neg_mul_sq (b := 1) (by norm_num)).const_mul
    (Real.sqrt Real.pi)⁻¹
  convert gaussian using 1
  ext q
  rw [gaussian_control_density_formula]
  simp only [neg_one_mul]
  ring

theorem gaussian_control_second_moment_integrable :
    Integrable (fun q : Real => q ^ 2 * gaussianControlDensity q) := by
  have gaussian := (integrable_rpow_mul_exp_neg_mul_sq (b := 1) (s := 2)
    (by norm_num) (by norm_num)).const_mul (Real.sqrt Real.pi)⁻¹
  convert gaussian using 1
  ext q
  rw [gaussian_control_density_formula]
  simp only [Real.rpow_two, neg_one_mul]
  ring

theorem gaussian_control_reference_derivative (q : Real) :
    HasDerivAt gaussianControlReference
      (-(q : Complex) * gaussianControlReference q) q := by
  have derivative := (((hasDerivAt_id q).pow 2).neg.div_const 2).ofReal_comp.cexp.const_mul
    (gaussianControlConstant : Complex)
  convert derivative using 1
  simp [gaussianControlReference]
  ring

theorem gaussian_control_phase_derivative (chirp linear q : Real) :
    HasDerivAt (gaussianControlPhase chirp linear)
      (((2 * chirp * q + linear : Real) : Complex) * Complex.I *
        gaussianControlPhase chirp linear q) q := by
  have derivative := ((((hasDerivAt_id q).pow 2).const_mul chirp).add
    ((hasDerivAt_id q).const_mul linear)).ofReal_comp.mul_const Complex.I |>.cexp
  convert derivative using 1
  simp [gaussianControlPhase]
  ring

theorem gaussian_control_amplitude_derivative (chirp linear q : Real) :
    deriv (gaussianControlAmplitude chirp linear) q =
      (-(q : Complex) + ((2 * chirp * q + linear : Real) : Complex) * Complex.I) *
        gaussianControlAmplitude chirp linear q := by
  have derivative := (gaussian_control_reference_derivative q).mul
    (gaussian_control_phase_derivative chirp linear q)
  change deriv (gaussianControlReference * gaussianControlPhase chirp linear) q = _
  rw [derivative.deriv]
  dsimp [gaussianControlAmplitude]
  ring

theorem gaussian_control_derivative_density (chirp linear q : Real) :
    Complex.normSq (deriv (gaussianControlAmplitude chirp linear) q) =
      ((1 + 4 * chirp ^ 2) * q ^ 2 + 4 * chirp * linear * q + linear ^ 2) *
        gaussianControlDensity q := by
  rw [gaussian_control_amplitude_derivative, Complex.normSq_mul,
    gaussian_control_density_is_phase_independent]
  congr 1
  simp only [Complex.normSq_apply, Complex.add_re, Complex.neg_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.add_im,
    Complex.neg_im, Complex.mul_im, mul_zero, sub_zero, mul_one, zero_add,
    add_zero, neg_zero]
  ring

theorem gaussian_control_current_density (chirp linear q : Real) :
    (star (gaussianControlAmplitude chirp linear q) *
      deriv (gaussianControlAmplitude chirp linear) q).im =
      (2 * chirp * q + linear) * gaussianControlDensity q := by
  rw [gaussian_control_amplitude_derivative]
  have reorder :
      star (gaussianControlAmplitude chirp linear q) *
        ((-(q : Complex) + ((2 * chirp * q + linear : Real) : Complex) * Complex.I) *
          gaussianControlAmplitude chirp linear q) =
        (-(q : Complex) + ((2 * chirp * q + linear : Real) : Complex) * Complex.I) *
          (star (gaussianControlAmplitude chirp linear q) *
            gaussianControlAmplitude chirp linear q) := by ring
  rw [reorder, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
  simp [gaussian_control_density_is_phase_independent]

noncomputable def gaussianControlDerivativeEnergy (chirp linear : Real) : Real :=
  ∫ q : Real, Complex.normSq (deriv (gaussianControlAmplitude chirp linear) q)

noncomputable def gaussianControlCurrent (chirp linear : Real) : Real :=
  ∫ q : Real, (star (gaussianControlAmplitude chirp linear q) *
    deriv (gaussianControlAmplitude chirp linear) q).im

theorem gaussian_control_current (chirp linear : Real) :
    gaussianControlCurrent chirp linear = linear := by
  have expanded (q : Real) :
      (2 * chirp * q + linear) * gaussianControlDensity q =
        (2 * chirp) * (q * gaussianControlDensity q) + linear * gaussianControlDensity q := by
    ring
  simp_rw [gaussianControlCurrent, gaussian_control_current_density, expanded]
  have constantIntegrable : Integrable (fun q => linear * gaussianControlDensity q) :=
    (ProbabilityTheory.integrable_gaussianPDFReal 0 (1 / 2)).const_mul linear
  rw [integral_add (gaussian_control_first_moment_integrable.const_mul (2 * chirp))
    constantIntegrable,
    integral_const_mul (2 * chirp) (fun q => q * gaussianControlDensity q),
    integral_const_mul linear gaussianControlDensity, gaussian_control_density_first_moment]
  have normalized : (∫ q : Real, gaussianControlDensity q) = 1 :=
    ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 (by norm_num)
  rw [normalized]
  ring

theorem gaussian_control_derivative_energy (chirp linear : Real) :
    gaussianControlDerivativeEnergy chirp linear = (1 + 4 * chirp ^ 2) / 2 + linear ^ 2 := by
  have expanded (q : Real) :
      ((1 + 4 * chirp ^ 2) * q ^ 2 + 4 * chirp * linear * q + linear ^ 2) *
          gaussianControlDensity q =
        (1 + 4 * chirp ^ 2) * (q ^ 2 * gaussianControlDensity q) +
          (4 * chirp * linear) * (q * gaussianControlDensity q) +
          linear ^ 2 * gaussianControlDensity q := by ring
  simp_rw [gaussianControlDerivativeEnergy, gaussian_control_derivative_density, expanded]
  have constantIntegrable : Integrable (fun q => linear ^ 2 * gaussianControlDensity q) :=
    (ProbabilityTheory.integrable_gaussianPDFReal 0 (1 / 2)).const_mul (linear ^ 2)
  have sumIntegrable : Integrable (fun q =>
      (1 + 4 * chirp ^ 2) * (q ^ 2 * gaussianControlDensity q) +
        (4 * chirp * linear) * (q * gaussianControlDensity q)) :=
    (gaussian_control_second_moment_integrable.const_mul (1 + 4 * chirp ^ 2)).add
      (gaussian_control_first_moment_integrable.const_mul (4 * chirp * linear))
  rw [integral_add sumIntegrable constantIntegrable,
    integral_add (gaussian_control_second_moment_integrable.const_mul (1 + 4 * chirp ^ 2))
      (gaussian_control_first_moment_integrable.const_mul (4 * chirp * linear)),
    integral_const_mul (1 + 4 * chirp ^ 2) (fun q => q ^ 2 * gaussianControlDensity q),
    integral_const_mul (4 * chirp * linear) (fun q => q * gaussianControlDensity q),
    integral_const_mul (linear ^ 2) gaussianControlDensity,
    gaussian_control_density_second_moment, gaussian_control_density_first_moment]
  have normalized : (∫ q : Real, gaussianControlDensity q) = 1 :=
    ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 (by norm_num)
  rw [normalized]
  ring

theorem gaussian_control_quotient_is_phase (chirp linear : Real) :
    (fun q => gaussianControlAmplitude chirp linear q / gaussianControlReference q) =
      gaussianControlPhase chirp linear := by
  funext q
  dsimp [gaussianControlAmplitude]
  exact mul_div_cancel_left₀ _ (gaussian_control_reference_ne_zero q)

noncomputable def gaussianControlRemainder (chirp : Real) : Real :=
  ∫ q : Real, Complex.normSq
    (deriv (fun x => gaussianControlAmplitude chirp 0 x / gaussianControlReference x) q) *
      Complex.normSq (gaussianControlReference q)

theorem gaussian_control_remainder (chirp : Real) :
    gaussianControlRemainder chirp = 2 * chirp ^ 2 := by
  unfold gaussianControlRemainder
  rw [gaussian_control_quotient_is_phase]
  have density (q : Real) :
      Complex.normSq (deriv (gaussianControlPhase chirp 0) q) *
          Complex.normSq (gaussianControlReference q) =
        (4 * chirp ^ 2) * (q ^ 2 * gaussianControlDensity q) := by
    rw [(gaussian_control_phase_derivative chirp 0 q).deriv,
      Complex.normSq_mul, gaussian_control_phase_has_unit_density,
      gaussian_control_reference_density]
    simp [Complex.normSq_apply]
    ring
  simp_rw [density]
  rw [integral_const_mul (4 * chirp ^ 2) (fun q => q ^ 2 * gaussianControlDensity q),
    gaussian_control_density_second_moment]
  ring

noncomputable def gaussianControlFactorCurrent (chirp linear : Real) : Real :=
  ∫ q : Real,
    (star (gaussianControlAmplitude chirp linear q / gaussianControlReference q) *
      deriv (fun x => gaussianControlAmplitude chirp linear x / gaussianControlReference x) q).im *
        Complex.normSq (gaussianControlReference q)

theorem gaussian_control_factor_current (chirp linear : Real) :
    gaussianControlFactorCurrent chirp linear = linear := by
  unfold gaussianControlFactorCurrent
  have quotient := gaussian_control_quotient_is_phase chirp linear
  have quotientAt (q : Real) := congrFun quotient q
  simp_rw [quotientAt]
  have density (q : Real) :
      (star (gaussianControlPhase chirp linear q) *
        deriv (gaussianControlPhase chirp linear) q).im *
          Complex.normSq (gaussianControlReference q) =
        (2 * chirp * q + linear) * gaussianControlDensity q := by
    rw [(gaussian_control_phase_derivative chirp linear q).deriv]
    have reorder :
        star (gaussianControlPhase chirp linear q) *
          (((2 * chirp * q + linear : Real) : Complex) * Complex.I *
            gaussianControlPhase chirp linear q) =
          (((2 * chirp * q + linear : Real) : Complex) * Complex.I) *
            (star (gaussianControlPhase chirp linear q) *
              gaussianControlPhase chirp linear q) := by ring
    rw [reorder, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      gaussian_control_phase_has_unit_density, gaussian_control_reference_density]
    simp
  simp_rw [density]
  have current := gaussian_control_current chirp linear
  simpa only [gaussianControlCurrent, gaussian_control_current_density] using current

/-- With `h=2*pi`, Kennard's positive Fourier kernel sends a linear phase
`c*q` to mean momentum `-c`, conditional on the source moment identity. -/
theorem linear_phase_has_negative_source_fourier_mean
    (chirp linear momentumMean : Real)
    (fourierMean : momentumMean =
      -(2 * Real.pi / (2 * Real.pi)) * gaussianControlCurrent chirp linear) :
    momentumMean = -linear := by
  simpa [gaussian_control_current, Real.pi_ne_zero] using fourierMean

theorem gaussian_factorization_with_wrong_reference_mean_does_not_cancel_current :
    (NormalizedAmplitude (gaussianControlAmplitude 0 1) ∧
      ∀ q, gaussianControlAmplitude 0 1 q =
        (gaussianControlAmplitude 0 1 q / gaussianControlReference q) *
          gaussianControlReference q) ∧
      ¬gaussianControlFactorCurrent 0 1 = 0 := by
  refine ⟨⟨gaussian_control_is_normalized 0 1, ?_⟩, ?_⟩
  · intro q
    exact (div_mul_cancel₀ _ (gaussian_control_reference_ne_zero q)).symm
  · norm_num [gaussian_control_factor_current]

theorem same_coordinate_density_does_not_fix_momentum_current :
    (NormalizedAmplitude (gaussianControlAmplitude 0 0) ∧
      NormalizedAmplitude (gaussianControlAmplitude 0 1) ∧
      ∀ q, Complex.normSq (gaussianControlAmplitude 0 0 q) =
        Complex.normSq (gaussianControlAmplitude 0 1 q)) ∧
      ¬gaussianControlCurrent 0 0 = gaussianControlCurrent 0 1 := by
  refine ⟨⟨gaussian_control_is_normalized 0 0, gaussian_control_is_normalized 0 1, ?_⟩, ?_⟩
  · intro q
    rw [gaussian_control_density_is_phase_independent,
      gaussian_control_density_is_phase_independent]
  · norm_num [gaussian_control_current]

theorem gaussian_coordinate_density_does_not_fix_derivative_energy :
    (NormalizedAmplitude (gaussianControlAmplitude 0 0) ∧
      NormalizedAmplitude (gaussianControlAmplitude 1 0) ∧
      ∀ q, Complex.normSq (gaussianControlAmplitude 0 0 q) =
        Complex.normSq (gaussianControlAmplitude 1 0 q)) ∧
      ¬gaussianControlDerivativeEnergy 0 0 = gaussianControlDerivativeEnergy 1 0 := by
  refine ⟨⟨gaussian_control_is_normalized 0 0, gaussian_control_is_normalized 1 0, ?_⟩, ?_⟩
  · intro q
    rw [gaussian_control_density_is_phase_independent,
      gaussian_control_density_is_phase_independent]
  · norm_num [gaussian_control_derivative_energy]

theorem normalized_gaussian_density_does_not_force_zero_remainder :
    NormalizedAmplitude (gaussianControlAmplitude 1 0) ∧
      ¬gaussianControlRemainder 1 = 0 := by
  exact ⟨gaussian_control_is_normalized 1 0, by norm_num [gaussian_control_remainder]⟩

theorem kennard_precision_is_not_the_variance_or_rms :
    (AmplitudeMeanFormula (gaussianControlAmplitude 0 0) 0 ∧
      AmplitudePrecisionFormula (gaussianControlAmplitude 0 0) 0 1) ∧
      ¬(1 : Real) ^ 2 =
        ∫ q : Real, q ^ 2 * Complex.normSq (gaussianControlAmplitude 0 0 q) := by
  simp_rw [AmplitudeMeanFormula, AmplitudePrecisionFormula,
    gaussian_control_density_is_phase_independent, sub_zero]
  refine ⟨⟨⟨gaussian_control_first_moment_integrable,
    gaussian_control_density_first_moment.symm⟩, ?_⟩, ?_⟩
  · exact ⟨by norm_num, gaussian_control_second_moment_integrable,
      by rw [gaussian_control_density_second_moment]; norm_num⟩
  · rw [gaussian_control_density_second_moment]
    norm_num

/-- A literal reading of printed phase `b² q²` with `b=2` cannot at the
same time give the printed correction proportional to `b²`. This is a
diagnostic of that reading, not an attributed historical erratum. -/
theorem literal_printed_phase_square_does_not_give_printed_width_correction :
    (NormalizedAmplitude (gaussianControlAmplitude ((2 : Real) ^ 2) 0) ∧
      gaussianControlCurrent ((2 : Real) ^ 2) 0 = 0) ∧
      ¬2 * gaussianControlDerivativeEnergy ((2 : Real) ^ 2) 0 =
        1 + 4 * (2 : Real) ^ 2 := by
  refine ⟨⟨gaussian_control_is_normalized _ _, by rw [gaussian_control_current]⟩, ?_⟩
  norm_num [gaussian_control_derivative_energy]
  change ¬(65 : Real) = 17
  norm_num

structure ReducedKennardPrecisionReadout where
  coordinatePrecisionUnits : Nat
  momentumPrecisionUnits : Nat
  canonicalBoundUnits : Nat
  generalAmplitudeCases : Nat
  factorizedAmplitudeCases : Nat
  nonnegativeRemainderCases : Nat

def ReducedKennardPrecisionReadout.GaussianSaturatesBound
    (readout : ReducedKennardPrecisionReadout) : Prop :=
  0 < readout.coordinatePrecisionUnits ∧
    0 < readout.momentumPrecisionUnits ∧
      readout.coordinatePrecisionUnits * readout.momentumPrecisionUnits =
        readout.canonicalBoundUnits

def ReducedKennardPrecisionReadout.GeneralInequalityEstablished
    (readout : ReducedKennardPrecisionReadout) : Prop :=
  0 < readout.generalAmplitudeCases ∧
    readout.generalAmplitudeCases ≤ readout.factorizedAmplitudeCases ∧
      readout.generalAmplitudeCases ≤ readout.nonnegativeRemainderCases

def gaussianWithoutGeneralFactorization : ReducedKennardPrecisionReadout where
  coordinatePrecisionUnits := 1
  momentumPrecisionUnits := 1
  canonicalBoundUnits := 1
  generalAmplitudeCases := 2
  factorizedAmplitudeCases := 1
  nonnegativeRemainderCases := 1

theorem gaussian_equality_does_not_establish_general_inequality :
    gaussianWithoutGeneralFactorization.GaussianSaturatesBound ∧
      ¬gaussianWithoutGeneralFactorization.GeneralInequalityEstablished := by
  simp [ReducedKennardPrecisionReadout.GaussianSaturatesBound,
    ReducedKennardPrecisionReadout.GeneralInequalityEstablished,
    gaussianWithoutGeneralFactorization]

structure ReducedDualObservationReadout where
  coordinateCurveSamples : Nat
  momentumCurveSamples : Nat
  exactCoordinateObservations : Nat
  exactMomentumObservations : Nat
  jointExactObservations : Nat

def ReducedDualObservationReadout.HasDualProbabilityCurves
    (readout : ReducedDualObservationReadout) : Prop :=
  0 < readout.coordinateCurveSamples ∧
    0 < readout.momentumCurveSamples

def ReducedDualObservationReadout.HasAlternativeExactObservations
    (readout : ReducedDualObservationReadout) : Prop :=
  0 < readout.exactCoordinateObservations ∧
    0 < readout.exactMomentumObservations

def ReducedDualObservationReadout.HasJointExactObservation
    (readout : ReducedDualObservationReadout) : Prop :=
  0 < readout.jointExactObservations

def alternativeButNotJointExactObservations :
    ReducedDualObservationReadout where
  coordinateCurveSamples := 1
  momentumCurveSamples := 1
  exactCoordinateObservations := 1
  exactMomentumObservations := 1
  jointExactObservations := 0

theorem dual_probability_curves_do_not_make_exact_observations_joint :
    alternativeButNotJointExactObservations.HasDualProbabilityCurves ∧
      alternativeButNotJointExactObservations.HasAlternativeExactObservations ∧
      ¬alternativeButNotJointExactObservations.HasJointExactObservation := by
  simp [ReducedDualObservationReadout.HasDualProbabilityCurves,
    ReducedDualObservationReadout.HasAlternativeExactObservations,
    ReducedDualObservationReadout.HasJointExactObservation,
    alternativeButNotJointExactObservations]

structure ReducedProbabilityCurveReadout where
  representedSamples : Nat
  amplitudeRealPart : Int
  amplitudeImaginaryPart : Int
  probabilityDensityValue : Int

def ReducedProbabilityCurveReadout.HasGeneratedCurveData
    (readout : ReducedProbabilityCurveReadout) : Prop :=
  0 < readout.representedSamples ∧
    0 ≤ readout.probabilityDensityValue

def ReducedProbabilityCurveReadout.RetainsSquareModulusDensity
    (readout : ReducedProbabilityCurveReadout) : Prop :=
  readout.probabilityDensityValue =
    readout.amplitudeRealPart ^ 2 + readout.amplitudeImaginaryPart ^ 2

def wrongSquareModulusDensity : ReducedProbabilityCurveReadout where
  representedSamples := 1
  amplitudeRealPart := 0
  amplitudeImaginaryPart := 0
  probabilityDensityValue := 1

/-- Naming a generated probability curve does not supply Kennard's
square-modulus density formula. -/
theorem named_probability_curve_generation_does_not_supply_density_formula :
    wrongSquareModulusDensity.HasGeneratedCurveData ∧
      ¬wrongSquareModulusDensity.RetainsSquareModulusDensity := by
  norm_num [ReducedProbabilityCurveReadout.HasGeneratedCurveData,
    ReducedProbabilityCurveReadout.RetainsSquareModulusDensity,
    wrongSquareModulusDensity]

structure ReducedMeasurementDisturbanceReadout where
  coordinatePrecisionUnits : Nat
  momentumPrecisionUnits : Nat
  canonicalBoundUnits : Nat
  jointObservationTrials : Nat
  disturbanceEvents : Nat

def ReducedMeasurementDisturbanceReadout.HasStateDispersionBound
    (readout : ReducedMeasurementDisturbanceReadout) : Prop :=
  0 < readout.canonicalBoundUnits ∧
    readout.canonicalBoundUnits ≤
      readout.coordinatePrecisionUnits * readout.momentumPrecisionUnits

def ReducedMeasurementDisturbanceReadout.HasObservedDisturbance
    (readout : ReducedMeasurementDisturbanceReadout) : Prop :=
  0 < readout.jointObservationTrials ∧
    0 < readout.disturbanceEvents

def dispersionWithoutDisturbanceAnalysis :
    ReducedMeasurementDisturbanceReadout where
  coordinatePrecisionUnits := 1
  momentumPrecisionUnits := 1
  canonicalBoundUnits := 1
  jointObservationTrials := 1
  disturbanceEvents := 0

theorem a_state_dispersion_formula_does_not_supply_measurement_disturbance :
    dispersionWithoutDisturbanceAnalysis.HasStateDispersionBound ∧
      ¬dispersionWithoutDisturbanceAnalysis.HasObservedDisturbance := by
  simp [ReducedMeasurementDisturbanceReadout.HasStateDispersionBound,
    ReducedMeasurementDisturbanceReadout.HasObservedDisturbance,
    dispersionWithoutDisturbanceAnalysis]

structure ReducedPacketMotionReadout where
  classicalCenterDisplacementUnits : Int
  quantumCenterDisplacementUnits : Int
  initialCoordinatePrecisionUnits : Nat
  initialMomentumPrecisionUnits : Nat

def ReducedPacketMotionReadout.CenterFollowsClassicalMotion
    (readout : ReducedPacketMotionReadout) : Prop :=
  readout.quantumCenterDisplacementUnits =
    readout.classicalCenterDisplacementUnits

def ReducedPacketMotionReadout.HasInitialCanonicalDispersion
    (readout : ReducedPacketMotionReadout) : Prop :=
  0 < readout.initialCoordinatePrecisionUnits ∧
    0 < readout.initialMomentumPrecisionUnits

def classicalCenterWithQuantumSpread : ReducedPacketMotionReadout where
  classicalCenterDisplacementUnits := 1
  quantumCenterDisplacementUnits := 1
  initialCoordinatePrecisionUnits := 1
  initialMomentumPrecisionUnits := 1

theorem classical_packet_center_motion_does_not_remove_initial_dispersion :
    classicalCenterWithQuantumSpread.CenterFollowsClassicalMotion ∧
      classicalCenterWithQuantumSpread.HasInitialCanonicalDispersion := by
  norm_num [ReducedPacketMotionReadout.CenterFollowsClassicalMotion,
    ReducedPacketMotionReadout.HasInitialCanonicalDispersion,
    classicalCenterWithQuantumSpread]

end Countermodels

end KennardFramework

end PhysicsLogic.Papers.Kennard1927
