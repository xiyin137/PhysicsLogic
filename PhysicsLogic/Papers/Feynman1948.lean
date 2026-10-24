import PhysicsLogic.Framework.ActionPhaseComposition
import PhysicsLogic.Paradigm.ClassicalQuantum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Feynman 1948

This module parses R. P. Feynman's *Space-Time Approach to Non-Relativistic
Quantum Mechanics*. The two path postulates remain explicit physical inputs.
Equations (3)-(5), (9)-(12), and the selected short-time equations
(18), (22)-(30) have paper-local value-level readouts. The remaining
time-sliced integration, stationary phase, Gaussian oscillator elimination,
and operator calculations stay named proposition-valued hypotheses consumed
by checked deductions.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Feynman1948

open PhysicsLogic.Framework
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ClassicalQuantum
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uSystem uState uMeasurement uOutcome uConfiguration uPath uPathRegion
  uPartition uLagrangian uAction uContribution uAmplitude uProbability
  uWaveFunction uEquation uFunctional uTransitionElement uOperator
  uOscillator uInfluenceFunctional uDensityMatrix

inductive Regime where
  | coherentAlternatives
  | measuredAlternatives
  | finiteTimePathSum
  | waveFunctionFactorization
  | shortTimeQuadraticVelocity
  | smallPlanckApproximation
  | classicalLimit
  | transitionElements
  | nonlocalAction
  | oscillatorElimination
  | statisticalMechanics
  | formalExtensions
deriving DecidableEq, Repr

inductive Theory where
  | nonrelativisticSpaceTimeQuantumMechanics
deriving DecidableEq, Repr

inductive World where
  | selectedNonrelativisticProcess
deriving DecidableEq, Repr

/--
The primed and unprimed integration variables in the statistical density
matrix are distinct roles even though a diagonal matrix element may evaluate
them on the same path.
-/
inductive DensityHistoryRole where
  | unprimed
  | primed
deriving DecidableEq, Repr

/-- The two expression roles on the spin-replacement side of the paper. -/
inductive SpinInteractionRole where
  | vectorPotential
  | pauliMatrixReplacement
deriving DecidableEq, Repr

/-- The two Lagrangian roles in the formal relativistic construction. -/
inductive RelativisticLagrangianRole where
  | kleinGordon
  | diracModified
deriving DecidableEq, Repr

/-- The paper-local path-amplitude stationary-action derivation. -/
inductive FeynmanActionPhaseDerivation where
  | pathAmplitudeStationaryAction

structure FeynmanTypes where
  System : Type uSystem
  State : Type uState
  Measurement : Type uMeasurement
  Outcome : Type uOutcome
  Configuration : Type uConfiguration
  Path : Type uPath
  PathRegion : Type uPathRegion
  Partition : Type uPartition
  Lagrangian : Type uLagrangian
  Action : Type uAction
  Contribution : Type uContribution
  Amplitude : Type uAmplitude
  Probability : Type uProbability
  WaveFunction : Type uWaveFunction
  Equation : Type uEquation
  Functional : Type uFunctional
  TransitionElement : Type uTransitionElement
  Operator : Type uOperator
  Oscillator : Type uOscillator
  InfluenceFunctional : Type uInfluenceFunctional
  DensityMatrix : Type uDensityMatrix

/--
Selected complex-valued content of Feynman's short-time derivation of the
Schroedinger equation. The readout keeps journal equations (18) and
(22)-(30) local to this paper. Its residual witnesses preserve the source's
first-order-in-epsilon reasoning rather than silently converting truncated
Taylor and action expansions into exact identities or assigning the action
approximation an unsupported second-order rate.
-/
structure ShortTimeSchrodingerFormulaReadout where
  massValue : Real
  planckConstantValue : Real
  timeStepValue : Real
  firstOrderNegligibleBoundValueAt : Real -> Real
  expansionSecondOrderCoefficientValue : Real
  potentialValueAt : Real -> Real
  waveFunctionValueAt : Real -> Real -> Complex
  timeDerivativeValueAt : Real -> Real -> Complex
  positionDerivativeValueAt : Real -> Real -> Complex
  secondPositionDerivativeValueAt : Real -> Real -> Complex
  shortTimeActionValueAt : Real -> Real -> Real
  normalizationValue : Complex
  realLineIntegralValue : (Real -> Complex) -> Complex
  equationEighteenRemainderValueAt : Real -> Real -> Complex
  equationTwentyThreeRemainderValueAt : Real -> Real -> Complex
  equationTwentyFiveRemainderValueAt : Real -> Real -> Complex
  equationTwentySevenRemainderValueAt : Real -> Real -> Complex
  equationTwentyNineRemainderValueAt : Real -> Real -> Complex

namespace ShortTimeSchrodingerFormulaReadout

/-- Positive parameters and nonzero normalization for the selected short step. -/
def FormulaDomainAt
    (readout : ShortTimeSchrodingerFormulaReadout) : Prop :=
  0 < readout.massValue /\
      0 < readout.planckConstantValue /\
      0 < readout.timeStepValue /\
        0 < readout.expansionSecondOrderCoefficientValue /\
          readout.normalizationValue ≠ 0

/--
The scalar-potential short-time action used in journal equation (22). The
formula is the selected simple case after the paper excludes vector-potential
or other velocity-linear terms.
-/
noncomputable def IdealScalarPotentialActionAt
    (readout : ShortTimeSchrodingerFormulaReadout)
    (finalPosition initialPosition : Real) : Real :=
  readout.massValue * readout.timeStepValue / 2 *
      ((finalPosition - initialPosition) / readout.timeStepValue) ^ 2 -
    readout.timeStepValue * readout.potentialValueAt finalPosition

/-- The oscillatory Gaussian kernel appearing after equation (23). -/
noncomputable def GaussianKernelAt
    (readout : ShortTimeSchrodingerFormulaReadout)
    (displacement : Real) : Complex :=
  Complex.exp
    (Complex.I *
      (((readout.massValue * displacement ^ 2 /
        (2 * readout.planckConstantValue * readout.timeStepValue) : Real) :
          Complex)))

/-- The potential phase factored out in equations (24)-(29). -/
noncomputable def PotentialPhaseAt
    (readout : ShortTimeSchrodingerFormulaReadout)
    (position : Real) : Complex :=
  Complex.exp
    (-Complex.I *
      (((readout.timeStepValue * readout.potentialValueAt position /
        readout.planckConstantValue : Real) : Complex)))

/-- A selected second-order bound for the source's omitted higher terms. -/
def SecondOrderRemainderControlledAt
    (readout : ShortTimeSchrodingerFormulaReadout)
    (remainder : Complex) : Prop :=
  Complex.normSq remainder ≤
    (readout.expansionSecondOrderCoefficientValue *
      readout.timeStepValue ^ 2) ^ 2

/--
The paper's phrase "of an order smaller than the first in epsilon" is kept
as a positive-side little-o witness, not silently strengthened to O(epsilon^2).
-/
def FirstOrderNegligibleBoundAt
    (readout : ShortTimeSchrodingerFormulaReadout) : Prop :=
  (∀ epsilon, 0 < epsilon ->
      0 ≤ readout.firstOrderNegligibleBoundValueAt epsilon) /\
    Filter.Tendsto
      (fun epsilon =>
        readout.firstOrderNegligibleBoundValueAt epsilon / epsilon)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

/-- A complex residual controlled by the selected positive-side o(epsilon). -/
def FirstOrderRemainderControlledAt
    (readout : ShortTimeSchrodingerFormulaReadout)
    (remainder : Complex) : Prop :=
  readout.FirstOrderNegligibleBoundAt /\
    Complex.normSq remainder ≤
      readout.firstOrderNegligibleBoundValueAt readout.timeStepValue ^ 2

/--
Journal p. 374, equation (18): the wave function advances by one time slice
through the action-phase integral divided by the selected normalization. The
paper immediately says that this relation is only needed to first order in
epsilon, so the displayed recursion retains a selected O(epsilon^2)
remainder rather than becoming an exact finite-step identity.
-/
def EquationEighteenAt
    (readout : ShortTimeSchrodingerFormulaReadout) : Prop :=
  ∀ position time,
    readout.waveFunctionValueAt position (time + readout.timeStepValue) =
        (readout.realLineIntegralValue
          (fun earlierPosition =>
            Complex.exp
                (Complex.I *
                  ((readout.shortTimeActionValueAt position earlierPosition :
                      Complex) /
                    (readout.planckConstantValue : Complex))) *
              readout.waveFunctionValueAt earlierPosition time /
                readout.normalizationValue)) +
          readout.equationEighteenRemainderValueAt position time /\
      readout.SecondOrderRemainderControlledAt
        (readout.equationEighteenRemainderValueAt position time)

/--
Journal p. 375, equation (22): the selected simple action is accurate beyond
first order in epsilon. The displayed action remains visible while the
approximation error is bounded by a selected positive-side o(epsilon) witness.
-/
def EquationTwentyTwoAt
    (readout : ShortTimeSchrodingerFormulaReadout) : Prop :=
  readout.FirstOrderNegligibleBoundAt /\
    ∀ finalPosition initialPosition,
      abs
          (readout.shortTimeActionValueAt finalPosition initialPosition -
            readout.IdealScalarPotentialActionAt
              finalPosition initialPosition) ≤
        readout.firstOrderNegligibleBoundValueAt readout.timeStepValue

/--
Journal p. 375, equation (23): substitute the scalar-potential short-time
action into the recursive integral. It inherits the first-order status of
equation (18), so the substituted recursion keeps its own controlled
o(epsilon) residual.
-/
def EquationTwentyThreeAt
    (readout : ShortTimeSchrodingerFormulaReadout) : Prop :=
  ∀ position time,
    readout.waveFunctionValueAt position (time + readout.timeStepValue) =
        (readout.realLineIntegralValue
          (fun earlierPosition =>
            Complex.exp
                (Complex.I *
                  ((readout.IdealScalarPotentialActionAt
                      position earlierPosition : Complex) /
                    (readout.planckConstantValue : Complex))) *
              readout.waveFunctionValueAt earlierPosition time /
                readout.normalizationValue)) +
          readout.equationTwentyThreeRemainderValueAt position time /\
      readout.FirstOrderRemainderControlledAt
        (readout.equationTwentyThreeRemainderValueAt position time)

/--
Journal p. 375, equation (24): after xi = x - x_k, the free Gaussian and
potential phase are separated before the Taylor expansion. This is an exact
change of variables inside the selected equation-(23) integral, so it reuses
equation (23)'s residual instead of introducing a second approximation.
-/
def EquationTwentyFourAt
    (readout : ShortTimeSchrodingerFormulaReadout) : Prop :=
  ∀ position time,
    readout.realLineIntegralValue
        (fun earlierPosition =>
          Complex.exp
              (Complex.I *
                ((readout.IdealScalarPotentialActionAt
                    position earlierPosition : Complex) /
                  (readout.planckConstantValue : Complex))) *
            readout.waveFunctionValueAt earlierPosition time /
              readout.normalizationValue) =
      readout.realLineIntegralValue
        (fun displacement =>
          readout.GaussianKernelAt displacement *
            readout.PotentialPhaseAt position *
              readout.waveFunctionValueAt
                (position - displacement) time /
                readout.normalizationValue) /\
      readout.waveFunctionValueAt position (time + readout.timeStepValue) =
          (readout.realLineIntegralValue
            (fun displacement =>
              readout.GaussianKernelAt displacement *
                readout.PotentialPhaseAt position *
                  readout.waveFunctionValueAt
                    (position - displacement) time /
                    readout.normalizationValue)) +
            readout.equationTwentyThreeRemainderValueAt position time /\
        readout.FirstOrderRemainderControlledAt
          (readout.equationTwentyThreeRemainderValueAt position time)

/--
Journal p. 375, equation (25): only small displacements contribute, so the
wave function is expanded through its second spatial derivative; higher terms
are retained as a controlled remainder.
-/
def EquationTwentyFiveAt
    (readout : ShortTimeSchrodingerFormulaReadout) : Prop :=
  ∀ position time,
    readout.waveFunctionValueAt position (time + readout.timeStepValue) =
        readout.PotentialPhaseAt position *
          (readout.realLineIntegralValue
            (fun displacement =>
              readout.GaussianKernelAt displacement *
                (readout.waveFunctionValueAt position time -
                  (displacement : Complex) *
                    readout.positionDerivativeValueAt position time +
                  ((displacement ^ 2 / 2 : Real) : Complex) *
                    readout.secondPositionDerivativeValueAt position time)) /
            readout.normalizationValue) +
          readout.equationTwentyFiveRemainderValueAt position time /\
      readout.SecondOrderRemainderControlledAt
        (readout.equationTwentyFiveRemainderValueAt position time)

/--
Journal pp. 375-376, equation (26): the zeroth, first, and second Gaussian
moments used by the short-time expansion.
-/
def EquationTwentySixAt
    (readout : ShortTimeSchrodingerFormulaReadout) : Prop :=
  readout.realLineIntegralValue readout.GaussianKernelAt =
      readout.normalizationValue /\
    readout.realLineIntegralValue
        (fun displacement =>
          readout.GaussianKernelAt displacement * (displacement : Complex)) =
      0 /\
      readout.realLineIntegralValue
          (fun displacement =>
            readout.GaussianKernelAt displacement *
              ((displacement ^ 2 : Real) : Complex)) =
        (((readout.planckConstantValue * readout.timeStepValue /
          readout.massValue : Real) : Complex) *
          Complex.I) * readout.normalizationValue

/--
Journal p. 376, equation (27): after the Gaussian moments, the first-order
time expansion has the normalization ratio and second spatial derivative.
-/
def EquationTwentySevenAt
    (readout : ShortTimeSchrodingerFormulaReadout) : Prop :=
  ∀ position time,
    readout.waveFunctionValueAt position time +
          (readout.timeStepValue : Complex) *
            readout.timeDerivativeValueAt position time =
        readout.PotentialPhaseAt position *
          (readout.realLineIntegralValue readout.GaussianKernelAt /
            readout.normalizationValue) *
            (readout.waveFunctionValueAt position time +
              (((readout.planckConstantValue * readout.timeStepValue /
                (2 * readout.massValue) : Real) : Complex) *
                Complex.I) *
                readout.secondPositionDerivativeValueAt position time +
              readout.equationTwentySevenRemainderValueAt position time) /\
      readout.SecondOrderRemainderControlledAt
        (readout.equationTwentySevenRemainderValueAt position time)

/--
Journal p. 376, equation (28): the normalization is the chosen square root of
the zeroth Gaussian moment. The square relation keeps the printed radical
without choosing an extra branch convention.
-/
def EquationTwentyEightAt
    (readout : ShortTimeSchrodingerFormulaReadout) : Prop :=
  readout.normalizationValue ^ 2 =
    (((2 * Real.pi * readout.planckConstantValue *
      readout.timeStepValue / readout.massValue : Real) : Complex) *
      Complex.I)

/--
Journal p. 376, equation (29): expand the potential phase to first order,
retaining the omitted higher terms as a controlled remainder.
-/
def EquationTwentyNineAt
    (readout : ShortTimeSchrodingerFormulaReadout) : Prop :=
  ∀ position time,
    readout.waveFunctionValueAt position time +
          (readout.timeStepValue : Complex) *
            readout.timeDerivativeValueAt position time =
        (1 -
          Complex.I *
            ((readout.timeStepValue * readout.potentialValueAt position /
              readout.planckConstantValue : Real) : Complex)) *
          (readout.waveFunctionValueAt position time +
            (((readout.planckConstantValue * readout.timeStepValue /
              (2 * readout.massValue) : Real) : Complex) *
              Complex.I) *
              readout.secondPositionDerivativeValueAt position time) +
          readout.equationTwentyNineRemainderValueAt position time /\
      readout.SecondOrderRemainderControlledAt
        (readout.equationTwentyNineRemainderValueAt position time)

/--
Journal p. 376, equation (30): after cancellation and comparison to first
order in epsilon, the selected wave function obeys the one-dimensional
Schroedinger equation.
-/
def EquationThirtyAt
    (readout : ShortTimeSchrodingerFormulaReadout) : Prop :=
  ∀ position time,
    -((readout.planckConstantValue : Complex) / Complex.I) *
        readout.timeDerivativeValueAt position time =
      (1 / (2 * readout.massValue : Complex)) *
          (((readout.planckConstantValue : Complex) / Complex.I) ^ 2) *
          readout.secondPositionDerivativeValueAt position time +
        (readout.potentialValueAt position : Complex) *
          readout.waveFunctionValueAt position time

/--
The complete selected source chain: recursion, short-time action, change of
variables, Taylor/Gaussian calculation, normalization, first-order expansion,
and the resulting wave equation.
-/
def SourceFormulaAt
    (readout : ShortTimeSchrodingerFormulaReadout) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationEighteenAt /\
      readout.EquationTwentyTwoAt /\
        readout.EquationTwentyThreeAt /\
          readout.EquationTwentyFourAt /\
            readout.EquationTwentyFiveAt /\
              readout.EquationTwentySixAt /\
                readout.EquationTwentySevenAt /\
                  readout.EquationTwentyEightAt /\
                    readout.EquationTwentyNineAt /\
                      readout.EquationThirtyAt

namespace Countermodels

def NamedSchrodingerOutputAt
    (readout : ShortTimeSchrodingerFormulaReadout) : Prop :=
  readout.FormulaDomainAt

noncomputable def wrongNamedSchrodinger :
    ShortTimeSchrodingerFormulaReadout where
  massValue := 1
  planckConstantValue := 1
  timeStepValue := 1 / 10
  firstOrderNegligibleBoundValueAt := fun _ => 0
  expansionSecondOrderCoefficientValue := 1
  potentialValueAt := fun _ => 0
  waveFunctionValueAt := fun _ _ => 1
  timeDerivativeValueAt := fun _ _ => 0
  positionDerivativeValueAt := fun _ _ => 0
  secondPositionDerivativeValueAt := fun _ _ => 0
  shortTimeActionValueAt := fun _ _ => 0
  normalizationValue := 1
  realLineIntegralValue := fun _ => 0
  equationEighteenRemainderValueAt := fun _ _ => 0
  equationTwentyThreeRemainderValueAt := fun _ _ => 0
  equationTwentyFiveRemainderValueAt := fun _ _ => 0
  equationTwentySevenRemainderValueAt := fun _ _ => 0
  equationTwentyNineRemainderValueAt := fun _ _ => 0

theorem named_schrodinger_output_does_not_supply_short_time_source_formulas :
    NamedSchrodingerOutputAt wrongNamedSchrodinger /\
      ¬wrongNamedSchrodinger.SourceFormulaAt := by
  constructor
  · norm_num [NamedSchrodingerOutputAt, FormulaDomainAt,
      wrongNamedSchrodinger]
  · intro formulas
    have recursion := (formulas.2.1 0 0).1
    norm_num [wrongNamedSchrodinger] at recursion

end Countermodels

end ShortTimeSchrodingerFormulaReadout

/-! Paper-local physical data and proposition-valued relation families. -/
structure Framework (T : FeynmanTypes) where
  system : T.System
  preparedState : T.State
  intermediateMeasurement : T.Measurement
  finalMeasurement : T.Measurement
  initialOutcome : T.Outcome
  intermediateAlternatives : List T.Outcome
  finalOutcome : T.Outcome
  initialConfiguration : T.Configuration
  intermediateConfiguration : T.Configuration
  finalConfiguration : T.Configuration
  representativePath : T.Path
  comparisonPath : T.Path
  selectedPathRegion : T.PathRegion
  timePartition : T.Partition
  lagrangian : T.Lagrangian
  localAction : T.Action
  nonlocalAction : T.Action
  pathContribution : T.Contribution
  totalAmplitude : T.Amplitude
  pathProbability : T.Probability
  pastWaveFunction : T.WaveFunction
  futureWaveFunction : T.WaveFunction
  schrodingerEquation : T.Equation
  transitionFunctional : T.Functional
  transitionElement : T.TransitionElement
  newtonOperatorEquation : T.Operator
  commutatorEquation : T.Operator
  hamiltonianFunctional : T.Functional
  momentumFunctional : T.Functional
  fieldOscillator : T.Oscillator
  influenceFunctional : T.InfluenceFunctional
  statisticalDensityMatrix : T.DensityMatrix
  vectorPotentialInteraction : T.Contribution
  spinInteraction : T.Contribution
  spinPathCoefficient : T.Amplitude
  pauliSpinMatrix : T.Operator
  pauliEquation : T.Equation
  relativisticPath : T.Path
  relativisticWaveFunction : T.WaveFunction
  relativisticLagrangian : T.Lagrangian
  diracModifiedLagrangian : T.Lagrangian
  relativisticSpinOperator : T.Operator
  kleinGordonEquation : T.Equation
  squaredDiracOperator : T.Operator

  validity : ValidityContext T.System Regime
  transitionAmplitudeValueAt :
    T.Outcome -> T.Outcome -> Regime -> Complex
  transitionProbabilityValueAt :
    T.Outcome -> T.Outcome -> Regime -> Real
  amplitudeValueAt : T.Amplitude -> Regime -> Complex
  probabilityValueAt : T.Probability -> Regime -> Real
  planckConstantValueAt : Regime -> Real
  shortTimeSchrodingerFormulaReadout : ShortTimeSchrodingerFormulaReadout
  formulaMassRepresentsAt : Real -> T.System -> Prop
  formulaTimeStepRepresentsAt : Real -> T.Partition -> Prop
  formulaScalarPotentialRepresentsAt :
    (Real -> Real) -> T.Lagrangian -> T.System -> Prop
  formulaWaveFunctionRepresentsAt :
    (Real -> Real -> Complex) -> T.WaveFunction -> T.System -> Prop
  formulaTimeDerivativeRepresentsAt :
    (Real -> Real -> Complex) -> T.WaveFunction -> T.System -> Prop
  formulaPositionDerivativeRepresentsAt :
    (Real -> Real -> Complex) -> T.WaveFunction -> T.System -> Prop
  formulaSecondPositionDerivativeRepresentsAt :
    (Real -> Real -> Complex) -> T.WaveFunction -> T.System -> Prop
  formulaShortTimeActionRepresentsAt :
    (Real -> Real -> Real) -> T.Action -> T.Lagrangian -> T.System -> Prop
  formulaNormalizationRepresentsAt :
    Complex -> T.Partition -> T.Amplitude -> T.System -> Prop
  formulaRealLineIntegralRepresentsAt :
    ((Real -> Complex) -> Complex) -> T.System -> Prop
  formulaOneDimensionalScalarPotentialScopeAt :
    T.Lagrangian -> T.System -> Prop
  pathContributionValueAt :
    T.Contribution -> T.Partition -> T.Path -> Regime -> Complex
  actionValueAt : T.Action -> T.Path -> Regime -> Real
  segmentActionValueAt :
    T.Action -> T.Configuration -> T.Configuration -> Regime -> Real
  pathNormalizationValueAt : T.Partition -> Regime -> Complex
  timeSliceLimitValueAt : (T.Partition -> Complex) -> Regime -> Complex
  pathRegionIntegralValueAt :
    (T.Path -> Complex) -> T.PathRegion -> T.Partition -> Regime -> Complex
  segmentedActionSumValueAt :
    T.Action -> T.Partition -> T.Path -> Regime -> Real
  minimalClassicalSegmentActionValueAt :
    T.Lagrangian -> T.Configuration -> T.Configuration -> Regime -> Real
  quantumSystemAt : T.System -> Regime -> Prop

  intermediateAlternativesExhaustiveAt :
    List T.Outcome -> T.Measurement -> T.System -> Regime -> Prop
  intermediateMeasurementAbsentAt :
    T.Measurement -> T.System -> Regime -> Prop
  intermediateMeasurementPerformedAt :
    T.Measurement -> T.System -> Regime -> Prop
  measurementDisturbanceRemovesInterferenceAt :
    T.Measurement -> T.System -> Regime -> Prop
  coherentAndMeasuredRulesDistinguishedAt :
    T.Outcome -> T.Outcome -> T.Measurement -> T.System -> Prop

  idealPathRegionMeasurementAt :
    T.Measurement -> T.PathRegion -> T.System -> Regime -> Prop
  partitionDefinesPathAlternativesAt :
    T.Partition -> T.PathRegion -> T.System -> Regime -> Prop
  pathConnectsEndpointConfigurationsAt :
    T.Path -> T.Configuration -> T.Configuration -> T.System -> Regime -> Prop
  finiteTimeRestrictionAt : T.Partition -> T.System -> Regime -> Prop
  pathContributionEqualMagnitudeAt :
    T.Contribution -> T.Path -> T.System -> Regime -> Prop
  pathActionCalculatedAt :
    T.Action -> T.Lagrangian -> T.Path -> T.System -> Regime -> Prop
  pathContributionHasActionPhaseAt :
    T.Contribution -> T.Action -> T.Path -> T.System -> Regime -> Prop
  pathContributionsSummedOverRegionAt :
    T.Amplitude -> T.Contribution -> T.PathRegion -> T.Partition -> T.System ->
      Regime -> Prop
  totalAmplitudeConnectsEndpointConfigurationsAt :
    T.Amplitude -> T.Configuration -> T.Configuration -> T.System -> Regime ->
      Prop
  pathSumNormalizationSelectedAt :
    T.Partition -> T.Amplitude -> T.System -> Regime -> Prop
  pathRegionProbabilityInterpretedAt :
    T.Probability -> T.Amplitude -> T.PathRegion -> T.Measurement ->
      T.System -> Regime -> Prop

  actionAdditiveOverPartitionAt :
    T.Action -> T.Partition -> T.Path -> T.System -> Regime -> Prop
  contributionFactorizesOverSegmentsAt :
    T.Contribution -> T.Partition -> T.Path -> T.System -> Regime -> Prop
  intermediateConfigurationsIntegratedAt :
    T.Partition -> T.Configuration -> T.System -> Regime -> Prop
  pastFuturePathSumFactorizedAt :
    T.Amplitude -> T.Partition -> T.Configuration -> T.System -> Regime ->
      Prop
  waveFunctionDefinedFromPastAt :
    T.WaveFunction -> T.Amplitude -> T.Configuration -> T.State -> T.System ->
      Regime -> Prop
  futureExperimentFunctionDefinedAt :
    T.WaveFunction -> T.Amplitude -> T.Configuration -> T.Measurement ->
      T.System -> Regime -> Prop
  waveFunctionSufficientForFuturePredictionsAt :
    T.WaveFunction -> T.State -> T.System -> Regime -> Prop
  recursivePropagationCalculatedAt :
    T.WaveFunction -> T.Contribution -> T.Partition -> T.System -> Regime ->
      Prop

  lagrangianQuadraticInVelocityAt :
    T.Lagrangian -> T.System -> Regime -> Prop
  shortTimeClassicalSegmentSelectedAt :
    T.Path -> T.Configuration -> T.Configuration -> T.System -> Regime -> Prop
  shortTimeActionApproximationCalculatedAt :
    T.Action -> T.Lagrangian -> T.Configuration -> T.Configuration ->
      T.System -> Regime -> Prop
  shortTimeNormalizationCalculatedAt :
    T.Partition -> T.Amplitude -> T.System -> Regime -> Prop
  waveFunctionShortTimeExpansionCalculatedAt :
    T.WaveFunction -> T.Action -> T.System -> Regime -> Prop
  schrodingerEquationDerivedAt :
    T.Equation -> T.WaveFunction -> T.Lagrangian -> T.System -> Regime -> Prop
  equivalenceScopeRetainedAt :
    T.Equation -> T.Lagrangian -> T.System -> Regime -> Prop

  planckConstantSmallAt : T.System -> Regime -> Prop
  planckConstantTendsToZeroAt : T.System -> Regime -> Prop
  nonstationaryPathPhasesNearlyCancelAt :
    T.Amplitude -> T.Partition -> T.System -> Regime -> Prop
  nonstationaryPathPhasesCancelInLimitAt :
    T.Amplitude -> T.Partition -> T.System -> Regime -> Prop
  stationaryPhasePathCalculatedAt :
    T.Path -> T.Action -> T.Partition -> T.System -> Regime -> Prop
  approximatelyClassicalPathSelectedAt :
    T.Path -> T.Action -> T.System -> Regime -> Prop
  stationaryPhaseMeansStationaryActionAt :
    T.Path -> T.Action -> T.System -> Regime -> Prop
  classicalEquationOfMotionRecoveredAt :
    T.Path -> T.Lagrangian -> T.System -> Regime -> Prop
  quantumPathSumExactlyReplacedByClassicalPathAt :
    T.Amplitude -> T.Path -> T.System -> Regime -> Prop

  transitionElementDefinedAt :
    T.TransitionElement -> T.Functional -> T.State -> T.Measurement ->
      T.System -> Regime -> Prop
  actionVariationDefinesObservableFunctionalAt :
    T.Functional -> T.Action -> T.System -> Regime -> Prop
  integrationByPartsIdentityCalculatedAt :
    T.Functional -> T.Action -> T.TransitionElement -> T.System -> Regime ->
      Prop
  newtonEquationDerivedAt :
    T.Operator -> T.TransitionElement -> T.System -> Regime -> Prop
  commutationRelationDerivedAt :
    T.Operator -> T.TransitionElement -> T.System -> Regime -> Prop
  timeDisplacementDefinesHamiltonianAt :
    T.Functional -> T.Action -> T.System -> Regime -> Prop
  spaceDisplacementDefinesMomentumAt :
    T.Functional -> T.Action -> T.System -> Regime -> Prop

  actionCouplesDifferentTimesAt :
    T.Action -> T.Path -> T.System -> Regime -> Prop
  actionNotSegmentAdditiveAt :
    T.Action -> T.Partition -> T.System -> Regime -> Prop
  intermediateWaveFunctionUnavailableAt :
    T.Action -> T.System -> Regime -> Prop
  transitionAmplitudeStillDefinedAt :
    T.Amplitude -> T.Action -> T.PathRegion -> T.System -> Regime -> Prop
  nonlocalGeneralizationQualifiedAt :
    T.Action -> T.System -> Regime -> Prop

  oscillatorInteractionQuadraticAt :
    T.Oscillator -> T.System -> Regime -> Prop
  oscillatorGaussianIntegrationCalculatedAt :
    T.Oscillator -> T.Action -> T.System -> Regime -> Prop
  oscillatorCoordinatesEliminatedAt :
    T.Oscillator -> T.System -> Regime -> Prop
  influenceFunctionalCalculatedAt :
    T.InfluenceFunctional -> T.Oscillator -> T.Path -> T.System -> Regime ->
      Prop
  electromagneticOscillatorEliminationIndicatedAt :
    T.InfluenceFunctional -> T.System -> Regime -> Prop

  statisticalDensityMatrixFromSquaredTransitionElementAt :
    T.DensityMatrix -> T.TransitionElement -> T.System -> Regime -> Prop
  densityMatrixHistoryRoleAt :
    T.DensityMatrix -> DensityHistoryRole -> T.Path -> T.System -> Regime ->
      Prop
  densityMatrixIntegratesTwoPathHistoriesAt :
    T.DensityMatrix -> T.Path -> T.Path -> T.System -> Regime -> Prop
  densityMatrixHasActionDifferencePhaseAt :
    T.DensityMatrix -> T.Action -> T.Path -> T.Path -> T.System -> Regime ->
      Prop
  finalOscillatorStatesSummedAt :
    T.Oscillator -> T.System -> Regime -> Prop
  statisticalOscillatorEliminationUsesDensityMatrixAt :
    T.DensityMatrix -> T.InfluenceFunctional -> T.Oscillator -> T.System ->
      Regime -> Prop

  vectorPotentialInteractionReplacedForSpinAt :
    T.Contribution -> T.Contribution -> T.Operator -> T.System -> Regime ->
      Prop
  spinInteractionRoleAt :
    T.Contribution -> SpinInteractionRole -> T.System -> Regime -> Prop
  pathCoefficientBecomesSpinMatrixAt :
    T.Amplitude -> T.Operator -> T.System -> Regime -> Prop
  pauliSpinEquationObtainedAt :
    T.Equation -> T.Contribution -> T.Operator -> T.System -> Regime -> Prop
  fourCoordinateParameterizedPathAt :
    T.Path -> T.System -> Regime -> Prop
  periodicParameterWaveFunctionAt :
    T.WaveFunction -> T.Path -> T.System -> Regime -> Prop
  kleinGordonEquationObtainedAt :
    T.Equation -> T.WaveFunction -> T.Lagrangian -> T.Path -> T.System ->
      Regime -> Prop
  relativisticLagrangianRoleAt :
    T.Lagrangian -> RelativisticLagrangianRole -> T.System -> Regime -> Prop
  relativisticLagrangianModifiedForSpinAt :
    T.Lagrangian -> T.Lagrangian -> T.Operator -> T.System -> Regime -> Prop
  squaredDiracOperatorObtainedAt :
    T.Operator -> T.Lagrangian -> T.System -> Regime -> Prop

  functionalMeasureConstructionUnresolvedAt :
    T.PathRegion -> T.System -> Regime -> Prop
  formulationInitiallyPositionMeasurementOnlyAt :
    T.System -> Regime -> Prop
  unitaryInvarianceNotPhysicallyManifestAt : T.System -> Regime -> Prop
  spinExtensionFormalOnlyAt : T.System -> Regime -> Prop
  relativisticExtensionFormalOnlyAt : T.System -> Regime -> Prop
  noFundamentallyNewPredictionsClaimedAt : T.System -> Regime -> Prop

  theoryUsesSystem : Theory -> T.System -> Prop
  systemRepresentsWorld : T.System -> World -> Prop

namespace Framework

variable {T : FeynmanTypes}

/-! ## Measured and unmeasured alternatives, journal pp. 368-370 -/

/--
Journal p. 369, equation (3). Each selected intermediate alternative carries
the two segment probabilities obtained as squared moduli of the corresponding
complex transition amplitudes.
-/
def segmentAmplitudesCalculatedAt
    (framework : Framework T) (initial : T.Outcome)
    (alternatives : List T.Outcome) (final : T.Outcome)
    (_system : T.System) (regime : Regime) : Prop :=
  ∀ b ∈ alternatives,
    framework.transitionProbabilityValueAt initial b regime =
        Complex.normSq
          (framework.transitionAmplitudeValueAt initial b regime) ∧
      framework.transitionProbabilityValueAt b final regime =
        Complex.normSq
          (framework.transitionAmplitudeValueAt b final regime)

/--
Journal p. 369, equation (5). When the intermediate measurement is absent,
the segment amplitudes are summed before taking a squared modulus.
-/
def coherentAmplitudeSumCalculatedAt
    (framework : Framework T) (amplitude : T.Amplitude)
    (initial final : T.Outcome) (_measurement : T.Measurement)
    (_system : T.System) (regime : Regime) : Prop :=
  framework.amplitudeValueAt amplitude regime =
    ((framework.intermediateAlternatives.map fun b =>
      framework.transitionAmplitudeValueAt initial b regime *
        framework.transitionAmplitudeValueAt b final regime).sum)

/-- Journal p. 369, equation (3): the selected probability is |phi|^2. -/
def modulusSquareProbabilityCalculatedAt
    (framework : Framework T) (amplitude : T.Amplitude)
    (probability : T.Probability) (initial final : T.Outcome)
    (_system : T.System) (regime : Regime) : Prop :=
  framework.probabilityValueAt probability regime =
      framework.transitionProbabilityValueAt initial final regime ∧
    framework.transitionProbabilityValueAt initial final regime =
      Complex.normSq (framework.amplitudeValueAt amplitude regime)

/--
Journal p. 369, equation (4). Once the intermediate measurement is performed,
the alternative probabilities are summed rather than the amplitudes.
-/
def measuredProbabilitySumCalculatedAt
    (framework : Framework T) (probability : T.Probability)
    (initial final : T.Outcome) (_measurement : T.Measurement)
    (_system : T.System) (regime : Regime) : Prop :=
  framework.probabilityValueAt probability regime =
      framework.transitionProbabilityValueAt initial final regime ∧
    framework.transitionProbabilityValueAt initial final regime =
      ((framework.intermediateAlternatives.map fun b =>
        framework.transitionProbabilityValueAt initial b regime *
          framework.transitionProbabilityValueAt b final regime).sum)

def AlternativeSuperpositionSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .coherentAlternatives ∧
    framework.validity.validAt framework.system .measuredAlternatives ∧
      framework.quantumSystemAt framework.system .coherentAlternatives ∧
        framework.intermediateAlternatives ≠ [] ∧
          framework.intermediateAlternatives.Nodup ∧
            framework.intermediateAlternativesExhaustiveAt
              framework.intermediateAlternatives
                framework.intermediateMeasurement framework.system
                  .coherentAlternatives ∧
              framework.intermediateAlternativesExhaustiveAt
                framework.intermediateAlternatives
                  framework.intermediateMeasurement framework.system
                    .measuredAlternatives

def CoherentAlternativeCalculation (framework : Framework T) : Prop :=
  framework.AlternativeSuperpositionSetup ->
    framework.intermediateMeasurementAbsentAt
        framework.intermediateMeasurement framework.system
          .coherentAlternatives ∧
      framework.segmentAmplitudesCalculatedAt
          framework.initialOutcome framework.intermediateAlternatives
            framework.finalOutcome framework.system .coherentAlternatives ∧
        framework.coherentAmplitudeSumCalculatedAt
            framework.totalAmplitude framework.initialOutcome
              framework.finalOutcome framework.intermediateMeasurement
                framework.system .coherentAlternatives ∧
          framework.modulusSquareProbabilityCalculatedAt
            framework.totalAmplitude framework.pathProbability
              framework.initialOutcome framework.finalOutcome framework.system
                .coherentAlternatives

def MeasuredAlternativeCalculation (framework : Framework T) : Prop :=
  framework.AlternativeSuperpositionSetup ->
    framework.intermediateMeasurementPerformedAt
        framework.intermediateMeasurement framework.system
          .measuredAlternatives ∧
      framework.measurementDisturbanceRemovesInterferenceAt
          framework.intermediateMeasurement framework.system
            .measuredAlternatives ∧
        framework.measuredProbabilitySumCalculatedAt
          framework.pathProbability framework.initialOutcome
            framework.finalOutcome framework.intermediateMeasurement
              framework.system .measuredAlternatives

def EstablishedAlternativeSuperposition (framework : Framework T) : Prop :=
  framework.AlternativeSuperpositionSetup ∧
    framework.CoherentAlternativeCalculation ∧
      framework.MeasuredAlternativeCalculation ∧
        framework.coherentAndMeasuredRulesDistinguishedAt
          framework.initialOutcome framework.finalOutcome
            framework.intermediateMeasurement framework.system

theorem measurement_choice_distinguishes_probability_and_amplitude_sums
    (framework : Framework T)
    (setup : framework.AlternativeSuperpositionSetup)
    (coherent : framework.CoherentAlternativeCalculation)
    (measured : framework.MeasuredAlternativeCalculation)
    (distinction :
      framework.coherentAndMeasuredRulesDistinguishedAt
        framework.initialOutcome framework.finalOutcome
          framework.intermediateMeasurement framework.system) :
    framework.EstablishedAlternativeSuperposition := by
  exact ⟨setup, coherent, measured, distinction⟩

/--
Equation (3) remains visible after the alternative route is packaged: every
retained intermediate alternative has both segment probabilities tied to
complex-amplitude squared moduli.
-/
theorem equation_three_retains_segment_modulus_square_rules
    (framework : Framework T)
    (alternatives : framework.EstablishedAlternativeSuperposition) :
    ∀ b ∈ framework.intermediateAlternatives,
      framework.transitionProbabilityValueAt
          framework.initialOutcome b .coherentAlternatives =
          Complex.normSq
            (framework.transitionAmplitudeValueAt
              framework.initialOutcome b .coherentAlternatives) ∧
        framework.transitionProbabilityValueAt
            b framework.finalOutcome .coherentAlternatives =
          Complex.normSq
            (framework.transitionAmplitudeValueAt
              b framework.finalOutcome .coherentAlternatives) := by
  rcases alternatives with ⟨setup, coherent, _measured, _distinction⟩
  rcases coherent setup with ⟨_absent, segments, _sum, _square⟩
  simpa [segmentAmplitudesCalculatedAt] using segments

/--
Equation (5) retains the ordering that matters physically: sum the complex
segment amplitudes first, then use equation (3) to square the total.
-/
theorem equation_five_retains_coherent_sum_before_modulus_square
    (framework : Framework T)
    (alternatives : framework.EstablishedAlternativeSuperposition) :
    framework.amplitudeValueAt
        framework.totalAmplitude .coherentAlternatives =
        ((framework.intermediateAlternatives.map fun b =>
          framework.transitionAmplitudeValueAt
              framework.initialOutcome b .coherentAlternatives *
            framework.transitionAmplitudeValueAt
              b framework.finalOutcome .coherentAlternatives).sum) ∧
      framework.probabilityValueAt
          framework.pathProbability .coherentAlternatives =
        framework.transitionProbabilityValueAt
          framework.initialOutcome framework.finalOutcome
            .coherentAlternatives ∧
      framework.transitionProbabilityValueAt
          framework.initialOutcome framework.finalOutcome
            .coherentAlternatives =
        Complex.normSq
          (framework.amplitudeValueAt
            framework.totalAmplitude .coherentAlternatives) := by
  rcases alternatives with ⟨setup, coherent, _measured, _distinction⟩
  rcases coherent setup with ⟨_absent, _segments, sum, square⟩
  constructor
  · simpa [coherentAmplitudeSumCalculatedAt] using sum
  · simpa [modulusSquareProbabilityCalculatedAt] using square

/--
Equation (4) remains separate: after the intermediate measurement, the
selected probability is the sum of products of segment probabilities.
-/
theorem equation_four_retains_measured_probability_sum
    (framework : Framework T)
    (alternatives : framework.EstablishedAlternativeSuperposition) :
    framework.probabilityValueAt
        framework.pathProbability .measuredAlternatives =
        framework.transitionProbabilityValueAt
          framework.initialOutcome framework.finalOutcome
            .measuredAlternatives ∧
      framework.transitionProbabilityValueAt
          framework.initialOutcome framework.finalOutcome
            .measuredAlternatives =
        ((framework.intermediateAlternatives.map fun b =>
          framework.transitionProbabilityValueAt
              framework.initialOutcome b .measuredAlternatives *
            framework.transitionProbabilityValueAt
              b framework.finalOutcome .measuredAlternatives).sum) := by
  rcases alternatives with ⟨setup, _coherent, measured, _distinction⟩
  rcases measured setup with ⟨_performed, _disturbance, sum⟩
  simpa [measuredProbabilitySumCalculatedAt] using sum

/-! ## The two path postulates, journal pp. 370-373 -/

/--
Journal p. 371, equation (9): the selected regional probability amplitude is
the time-slicing limit of the integral over equal-weight path contributions
in the selected path region.
-/
def EquationNineTimeSlicedRegionalAmplitudeFormulaAt
    (framework : Framework T) : Prop :=
  let regime := Regime.finiteTimePathSum
  framework.amplitudeValueAt framework.totalAmplitude regime =
    framework.timeSliceLimitValueAt
      (fun partition =>
        framework.pathRegionIntegralValueAt
          (fun path =>
            framework.pathContributionValueAt
              framework.pathContribution partition path regime)
          framework.selectedPathRegion partition regime)
      regime

/--
Journal p. 371, second postulate: at every time slicing, every path
contribution has a common partition-dependent normalization magnitude and the
explicit phase exp(i S[path] / hbar).
-/
def ActionPhaseContributionFormulaAt
    (framework : Framework T) : Prop :=
  let regime := Regime.finiteTimePathSum
  let hbar := framework.planckConstantValueAt regime
  0 < hbar ∧
    ∀ partition : T.Partition,
      framework.pathNormalizationValueAt partition regime ≠ 0 ∧
        ∀ path : T.Path,
          framework.pathContributionValueAt
              framework.pathContribution partition path regime =
            framework.pathNormalizationValueAt partition regime *
              Complex.exp
                (Complex.I *
                  ((framework.actionValueAt
                      framework.localAction path regime : Complex) /
                    (hbar : Complex)))

/--
Journal p. 372, equation (10): for every time slicing, the selected local
action along a path is the sum of the actions of its successive classical
segments.
-/
def EquationTenSegmentedActionFormulaAt
    (framework : Framework T) : Prop :=
  let regime := Regime.finiteTimePathSum
  ∀ partition : T.Partition,
    ∀ path : T.Path,
      framework.actionValueAt framework.localAction path regime =
        framework.segmentedActionSumValueAt
          framework.localAction partition path regime

/--
Journal p. 372, equation (11): each segment action is the minimum classical
Lagrangian time integral between its endpoint configurations. The minimization
and integral remain explicit imported mathematics.
-/
def EquationElevenClassicalSegmentActionFormulaAt
    (framework : Framework T) : Prop :=
  let regime := Regime.finiteTimePathSum
  ∀ initial final : T.Configuration,
    framework.segmentActionValueAt
        framework.localAction initial final regime =
      framework.minimalClassicalSegmentActionValueAt
        framework.lagrangian initial final regime

/--
Journal p. 372, equation (12): combining the regional path sum with the
action-phase contribution and equation (10) gives the normalized exponential
path integral. The selected normalization value represents the aggregate
product of the paper's repeated (1/A) factors; the limit and regional
integral remain imported mathematics.
-/
def EquationTwelveNormalizedPathAmplitudeFormulaAt
    (framework : Framework T) : Prop :=
  let regime := Regime.finiteTimePathSum
  let hbar := framework.planckConstantValueAt regime
  0 < hbar ∧
    framework.amplitudeValueAt framework.totalAmplitude regime =
      framework.timeSliceLimitValueAt
        (fun partition =>
          framework.pathRegionIntegralValueAt
            (fun path =>
              framework.pathNormalizationValueAt partition regime *
                Complex.exp
                  (Complex.I *
                    ((framework.segmentedActionSumValueAt
                        framework.localAction partition path regime :
                        Complex) /
                      (hbar : Complex))))
            framework.selectedPathRegion partition regime)
        regime

def PathPostulateSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .finiteTimePathSum ∧
    framework.quantumSystemAt framework.system .finiteTimePathSum ∧
      framework.idealPathRegionMeasurementAt
          framework.finalMeasurement framework.selectedPathRegion
            framework.system .finiteTimePathSum ∧
        framework.partitionDefinesPathAlternativesAt
            framework.timePartition framework.selectedPathRegion
              framework.system .finiteTimePathSum ∧
          framework.pathConnectsEndpointConfigurationsAt
              framework.representativePath framework.initialConfiguration
                framework.finalConfiguration framework.system
                  .finiteTimePathSum ∧
            framework.intermediateConfigurationsIntegratedAt
                framework.timePartition framework.intermediateConfiguration
                  framework.system .finiteTimePathSum ∧
              framework.finiteTimeRestrictionAt
                framework.timePartition framework.system .finiteTimePathSum

def PathSuperpositionCalculation (framework : Framework T) : Prop :=
  framework.EstablishedAlternativeSuperposition ->
    framework.PathPostulateSetup ->
      framework.pathContributionsSummedOverRegionAt
          framework.totalAmplitude framework.pathContribution
            framework.selectedPathRegion framework.timePartition
              framework.system .finiteTimePathSum ∧
        framework.totalAmplitudeConnectsEndpointConfigurationsAt
            framework.totalAmplitude framework.initialConfiguration
              framework.finalConfiguration framework.system
                .finiteTimePathSum ∧
          framework.pathSumNormalizationSelectedAt
            framework.timePartition framework.totalAmplitude framework.system
              .finiteTimePathSum ∧
            framework.EquationNineTimeSlicedRegionalAmplitudeFormulaAt

def ActionPhasePostulate (framework : Framework T) : Prop :=
  framework.PathPostulateSetup ->
    framework.pathContributionEqualMagnitudeAt
        framework.pathContribution framework.representativePath
          framework.system .finiteTimePathSum ∧
      framework.pathActionCalculatedAt
          framework.localAction framework.lagrangian
            framework.representativePath framework.system .finiteTimePathSum ∧
        framework.pathContributionHasActionPhaseAt
          framework.pathContribution framework.localAction
            framework.representativePath framework.system .finiteTimePathSum ∧
          framework.ActionPhaseContributionFormulaAt ∧
            framework.EquationTenSegmentedActionFormulaAt ∧
              framework.EquationElevenClassicalSegmentActionFormulaAt

/--
Journal p. 372 explicitly describes equation (12) as a new calculation:
combine the two path postulates and use equation (10). Equation (11) remains
the separate definition of each segment action, rather than an unmentioned
premise of this combination step.
-/
def CombinedPathAmplitudeCalculation (framework : Framework T) : Prop :=
  framework.PathPostulateSetup ->
    framework.EquationNineTimeSlicedRegionalAmplitudeFormulaAt ->
      framework.ActionPhaseContributionFormulaAt ->
        framework.EquationTenSegmentedActionFormulaAt ->
          framework.EquationTwelveNormalizedPathAmplitudeFormulaAt

def PathProbabilityInterpretation (framework : Framework T) : Prop :=
  framework.PathPostulateSetup ->
    framework.pathContributionsSummedOverRegionAt
        framework.totalAmplitude framework.pathContribution
          framework.selectedPathRegion framework.timePartition
            framework.system .finiteTimePathSum ->
      framework.pathRegionProbabilityInterpretedAt
        framework.pathProbability framework.totalAmplitude
          framework.selectedPathRegion framework.finalMeasurement
            framework.system .finiteTimePathSum

def EstablishedPathAmplitudePostulates (framework : Framework T) : Prop :=
  framework.EstablishedAlternativeSuperposition ∧
    framework.PathPostulateSetup ∧
      framework.PathSuperpositionCalculation ∧
        framework.ActionPhasePostulate ∧
          framework.CombinedPathAmplitudeCalculation ∧
            framework.PathProbabilityInterpretation ∧
              framework.pathContributionHasActionPhaseAt
                  framework.pathContribution framework.localAction
                    framework.representativePath framework.system
                      .finiteTimePathSum ∧
                framework.pathContributionsSummedOverRegionAt
                    framework.totalAmplitude framework.pathContribution
                      framework.selectedPathRegion framework.timePartition
                        framework.system .finiteTimePathSum ∧
                  framework.pathRegionProbabilityInterpretedAt
                    framework.pathProbability framework.totalAmplitude
                      framework.selectedPathRegion framework.finalMeasurement
                        framework.system .finiteTimePathSum ∧
                  framework.EquationNineTimeSlicedRegionalAmplitudeFormulaAt ∧
                    framework.ActionPhaseContributionFormulaAt ∧
                      framework.EquationTenSegmentedActionFormulaAt ∧
                        framework.EquationElevenClassicalSegmentActionFormulaAt ∧
                          framework.EquationTwelveNormalizedPathAmplitudeFormulaAt

theorem two_postulates_establish_path_region_probability_amplitude
    (framework : Framework T)
    (alternatives : framework.EstablishedAlternativeSuperposition)
    (setup : framework.PathPostulateSetup)
    (superposition : framework.PathSuperpositionCalculation)
    (phase : framework.ActionPhasePostulate)
    (combination : framework.CombinedPathAmplitudeCalculation)
    (interpretation : framework.PathProbabilityInterpretation) :
    framework.EstablishedPathAmplitudePostulates := by
  rcases superposition alternatives setup with
    ⟨summed, _endpointAmplitude, _normalization, equationNine⟩
  rcases phase setup with
    ⟨_equalMagnitude, _actionCalculated, phased, actionPhaseFormula,
      equationTen, equationEleven⟩
  have equationTwelve :=
    combination setup equationNine actionPhaseFormula equationTen
  exact
    ⟨alternatives, setup, superposition, phase, combination, interpretation,
      phased, summed, interpretation setup summed, equationNine,
      actionPhaseFormula, equationTen, equationEleven, equationTwelve⟩

theorem path_postulates_retain_equation_nine
    (framework : Framework T)
    (paths : framework.EstablishedPathAmplitudePostulates) :
    framework.EquationNineTimeSlicedRegionalAmplitudeFormulaAt := by
  rcases paths with
    ⟨_alternatives, _setup, _superposition, _phase, _combination,
      _interpretation,
      _phased, _summed, _probability, equationNine, _actionPhaseFormula,
      _equationTen, _equationEleven, _equationTwelve⟩
  exact equationNine

theorem path_postulates_retain_action_phase_exponential
    (framework : Framework T)
    (paths : framework.EstablishedPathAmplitudePostulates) :
    framework.ActionPhaseContributionFormulaAt := by
  rcases paths with
    ⟨_alternatives, _setup, _superposition, _phase, _combination,
      _interpretation,
      _phased, _summed, _probability, _equationNine, actionPhaseFormula,
      _equationTen, _equationEleven, _equationTwelve⟩
  exact actionPhaseFormula

theorem path_postulates_retain_equation_ten
    (framework : Framework T)
    (paths : framework.EstablishedPathAmplitudePostulates) :
    framework.EquationTenSegmentedActionFormulaAt := by
  rcases paths with
    ⟨_alternatives, _setup, _superposition, _phase, _combination,
      _interpretation,
      _phased, _summed, _probability, _equationNine, _actionPhaseFormula,
      equationTen, _equationEleven, _equationTwelve⟩
  exact equationTen

theorem path_postulates_retain_equation_eleven
    (framework : Framework T)
    (paths : framework.EstablishedPathAmplitudePostulates) :
    framework.EquationElevenClassicalSegmentActionFormulaAt := by
  rcases paths with
    ⟨_alternatives, _setup, _superposition, _phase, _combination,
      _interpretation,
      _phased, _summed, _probability, _equationNine, _actionPhaseFormula,
      _equationTen, equationEleven, _equationTwelve⟩
  exact equationEleven

theorem path_postulates_retain_equation_twelve
    (framework : Framework T)
    (paths : framework.EstablishedPathAmplitudePostulates) :
    framework.EquationTwelveNormalizedPathAmplitudeFormulaAt := by
  rcases paths with
    ⟨_alternatives, _setup, _superposition, _phase, _combination,
      _interpretation, _phased, _summed, _probability, _equationNine,
      _actionPhaseFormula, _equationTen, _equationEleven, equationTwelve⟩
  exact equationTwelve

/-! ## Past/future factorization and wave function, journal pp. 373-375 -/

def WaveFunctionSetup (framework : Framework T) : Prop :=
  framework.validity.validAt
    framework.system .waveFunctionFactorization ∧
    framework.actionAdditiveOverPartitionAt
        framework.localAction framework.timePartition
          framework.representativePath framework.system
            .waveFunctionFactorization ∧
      framework.intermediateConfigurationsIntegratedAt
        framework.timePartition framework.intermediateConfiguration
          framework.system .waveFunctionFactorization

def WaveFunctionFactorizationCalculation
    (framework : Framework T) : Prop :=
  framework.EstablishedPathAmplitudePostulates ->
    framework.WaveFunctionSetup ->
      framework.contributionFactorizesOverSegmentsAt
          framework.pathContribution framework.timePartition
            framework.representativePath framework.system
              .waveFunctionFactorization ∧
        framework.pastFuturePathSumFactorizedAt
            framework.totalAmplitude framework.timePartition
              framework.intermediateConfiguration framework.system
                .waveFunctionFactorization ∧
          framework.waveFunctionDefinedFromPastAt
              framework.pastWaveFunction framework.totalAmplitude
                framework.intermediateConfiguration framework.preparedState
                  framework.system .waveFunctionFactorization ∧
            framework.futureExperimentFunctionDefinedAt
              framework.futureWaveFunction framework.totalAmplitude
                framework.intermediateConfiguration framework.finalMeasurement
                  framework.system .waveFunctionFactorization

def WaveFunctionPredictionBridge (framework : Framework T) : Prop :=
  framework.EstablishedPathAmplitudePostulates ->
    framework.WaveFunctionSetup ->
      framework.waveFunctionDefinedFromPastAt
          framework.pastWaveFunction framework.totalAmplitude
            framework.intermediateConfiguration framework.preparedState
              framework.system .waveFunctionFactorization ->
        framework.pastFuturePathSumFactorizedAt
            framework.totalAmplitude framework.timePartition
              framework.intermediateConfiguration framework.system
                .waveFunctionFactorization ->
          framework.waveFunctionSufficientForFuturePredictionsAt
            framework.pastWaveFunction framework.preparedState framework.system
              .waveFunctionFactorization ∧
            framework.recursivePropagationCalculatedAt
              framework.pastWaveFunction framework.pathContribution
                framework.timePartition framework.system
                  .waveFunctionFactorization

def EstablishedWaveFunctionFactorization
    (framework : Framework T) : Prop :=
  framework.EstablishedPathAmplitudePostulates ∧
    framework.WaveFunctionSetup ∧
      framework.WaveFunctionFactorizationCalculation ∧
        framework.WaveFunctionPredictionBridge ∧
          framework.waveFunctionSufficientForFuturePredictionsAt
              framework.pastWaveFunction framework.preparedState
                framework.system .waveFunctionFactorization ∧
            framework.recursivePropagationCalculatedAt
              framework.pastWaveFunction framework.pathContribution
                framework.timePartition framework.system
                  .waveFunctionFactorization

theorem additive_action_factorization_defines_predictive_wave_function
    (framework : Framework T)
    (paths : framework.EstablishedPathAmplitudePostulates)
    (setup : framework.WaveFunctionSetup)
    (calculation : framework.WaveFunctionFactorizationCalculation)
    (bridge : framework.WaveFunctionPredictionBridge) :
    framework.EstablishedWaveFunctionFactorization := by
  rcases calculation paths setup with ⟨_factorized, split, past, _future⟩
  rcases bridge paths setup past split with ⟨sufficient, recursive⟩
  exact ⟨paths, setup, calculation, bridge, sufficient, recursive⟩

/-! ## Scoped equivalence with Schroedinger evolution, pp. 374-377 -/

/--
The real/complex readout is attached to Feynman's selected system,
Lagrangian, wave function, local action, time partition, and normalization.
The one-dimensional scalar-potential scope is explicit because equation (22)
is not the general vector-potential approximation discussed later on p. 376.
-/
def ShortTimeSchrodingerFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : Framework T) : Prop :=
  let readout := framework.shortTimeSchrodingerFormulaReadout
  readout.planckConstantValue =
      framework.planckConstantValueAt .shortTimeQuadraticVelocity /\
    framework.formulaMassRepresentsAt readout.massValue framework.system /\
      framework.formulaTimeStepRepresentsAt
        readout.timeStepValue framework.timePartition /\
        framework.formulaScalarPotentialRepresentsAt
          readout.potentialValueAt framework.lagrangian framework.system /\
          framework.formulaWaveFunctionRepresentsAt
            readout.waveFunctionValueAt framework.pastWaveFunction
              framework.system /\
            framework.formulaTimeDerivativeRepresentsAt
              readout.timeDerivativeValueAt framework.pastWaveFunction
                framework.system /\
              framework.formulaPositionDerivativeRepresentsAt
                readout.positionDerivativeValueAt framework.pastWaveFunction
                  framework.system /\
                framework.formulaSecondPositionDerivativeRepresentsAt
                  readout.secondPositionDerivativeValueAt
                    framework.pastWaveFunction framework.system /\
                  framework.formulaShortTimeActionRepresentsAt
                    readout.shortTimeActionValueAt framework.localAction
                      framework.lagrangian framework.system /\
                    framework.formulaNormalizationRepresentsAt
                      readout.normalizationValue framework.timePartition
                        framework.totalAmplitude framework.system /\
                      framework.formulaRealLineIntegralRepresentsAt
                        readout.realLineIntegralValue framework.system /\
                        framework.formulaOneDimensionalScalarPotentialScopeAt
                          framework.lagrangian framework.system

/--
The phase-attached source formula for journal equations (18) and (22)-(30).
It retains both the paper-local representation bridge and the literal
first-order short-time equation logic.
-/
def ShortTimeSchrodingerSourceFormulaAt
    (framework : Framework T) : Prop :=
  framework.ShortTimeSchrodingerFormulaReadoutRepresentsSelectedPhysicsAt /\
    framework.shortTimeSchrodingerFormulaReadout.SourceFormulaAt

def SchrodingerEquivalenceSetup (framework : Framework T) : Prop :=
  framework.validity.validAt
    framework.system .shortTimeQuadraticVelocity ∧
    framework.lagrangianQuadraticInVelocityAt
        framework.lagrangian framework.system .shortTimeQuadraticVelocity ∧
      framework.shortTimeClassicalSegmentSelectedAt
        framework.representativePath framework.initialConfiguration
          framework.finalConfiguration framework.system
            .shortTimeQuadraticVelocity

def ShortTimeWaveCalculation (framework : Framework T) : Prop :=
  framework.EstablishedWaveFunctionFactorization ->
    framework.SchrodingerEquivalenceSetup ->
      framework.shortTimeActionApproximationCalculatedAt
          framework.localAction framework.lagrangian
            framework.initialConfiguration framework.finalConfiguration
              framework.system .shortTimeQuadraticVelocity ∧
        framework.shortTimeNormalizationCalculatedAt
            framework.timePartition framework.totalAmplitude framework.system
              .shortTimeQuadraticVelocity ∧
          framework.waveFunctionShortTimeExpansionCalculatedAt
            framework.pastWaveFunction framework.localAction framework.system
              .shortTimeQuadraticVelocity

def SchrodingerDerivation (framework : Framework T) : Prop :=
  framework.EstablishedWaveFunctionFactorization ->
    framework.SchrodingerEquivalenceSetup ->
      framework.shortTimeActionApproximationCalculatedAt
          framework.localAction framework.lagrangian
            framework.initialConfiguration framework.finalConfiguration
              framework.system .shortTimeQuadraticVelocity ->
        framework.waveFunctionShortTimeExpansionCalculatedAt
            framework.pastWaveFunction framework.localAction framework.system
              .shortTimeQuadraticVelocity ->
          framework.schrodingerEquationDerivedAt
              framework.schrodingerEquation framework.pastWaveFunction
                framework.lagrangian framework.system
                  .shortTimeQuadraticVelocity ∧
            framework.equivalenceScopeRetainedAt
              framework.schrodingerEquation framework.lagrangian
                framework.system .shortTimeQuadraticVelocity ∧
              framework.ShortTimeSchrodingerSourceFormulaAt

def EstablishedSchrodingerEquivalence (framework : Framework T) : Prop :=
  framework.EstablishedWaveFunctionFactorization ∧
    framework.SchrodingerEquivalenceSetup ∧
      framework.ShortTimeWaveCalculation ∧
        framework.SchrodingerDerivation ∧
          framework.schrodingerEquationDerivedAt
              framework.schrodingerEquation framework.pastWaveFunction
                framework.lagrangian framework.system
                  .shortTimeQuadraticVelocity ∧
            framework.equivalenceScopeRetainedAt
              framework.schrodingerEquation framework.lagrangian
                framework.system .shortTimeQuadraticVelocity ∧
              framework.ShortTimeSchrodingerSourceFormulaAt

theorem controlled_short_time_expansion_derives_schrodinger_equation
    (framework : Framework T)
    (wave : framework.EstablishedWaveFunctionFactorization)
    (setup : framework.SchrodingerEquivalenceSetup)
    (calculation : framework.ShortTimeWaveCalculation)
    (derivation : framework.SchrodingerDerivation) :
    framework.EstablishedSchrodingerEquivalence := by
  rcases calculation wave setup with ⟨action, _normalization, expansion⟩
  rcases derivation wave setup action expansion with
    ⟨equation, scope, sourceFormula⟩
  exact ⟨wave, setup, calculation, derivation, equation, scope, sourceFormula⟩

/--
The controlled short-time route retains Feynman's displayed recursion,
scalar-potential action, Gaussian/Taylor calculation, normalization, and
Schroedinger equation instead of leaving them behind a named derivation.
-/
theorem controlled_short_time_expansion_retains_source_formulas
    (framework : Framework T)
    (wave : framework.EstablishedWaveFunctionFactorization)
    (setup : framework.SchrodingerEquivalenceSetup)
    (calculation : framework.ShortTimeWaveCalculation)
    (derivation : framework.SchrodingerDerivation) :
    framework.ShortTimeSchrodingerSourceFormulaAt := by
  rcases calculation wave setup with ⟨action, _normalization, expansion⟩
  exact (derivation wave setup action expansion).2.2

/-! ## Finite-small-h approximation and h-to-zero limit, pp. 377-379 -/

/--
For finite but small Planck constant, Feynman only claims approximate
selection of the classical orbit by stationary phase.  This setup is kept
separate from the later h-to-zero limit that yields exact stationary action.
-/
def FiniteSmallPlanckSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .smallPlanckApproximation ∧
    framework.quantumSystemAt framework.system .smallPlanckApproximation ∧
      framework.planckConstantSmallAt
        framework.system .smallPlanckApproximation

def FiniteSmallPlanckStationaryPhaseCalculation
    (framework : Framework T) : Prop :=
  framework.EstablishedPathAmplitudePostulates ->
    framework.FiniteSmallPlanckSetup ->
      framework.nonstationaryPathPhasesNearlyCancelAt
          framework.totalAmplitude framework.timePartition framework.system
            .smallPlanckApproximation ∧
        framework.stationaryPhasePathCalculatedAt
          framework.representativePath framework.localAction
            framework.timePartition framework.system .smallPlanckApproximation

def FiniteSmallPlanckApproximationBridge
    (framework : Framework T) : Prop :=
  framework.EstablishedPathAmplitudePostulates ->
    framework.FiniteSmallPlanckSetup ->
      framework.stationaryPhasePathCalculatedAt
          framework.representativePath framework.localAction
            framework.timePartition framework.system
              .smallPlanckApproximation ->
        framework.approximatelyClassicalPathSelectedAt
          framework.representativePath framework.localAction framework.system
            .smallPlanckApproximation

def EstablishedFiniteSmallPlanckApproximation
    (framework : Framework T) : Prop :=
  framework.EstablishedPathAmplitudePostulates ∧
    framework.FiniteSmallPlanckSetup ∧
      framework.FiniteSmallPlanckStationaryPhaseCalculation ∧
        framework.FiniteSmallPlanckApproximationBridge ∧
          framework.nonstationaryPathPhasesNearlyCancelAt
              framework.totalAmplitude framework.timePartition framework.system
                .smallPlanckApproximation ∧
            framework.stationaryPhasePathCalculatedAt
              framework.representativePath framework.localAction
                framework.timePartition framework.system
                  .smallPlanckApproximation ∧
              framework.approximatelyClassicalPathSelectedAt
                framework.representativePath framework.localAction
                  framework.system .smallPlanckApproximation

theorem finite_small_planck_stationary_phase_selects_approximate_classical_path
    (framework : Framework T)
    (paths : framework.EstablishedPathAmplitudePostulates)
    (setup : framework.FiniteSmallPlanckSetup)
    (calculation : framework.FiniteSmallPlanckStationaryPhaseCalculation)
    (bridge : framework.FiniteSmallPlanckApproximationBridge) :
    framework.EstablishedFiniteSmallPlanckApproximation := by
  rcases calculation paths setup with ⟨cancellation, stationary⟩
  exact
    ⟨paths, setup, calculation, bridge, cancellation, stationary,
      bridge paths setup stationary⟩

def ClassicalLimitSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .classicalLimit ∧
    framework.quantumSystemAt framework.system .classicalLimit ∧
      framework.planckConstantTendsToZeroAt framework.system .classicalLimit

def ClassicalStationaryPhaseCalculation (framework : Framework T) : Prop :=
  framework.EstablishedPathAmplitudePostulates ->
    framework.ClassicalLimitSetup ->
      framework.nonstationaryPathPhasesCancelInLimitAt
          framework.totalAmplitude framework.timePartition framework.system
            .classicalLimit ∧
        framework.stationaryPhasePathCalculatedAt
          framework.representativePath framework.localAction
            framework.timePartition framework.system .classicalLimit

def ClassicalActionBridge (framework : Framework T) : Prop :=
  framework.EstablishedPathAmplitudePostulates ->
    framework.ClassicalLimitSetup ->
      framework.stationaryPhasePathCalculatedAt
          framework.representativePath framework.localAction
            framework.timePartition framework.system .classicalLimit ->
        framework.stationaryPhaseMeansStationaryActionAt
            framework.representativePath framework.localAction framework.system
              .classicalLimit ∧
          framework.classicalEquationOfMotionRecoveredAt
            framework.representativePath framework.lagrangian framework.system
              .classicalLimit

def ClassicalRecoveryExactnessBridge (framework : Framework T) : Prop :=
  framework.FiniteSmallPlanckSetup ->
    framework.nonstationaryPathPhasesNearlyCancelAt
        framework.totalAmplitude framework.timePartition framework.system
          .smallPlanckApproximation ->
      ¬framework.quantumPathSumExactlyReplacedByClassicalPathAt
        framework.totalAmplitude framework.representativePath
          framework.system .smallPlanckApproximation

def EstablishedClassicalLimit (framework : Framework T) : Prop :=
  framework.EstablishedPathAmplitudePostulates ∧
    framework.ClassicalLimitSetup ∧
      framework.ClassicalStationaryPhaseCalculation ∧
        framework.ClassicalActionBridge ∧
          framework.planckConstantTendsToZeroAt
              framework.system .classicalLimit ∧
            framework.nonstationaryPathPhasesCancelInLimitAt
              framework.totalAmplitude framework.timePartition framework.system
                .classicalLimit ∧
              framework.stationaryPhasePathCalculatedAt
                framework.representativePath framework.localAction
                  framework.timePartition framework.system .classicalLimit ∧
                framework.stationaryPhaseMeansStationaryActionAt
                  framework.representativePath framework.localAction
                    framework.system .classicalLimit ∧
                  framework.classicalEquationOfMotionRecoveredAt
                    framework.representativePath framework.lagrangian
                      framework.system .classicalLimit

theorem stationary_path_phase_recovers_classical_equations
    (framework : Framework T)
    (paths : framework.EstablishedPathAmplitudePostulates)
    (setup : framework.ClassicalLimitSetup)
    (calculation : framework.ClassicalStationaryPhaseCalculation)
    (bridge : framework.ClassicalActionBridge) :
    framework.EstablishedClassicalLimit := by
  rcases calculation paths setup with ⟨cancellation, stationary⟩
  rcases bridge paths setup stationary with ⟨identification, recovered⟩
  exact
    ⟨paths, setup, calculation, bridge, setup.2.2, cancellation,
      stationary, identification, recovered⟩

/--
Feynman's finite-small-h stationary-phase route directly realizes controlled
structural recovery.  It establishes approximate classical-path selection,
not the exact h-to-zero stationary-action conclusion.
-/
def toClassicalRecoveryContext
    (framework : Framework T) :
    ClassicalRecoveryContext T.Amplitude T.Path Regime Regime where
  classicalDescriptionOf := fun _amplitude => framework.representativePath
  quantumDescriptionValidAt := fun amplitude regime =>
    amplitude = framework.totalAmplitude ∧
      regime = .smallPlanckApproximation ∧
        framework.EstablishedPathAmplitudePostulates ∧
          framework.validity.validAt framework.system regime ∧
            framework.quantumSystemAt framework.system regime
  controlConditionAt := fun amplitude quantumRegime classicalRegime =>
    amplitude = framework.totalAmplitude ∧
      quantumRegime = .smallPlanckApproximation ∧
        classicalRegime = .smallPlanckApproximation ∧
          framework.planckConstantSmallAt framework.system quantumRegime
  recoveryCalculationAt :=
    fun amplitude classicalPath quantumRegime classicalRegime =>
      amplitude = framework.totalAmplitude ∧
        classicalPath = framework.representativePath ∧
          quantumRegime = .smallPlanckApproximation ∧
            classicalRegime = .smallPlanckApproximation ∧
              framework.nonstationaryPathPhasesNearlyCancelAt
                  framework.totalAmplitude framework.timePartition
                    framework.system quantumRegime ∧
                framework.stationaryPhasePathCalculatedAt
                    classicalPath framework.localAction framework.timePartition
                      framework.system quantumRegime
  classicalBehaviorAt := fun classicalPath classicalRegime =>
    classicalPath = framework.representativePath ∧
      framework.approximatelyClassicalPathSelectedAt
        classicalPath framework.localAction framework.system classicalRegime

theorem established_stationary_phase_realizes_controlled_classical_recovery
    (framework : Framework T)
    (finiteSmall : framework.EstablishedFiniteSmallPlanckApproximation) :
    framework.toClassicalRecoveryContext.EstablishedAt
      framework.totalAmplitude .smallPlanckApproximation
        .smallPlanckApproximation := by
  rcases finiteSmall with
    ⟨paths, setup, calculation, bridge, cancellation, stationary,
      _approximate⟩
  apply applicable_route_establishes_controlled_classical_recovery
  refine ⟨?_, ?_, ?_⟩
  · exact
      ⟨⟨rfl, rfl, paths, setup.1, setup.2.1⟩,
        rfl, rfl, rfl, setup.2.2⟩
  · exact ⟨rfl, rfl, rfl, rfl, cancellation, stationary⟩
  · intro _contextSetup contextCalculation
    rcases contextCalculation with
      ⟨_amplitude, _path, _quantumRegime, _classicalRegime,
        _cancel, selectedStationary⟩
    exact ⟨rfl, bridge paths setup selectedStationary⟩

def toClassicalRecoveryExactnessContext
    (framework : Framework T) :
    ClassicalRecoveryExactnessContext
      T.Amplitude T.Path Regime Regime where
  toClassicalRecoveryContext := framework.toClassicalRecoveryContext
  exactClassicalReplacementAt :=
    fun amplitude classicalPath quantumRegime classicalRegime =>
      amplitude = framework.totalAmplitude ∧
        classicalPath = framework.representativePath ∧
          quantumRegime = .smallPlanckApproximation ∧
            classicalRegime = .smallPlanckApproximation ∧
              framework.quantumPathSumExactlyReplacedByClassicalPathAt
                amplitude classicalPath framework.system quantumRegime

def EffectiveClassicalRecoveryResult (framework : Framework T) : Prop :=
  framework.toClassicalRecoveryExactnessContext.EffectiveButNotExactAt
    framework.totalAmplitude .smallPlanckApproximation
      .smallPlanckApproximation

theorem stationary_phase_realizes_effective_but_not_exact_classical_recovery
    (framework : Framework T)
    (finiteSmall : framework.EstablishedFiniteSmallPlanckApproximation)
    (exactnessBridge : framework.ClassicalRecoveryExactnessBridge) :
    framework.toClassicalRecoveryExactnessContext.EffectiveButNotExactAt
      framework.totalAmplitude .smallPlanckApproximation
        .smallPlanckApproximation := by
  apply
    controlled_recovery_and_failed_exact_replacement_establish_effective_classicality
  · exact
      framework
        |>.established_stationary_phase_realizes_controlled_classical_recovery
          finiteSmall
  · intro exactReplacement
    rcases exactReplacement with
      ⟨_amplitude, _path, _quantumRegime, _classicalRegime, exact⟩
    exact
      (exactnessBridge finiteSmall.2.1
        finiteSmall.2.2.2.2.1) exact

/-! ## Transition elements and dynamical operator consequences, pp. 379-384 -/

def TransitionElementSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .transitionElements ∧
    framework.quantumSystemAt framework.system .transitionElements ∧
      framework.transitionElementDefinedAt
        framework.transitionElement framework.transitionFunctional
          framework.preparedState framework.finalMeasurement framework.system
            .transitionElements ∧
        framework.actionVariationDefinesObservableFunctionalAt
          framework.transitionFunctional framework.localAction framework.system
            .transitionElements

def TransitionElementCalculation (framework : Framework T) : Prop :=
  framework.EstablishedPathAmplitudePostulates ->
    framework.TransitionElementSetup ->
      framework.integrationByPartsIdentityCalculatedAt
          framework.transitionFunctional framework.localAction
            framework.transitionElement framework.system .transitionElements ∧
        framework.newtonEquationDerivedAt
            framework.newtonOperatorEquation framework.transitionElement
              framework.system .transitionElements ∧
          framework.commutationRelationDerivedAt
            framework.commutatorEquation framework.transitionElement
              framework.system .transitionElements

def DisplacementFunctionalCalculation (framework : Framework T) : Prop :=
  framework.EstablishedPathAmplitudePostulates ->
    framework.TransitionElementSetup ->
      framework.timeDisplacementDefinesHamiltonianAt
          framework.hamiltonianFunctional framework.localAction
            framework.system .transitionElements ∧
        framework.spaceDisplacementDefinesMomentumAt
          framework.momentumFunctional framework.localAction framework.system
            .transitionElements

def EstablishedTransitionElementDynamics
    (framework : Framework T) : Prop :=
  framework.EstablishedPathAmplitudePostulates ∧
    framework.TransitionElementSetup ∧
      framework.TransitionElementCalculation ∧
        framework.DisplacementFunctionalCalculation ∧
          framework.integrationByPartsIdentityCalculatedAt
            framework.transitionFunctional framework.localAction
              framework.transitionElement framework.system
                .transitionElements ∧
            framework.newtonEquationDerivedAt
                framework.newtonOperatorEquation framework.transitionElement
                  framework.system .transitionElements ∧
              framework.commutationRelationDerivedAt
                  framework.commutatorEquation framework.transitionElement
                    framework.system .transitionElements ∧
                framework.timeDisplacementDefinesHamiltonianAt
                    framework.hamiltonianFunctional framework.localAction
                      framework.system .transitionElements ∧
                  framework.spaceDisplacementDefinesMomentumAt
                    framework.momentumFunctional framework.localAction
                      framework.system .transitionElements

theorem action_variation_yields_transition_element_dynamics
    (framework : Framework T)
    (paths : framework.EstablishedPathAmplitudePostulates)
    (setup : framework.TransitionElementSetup)
    (calculation : framework.TransitionElementCalculation)
    (displacements : framework.DisplacementFunctionalCalculation) :
    framework.EstablishedTransitionElementDynamics := by
  rcases calculation paths setup with ⟨parts, newton, commutator⟩
  rcases displacements paths setup with ⟨hamiltonian, momentum⟩
  exact
    ⟨paths, setup, calculation, displacements, parts, newton,
      commutator, hamiltonian, momentum⟩

/--
Feynman's journal pp. 380-383 route does not jump straight from a named
transition element to Newton, commutator, Hamiltonian, and momentum
consequences. The integration-by-parts identity remains the calculation that
connects action variation to those later operator statements.
-/
theorem transition_element_dynamics_retains_variation_and_displacement_routes
    (framework : Framework T)
    (dynamics : framework.EstablishedTransitionElementDynamics) :
    framework.integrationByPartsIdentityCalculatedAt
        framework.transitionFunctional framework.localAction
          framework.transitionElement framework.system .transitionElements ∧
      framework.newtonEquationDerivedAt
        framework.newtonOperatorEquation framework.transitionElement
          framework.system .transitionElements ∧
      framework.commutationRelationDerivedAt
        framework.commutatorEquation framework.transitionElement
          framework.system .transitionElements ∧
      framework.timeDisplacementDefinesHamiltonianAt
        framework.hamiltonianFunctional framework.localAction
          framework.system .transitionElements ∧
      framework.spaceDisplacementDefinesMomentumAt
        framework.momentumFunctional framework.localAction
          framework.system .transitionElements :=
  dynamics.2.2.2.2

/-! ## Nonlocal-action extension, journal pp. 384-385 -/

def NonlocalActionSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .nonlocalAction ∧
    framework.actionCouplesDifferentTimesAt
        framework.nonlocalAction framework.representativePath framework.system
          .nonlocalAction ∧
      framework.actionNotSegmentAdditiveAt
        framework.nonlocalAction framework.timePartition framework.system
          .nonlocalAction

def NonlocalActionAssessment (framework : Framework T) : Prop :=
  framework.EstablishedPathAmplitudePostulates ->
    framework.NonlocalActionSetup ->
      framework.intermediateWaveFunctionUnavailableAt
          framework.nonlocalAction framework.system .nonlocalAction ∧
        framework.transitionAmplitudeStillDefinedAt
            framework.totalAmplitude framework.nonlocalAction
              framework.selectedPathRegion framework.system .nonlocalAction ∧
          framework.nonlocalGeneralizationQualifiedAt
            framework.nonlocalAction framework.system .nonlocalAction

def EstablishedNonlocalActionGeneralization
    (framework : Framework T) : Prop :=
  framework.EstablishedPathAmplitudePostulates ∧
    framework.NonlocalActionSetup ∧
      framework.NonlocalActionAssessment ∧
        framework.intermediateWaveFunctionUnavailableAt
            framework.nonlocalAction framework.system .nonlocalAction ∧
          framework.transitionAmplitudeStillDefinedAt
            framework.totalAmplitude framework.nonlocalAction
              framework.selectedPathRegion framework.system .nonlocalAction ∧
            framework.nonlocalGeneralizationQualifiedAt
              framework.nonlocalAction framework.system .nonlocalAction

theorem nonadditive_action_retains_transition_amplitude_without_wave_function
    (framework : Framework T)
    (paths : framework.EstablishedPathAmplitudePostulates)
    (setup : framework.NonlocalActionSetup)
    (assessment : framework.NonlocalActionAssessment) :
    framework.EstablishedNonlocalActionGeneralization := by
  rcases assessment paths setup with ⟨noWave, amplitude, qualified⟩
  exact ⟨paths, setup, assessment, noWave, amplitude, qualified⟩

theorem nonlocal_action_result_retains_qualified_generalization_scope
    (framework : Framework T)
    (result : framework.EstablishedNonlocalActionGeneralization) :
    framework.intermediateWaveFunctionUnavailableAt
        framework.nonlocalAction framework.system .nonlocalAction ∧
      framework.transitionAmplitudeStillDefinedAt
        framework.totalAmplitude framework.nonlocalAction
          framework.selectedPathRegion framework.system .nonlocalAction ∧
      framework.nonlocalGeneralizationQualifiedAt
        framework.nonlocalAction framework.system .nonlocalAction :=
  result.2.2.2

/-! ## Elimination of oscillator coordinates, journal pp. 385-386 -/

def OscillatorEliminationSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .oscillatorElimination ∧
    framework.quantumSystemAt framework.system .oscillatorElimination ∧
      framework.oscillatorInteractionQuadraticAt
        framework.fieldOscillator framework.system .oscillatorElimination

def OscillatorEliminationCalculation (framework : Framework T) : Prop :=
  framework.EstablishedNonlocalActionGeneralization ->
    framework.OscillatorEliminationSetup ->
      framework.oscillatorGaussianIntegrationCalculatedAt
          framework.fieldOscillator framework.localAction framework.system
            .oscillatorElimination ∧
        framework.oscillatorCoordinatesEliminatedAt
            framework.fieldOscillator framework.system
              .oscillatorElimination ∧
          framework.influenceFunctionalCalculatedAt
            framework.influenceFunctional framework.fieldOscillator
              framework.representativePath framework.system
                .oscillatorElimination

def ElectromagneticExtension (framework : Framework T) : Prop :=
  framework.EstablishedNonlocalActionGeneralization ->
    framework.OscillatorEliminationSetup ->
      framework.influenceFunctionalCalculatedAt
          framework.influenceFunctional framework.fieldOscillator
            framework.representativePath framework.system
              .oscillatorElimination ->
        framework.electromagneticOscillatorEliminationIndicatedAt
          framework.influenceFunctional framework.system
            .oscillatorElimination

def EstablishedOscillatorElimination (framework : Framework T) : Prop :=
  framework.EstablishedNonlocalActionGeneralization ∧
    framework.OscillatorEliminationSetup ∧
      framework.OscillatorEliminationCalculation ∧
        framework.ElectromagneticExtension ∧
          framework.oscillatorGaussianIntegrationCalculatedAt
            framework.fieldOscillator framework.localAction framework.system
              .oscillatorElimination ∧
            framework.oscillatorCoordinatesEliminatedAt
                framework.fieldOscillator framework.system
                  .oscillatorElimination ∧
              framework.influenceFunctionalCalculatedAt
                  framework.influenceFunctional framework.fieldOscillator
                    framework.representativePath framework.system
                      .oscillatorElimination ∧
                framework.electromagneticOscillatorEliminationIndicatedAt
                  framework.influenceFunctional framework.system
                    .oscillatorElimination

theorem gaussian_integration_eliminates_oscillator_coordinates
    (framework : Framework T)
    (nonlocal : framework.EstablishedNonlocalActionGeneralization)
    (setup : framework.OscillatorEliminationSetup)
    (calculation : framework.OscillatorEliminationCalculation)
    (extension : framework.ElectromagneticExtension) :
    framework.EstablishedOscillatorElimination := by
  rcases calculation nonlocal setup with ⟨gaussian, eliminated, influence⟩
  exact
    ⟨nonlocal, setup, calculation, extension, gaussian, eliminated,
      influence, extension nonlocal setup influence⟩

theorem oscillator_elimination_retains_gaussian_calculation
    (framework : Framework T)
    (result : framework.EstablishedOscillatorElimination) :
    framework.oscillatorGaussianIntegrationCalculatedAt
        framework.fieldOscillator framework.localAction framework.system
          .oscillatorElimination ∧
      framework.oscillatorCoordinatesEliminatedAt
        framework.fieldOscillator framework.system .oscillatorElimination ∧
      framework.influenceFunctionalCalculatedAt
        framework.influenceFunctional framework.fieldOscillator
          framework.representativePath framework.system
            .oscillatorElimination ∧
      framework.electromagneticOscillatorEliminationIndicatedAt
        framework.influenceFunctional framework.system .oscillatorElimination :=
  result.2.2.2.2

/-! ## Statistical mechanics and density matrices, journal pp. 386-387 -/

def StatisticalMechanicsSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .statisticalMechanics ∧
    framework.quantumSystemAt framework.system .statisticalMechanics

/--
The density-matrix expression has a primed and an unprimed history slot. The
selected path values are not required to be unequal: diagonal density-matrix
terms remain allowed, while the two integration-variable roles stay explicit.
-/
def DoubledHistoryRoleAssignment (framework : Framework T) : Prop :=
  framework.densityMatrixHistoryRoleAt
      framework.statisticalDensityMatrix .unprimed
        framework.representativePath framework.system .statisticalMechanics ∧
    framework.densityMatrixHistoryRoleAt
      framework.statisticalDensityMatrix .primed framework.comparisonPath
        framework.system .statisticalMechanics

/--
Feynman's density-matrix paragraph starts from the square of the transition
element, introduces two path histories, and replaces the one-history phase by
the action difference. This is a separate calculation from the earlier
single-history transition-element route.
-/
def StatisticalDensityMatrixCalculation (framework : Framework T) : Prop :=
  framework.EstablishedTransitionElementDynamics ->
    framework.StatisticalMechanicsSetup ->
      framework.DoubledHistoryRoleAssignment ∧
        framework.statisticalDensityMatrixFromSquaredTransitionElementAt
            framework.statisticalDensityMatrix framework.transitionElement
              framework.system .statisticalMechanics ∧
          framework.densityMatrixIntegratesTwoPathHistoriesAt
              framework.statisticalDensityMatrix framework.representativePath
                framework.comparisonPath framework.system
                  .statisticalMechanics ∧
            framework.densityMatrixHasActionDifferencePhaseAt
              framework.statisticalDensityMatrix framework.localAction
                framework.representativePath framework.comparisonPath
                  framework.system .statisticalMechanics

def EstablishedStatisticalDensityMatrix (framework : Framework T) : Prop :=
  framework.EstablishedTransitionElementDynamics ∧
    framework.StatisticalMechanicsSetup ∧
      framework.StatisticalDensityMatrixCalculation ∧
        framework.DoubledHistoryRoleAssignment ∧
          framework.statisticalDensityMatrixFromSquaredTransitionElementAt
              framework.statisticalDensityMatrix framework.transitionElement
                framework.system .statisticalMechanics ∧
            framework.densityMatrixIntegratesTwoPathHistoriesAt
                framework.statisticalDensityMatrix
                  framework.representativePath framework.comparisonPath
                    framework.system .statisticalMechanics ∧
              framework.densityMatrixHasActionDifferencePhaseAt
                framework.statisticalDensityMatrix framework.localAction
                  framework.representativePath framework.comparisonPath
                    framework.system .statisticalMechanics

theorem squared_transition_element_yields_two_history_density_matrix
    (framework : Framework T)
    (transition : framework.EstablishedTransitionElementDynamics)
    (setup : framework.StatisticalMechanicsSetup)
    (calculation : framework.StatisticalDensityMatrixCalculation) :
    framework.EstablishedStatisticalDensityMatrix := by
  rcases calculation transition setup with
    ⟨historyRoles, squared, histories, actionDifference⟩
  exact
    ⟨transition, setup, calculation, historyRoles, squared, histories,
      actionDifference⟩

theorem statistical_density_matrix_retains_doubled_history_roles
    (framework : Framework T)
    (result : framework.EstablishedStatisticalDensityMatrix) :
    framework.DoubledHistoryRoleAssignment :=
  result.2.2.2.1

/--
When the final oscillator state is unspecified, Feynman sums over final
oscillator states after passing to the two-history density-matrix expression.
The Gaussian elimination route alone does not contain this statistical sum.
-/
def UnspecifiedFinalOscillatorStateCalculation
    (framework : Framework T) : Prop :=
  framework.EstablishedOscillatorElimination ->
    framework.EstablishedStatisticalDensityMatrix ->
      framework.finalOscillatorStatesSummedAt
          framework.fieldOscillator framework.system .statisticalMechanics ∧
        framework.statisticalOscillatorEliminationUsesDensityMatrixAt
          framework.statisticalDensityMatrix framework.influenceFunctional
            framework.fieldOscillator framework.system .statisticalMechanics

def EstablishedStatisticalMechanics (framework : Framework T) : Prop :=
  framework.EstablishedOscillatorElimination ∧
    framework.EstablishedStatisticalDensityMatrix ∧
      framework.UnspecifiedFinalOscillatorStateCalculation ∧
        framework.finalOscillatorStatesSummedAt
            framework.fieldOscillator framework.system .statisticalMechanics ∧
          framework.statisticalOscillatorEliminationUsesDensityMatrixAt
            framework.statisticalDensityMatrix framework.influenceFunctional
              framework.fieldOscillator framework.system .statisticalMechanics

theorem unspecified_final_oscillator_state_uses_density_matrix_sum
    (framework : Framework T)
    (oscillators : framework.EstablishedOscillatorElimination)
    (densityMatrix : framework.EstablishedStatisticalDensityMatrix)
    (calculation :
      framework.UnspecifiedFinalOscillatorStateCalculation) :
    framework.EstablishedStatisticalMechanics := by
  rcases calculation oscillators densityMatrix with
    ⟨finalStateSum, statisticalElimination⟩
  exact
    ⟨oscillators, densityMatrix, calculation, finalStateSum,
      statisticalElimination⟩

theorem statistical_mechanics_result_retains_two_histories_and_final_state_sum
    (framework : Framework T)
    (result : framework.EstablishedStatisticalMechanics) :
    framework.densityMatrixIntegratesTwoPathHistoriesAt
        framework.statisticalDensityMatrix framework.representativePath
          framework.comparisonPath framework.system .statisticalMechanics ∧
      framework.densityMatrixHasActionDifferencePhaseAt
          framework.statisticalDensityMatrix framework.localAction
            framework.representativePath framework.comparisonPath
              framework.system .statisticalMechanics ∧
        framework.finalOscillatorStatesSummedAt
          framework.fieldOscillator framework.system .statisticalMechanics ∧
          framework.statisticalOscillatorEliminationUsesDensityMatrixAt
            framework.statisticalDensityMatrix framework.influenceFunctional
              framework.fieldOscillator framework.system
                .statisticalMechanics := by
  rcases result with
    ⟨_, densityMatrix, _, finalStateSum, statisticalElimination⟩
  rcases densityMatrix with
    ⟨_, _, _, _, _, histories, actionDifference⟩
  exact
    ⟨histories, actionDifference, finalStateSum, statisticalElimination⟩

theorem statistical_mechanics_result_retains_doubled_history_roles
    (framework : Framework T)
    (result : framework.EstablishedStatisticalMechanics) :
    framework.DoubledHistoryRoleAssignment :=
  result.2.1.2.2.2.1

/-! ## Formal spin and relativistic equations, journal pp. 386-387 -/

def FormalEquationExtensionSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .formalExtensions ∧
    framework.quantumSystemAt framework.system .formalExtensions

/--
The original vector-potential contribution and its Pauli-matrix replacement
occupy different formal roles. This records the replacement shape without
incorrectly requiring two evaluated contributions to be unequal in a
degenerate field configuration.
-/
def SpinInteractionRoleAssignment (framework : Framework T) : Prop :=
  framework.spinInteractionRoleAt framework.vectorPotentialInteraction
      .vectorPotential framework.system .formalExtensions ∧
    framework.spinInteractionRoleAt framework.spinInteraction
      .pauliMatrixReplacement framework.system .formalExtensions

/--
The Klein-Gordon Lagrangian and the Dirac-modified Lagrangian remain separate
formal roles even when the underlying Lagrangian type is opaque.
-/
def RelativisticLagrangianRoleAssignment (framework : Framework T) : Prop :=
  framework.relativisticLagrangianRoleAt framework.relativisticLagrangian
      .kleinGordon framework.system .formalExtensions ∧
    framework.relativisticLagrangianRoleAt framework.diracModifiedLagrangian
      .diracModified framework.system .formalExtensions

/--
Feynman's spin paragraph replaces the vector-potential interaction by a
Pauli-matrix-valued interaction. The matrix-valued path coefficient and
Pauli equation are outputs of that replacement, not consequences of merely
naming a spin matrix.
-/
def SpinFormalExtensionCalculation (framework : Framework T) : Prop :=
  framework.EstablishedPathAmplitudePostulates ->
    framework.FormalEquationExtensionSetup ->
      framework.SpinInteractionRoleAssignment ∧
        framework.vectorPotentialInteractionReplacedForSpinAt
            framework.vectorPotentialInteraction framework.spinInteraction
              framework.pauliSpinMatrix framework.system .formalExtensions ∧
          framework.pathCoefficientBecomesSpinMatrixAt
              framework.spinPathCoefficient framework.pauliSpinMatrix
                framework.system .formalExtensions ∧
            framework.pauliSpinEquationObtainedAt
              framework.pauliEquation framework.spinInteraction
                framework.pauliSpinMatrix framework.system .formalExtensions

/--
The relativistic paragraph introduces four-coordinate paths and a periodic
parameter dependence to obtain Klein-Gordon, then modifies the Lagrangian in
the spin-like way that directly yields the square of the usual Dirac
operator. These are formal constructions, whose physical status is assessed
separately below.
-/
def RelativisticFormalExtensionCalculation (framework : Framework T) : Prop :=
  framework.EstablishedPathAmplitudePostulates ->
    framework.FormalEquationExtensionSetup ->
      framework.RelativisticLagrangianRoleAssignment ∧
        framework.fourCoordinateParameterizedPathAt
            framework.relativisticPath framework.system .formalExtensions ∧
          framework.periodicParameterWaveFunctionAt
              framework.relativisticWaveFunction framework.relativisticPath
                framework.system .formalExtensions ∧
            framework.kleinGordonEquationObtainedAt
              framework.kleinGordonEquation
                framework.relativisticWaveFunction
                  framework.relativisticLagrangian framework.relativisticPath
                    framework.system .formalExtensions ∧
              framework.relativisticLagrangianModifiedForSpinAt
                framework.relativisticLagrangian
                  framework.diracModifiedLagrangian
                    framework.relativisticSpinOperator framework.system
                      .formalExtensions ∧
                framework.squaredDiracOperatorObtainedAt
                  framework.squaredDiracOperator
                    framework.diracModifiedLagrangian framework.system
                      .formalExtensions

def EstablishedFormalEquationExtensions (framework : Framework T) : Prop :=
  framework.EstablishedPathAmplitudePostulates ∧
    framework.FormalEquationExtensionSetup ∧
      framework.SpinFormalExtensionCalculation ∧
        framework.RelativisticFormalExtensionCalculation ∧
          framework.SpinInteractionRoleAssignment ∧
            framework.vectorPotentialInteractionReplacedForSpinAt
                framework.vectorPotentialInteraction framework.spinInteraction
                  framework.pauliSpinMatrix framework.system
                    .formalExtensions ∧
              framework.pathCoefficientBecomesSpinMatrixAt
                  framework.spinPathCoefficient framework.pauliSpinMatrix
                    framework.system .formalExtensions ∧
                framework.pauliSpinEquationObtainedAt
                  framework.pauliEquation framework.spinInteraction
                    framework.pauliSpinMatrix framework.system
                      .formalExtensions ∧
                  framework.RelativisticLagrangianRoleAssignment ∧
                    framework.fourCoordinateParameterizedPathAt
                      framework.relativisticPath framework.system
                        .formalExtensions ∧
                      framework.periodicParameterWaveFunctionAt
                        framework.relativisticWaveFunction
                          framework.relativisticPath framework.system
                            .formalExtensions ∧
                        framework.kleinGordonEquationObtainedAt
                          framework.kleinGordonEquation
                            framework.relativisticWaveFunction
                              framework.relativisticLagrangian
                                framework.relativisticPath framework.system
                                  .formalExtensions ∧
                          framework.relativisticLagrangianModifiedForSpinAt
                            framework.relativisticLagrangian
                              framework.diracModifiedLagrangian
                                framework.relativisticSpinOperator
                                  framework.system .formalExtensions ∧
                            framework.squaredDiracOperatorObtainedAt
                              framework.squaredDiracOperator
                                framework.diracModifiedLagrangian
                                  framework.system .formalExtensions

theorem path_formalism_yields_formal_pauli_and_relativistic_equations
    (framework : Framework T)
    (paths : framework.EstablishedPathAmplitudePostulates)
    (setup : framework.FormalEquationExtensionSetup)
    (spin : framework.SpinFormalExtensionCalculation)
    (relativistic : framework.RelativisticFormalExtensionCalculation) :
    framework.EstablishedFormalEquationExtensions := by
  rcases spin paths setup with
    ⟨spinRoles, spinReplacement, spinMatrix, pauli⟩
  rcases relativistic paths setup with
    ⟨relativisticRoles, fourPath, periodic, kleinGordon, diracModification,
      diracSquare⟩
  exact
    ⟨paths, setup, spin, relativistic, spinRoles, spinReplacement,
      spinMatrix, pauli, relativisticRoles, fourPath, periodic, kleinGordon,
      diracModification, diracSquare⟩

theorem formal_equation_extensions_retain_pauli_klein_gordon_and_squared_dirac
    (framework : Framework T)
    (result : framework.EstablishedFormalEquationExtensions) :
    framework.pauliSpinEquationObtainedAt
        framework.pauliEquation framework.spinInteraction
          framework.pauliSpinMatrix framework.system .formalExtensions ∧
      framework.kleinGordonEquationObtainedAt
        framework.kleinGordonEquation framework.relativisticWaveFunction
          framework.relativisticLagrangian framework.relativisticPath
            framework.system .formalExtensions ∧
        framework.squaredDiracOperatorObtainedAt
          framework.squaredDiracOperator framework.diracModifiedLagrangian
            framework.system .formalExtensions := by
  rcases result with
    ⟨_, _, _, _, _, _, _, pauli, _, _, _, kleinGordon, _, diracSquare⟩
  exact ⟨pauli, kleinGordon, diracSquare⟩

theorem formal_equation_extensions_retain_distinct_construction_roles
    (framework : Framework T)
    (result : framework.EstablishedFormalEquationExtensions) :
    framework.SpinInteractionRoleAssignment ∧
      framework.RelativisticLagrangianRoleAssignment := by
  rcases result with
    ⟨_, _, _, _, spinRoles, _, _, _, relativisticRoles, _, _, _, _, _⟩
  exact ⟨spinRoles, relativisticRoles⟩

/-! ## Explicit limitations and formal extensions, journal pp. 367, 384-387 -/

def ScopeAssessmentSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .formalExtensions ∧
    framework.quantumSystemAt framework.system .formalExtensions

def ScopeAssessment (framework : Framework T) : Prop :=
  framework.ScopeAssessmentSetup ->
    framework.functionalMeasureConstructionUnresolvedAt
        framework.selectedPathRegion framework.system .formalExtensions ∧
      framework.formulationInitiallyPositionMeasurementOnlyAt
          framework.system .formalExtensions ∧
        framework.unitaryInvarianceNotPhysicallyManifestAt
            framework.system .formalExtensions ∧
          framework.spinExtensionFormalOnlyAt
              framework.system .formalExtensions ∧
            framework.relativisticExtensionFormalOnlyAt
                framework.system .formalExtensions ∧
              framework.noFundamentallyNewPredictionsClaimedAt
                framework.system .formalExtensions

def EstablishedScopeAssessment (framework : Framework T) : Prop :=
  framework.ScopeAssessmentSetup ∧
    framework.ScopeAssessment ∧
      framework.functionalMeasureConstructionUnresolvedAt
          framework.selectedPathRegion framework.system .formalExtensions ∧
        framework.formulationInitiallyPositionMeasurementOnlyAt
          framework.system .formalExtensions ∧
          framework.unitaryInvarianceNotPhysicallyManifestAt
              framework.system .formalExtensions ∧
            framework.spinExtensionFormalOnlyAt
                framework.system .formalExtensions ∧
              framework.relativisticExtensionFormalOnlyAt
                framework.system .formalExtensions ∧
                framework.noFundamentallyNewPredictionsClaimedAt
                  framework.system .formalExtensions

theorem stated_limitations_bound_the_formulation
    (framework : Framework T)
    (setup : framework.ScopeAssessmentSetup)
    (assessment : framework.ScopeAssessment) :
    framework.EstablishedScopeAssessment := by
  rcases assessment setup with
    ⟨measure, positionOnly, unitary, spin, relativistic, noNew⟩
  exact
    ⟨setup, assessment, measure, positionOnly, unitary, spin,
      relativistic, noNew⟩

theorem scope_assessment_retains_measurement_and_prediction_limits
    (framework : Framework T)
    (scope : framework.EstablishedScopeAssessment) :
    framework.functionalMeasureConstructionUnresolvedAt
        framework.selectedPathRegion framework.system .formalExtensions ∧
      framework.formulationInitiallyPositionMeasurementOnlyAt
        framework.system .formalExtensions ∧
      framework.unitaryInvarianceNotPhysicallyManifestAt
        framework.system .formalExtensions ∧
      framework.spinExtensionFormalOnlyAt
        framework.system .formalExtensions ∧
      framework.relativisticExtensionFormalOnlyAt
        framework.system .formalExtensions ∧
      framework.noFundamentallyNewPredictionsClaimedAt
        framework.system .formalExtensions :=
  scope.2.2

def CompleteResult (framework : Framework T) : Prop :=
  framework.EstablishedAlternativeSuperposition ∧
    framework.EstablishedPathAmplitudePostulates ∧
      framework.EstablishedWaveFunctionFactorization ∧
        framework.EstablishedSchrodingerEquivalence ∧
          framework.EstablishedFiniteSmallPlanckApproximation ∧
            framework.EstablishedClassicalLimit ∧
              framework.EffectiveClassicalRecoveryResult ∧
                framework.EstablishedTransitionElementDynamics ∧
                  framework.EstablishedNonlocalActionGeneralization ∧
                    framework.EstablishedOscillatorElimination ∧
                      framework.EstablishedStatisticalMechanics ∧
                        framework.EstablishedFormalEquationExtensions ∧
                          framework.EstablishedScopeAssessment

theorem complete_feynman_1948_logic
    (framework : Framework T)
    (alternatives : framework.EstablishedAlternativeSuperposition)
    (paths : framework.EstablishedPathAmplitudePostulates)
    (waveFunction : framework.EstablishedWaveFunctionFactorization)
    (schrodinger : framework.EstablishedSchrodingerEquivalence)
    (finiteSmall : framework.EstablishedFiniteSmallPlanckApproximation)
    (classical : framework.EstablishedClassicalLimit)
    (effectiveClassical : framework.EffectiveClassicalRecoveryResult)
    (transitionElements : framework.EstablishedTransitionElementDynamics)
    (nonlocalAction : framework.EstablishedNonlocalActionGeneralization)
    (oscillators : framework.EstablishedOscillatorElimination)
    (statistical : framework.EstablishedStatisticalMechanics)
    (formalEquations : framework.EstablishedFormalEquationExtensions)
    (scope : framework.EstablishedScopeAssessment) :
    framework.CompleteResult :=
  ⟨alternatives, paths, waveFunction, schrodinger, finiteSmall,
    classical, effectiveClassical, transitionElements, nonlocalAction,
    oscillators, statistical, formalEquations, scope⟩

def TheoryModelGrounding (framework : Framework T) : Prop :=
  framework.theoryUsesSystem
      .nonrelativisticSpaceTimeQuantumMechanics framework.system ∧
    framework.systemRepresentsWorld
      framework.system .selectedNonrelativisticProcess

def GroundedCompleteResult (framework : Framework T) : Prop :=
  framework.CompleteResult ∧ framework.TheoryModelGrounding

theorem complete_logic_and_grounding_establish_grounded_result
    (framework : Framework T)
    (result : framework.CompleteResult)
    (grounding : framework.TheoryModelGrounding) :
    framework.GroundedCompleteResult :=
  ⟨result, grounding⟩

/-! ## Shared action-phase composition realization -/

def selectedActionPhaseCompositionContext
    (framework : Framework T) :
    ActionPhaseCompositionContext
      T.System T.Configuration T.Path T.Partition T.Action T.Contribution
        T.Amplitude Regime where
  selectedSystem := framework.system
  selectedInitialConfiguration := framework.initialConfiguration
  selectedIntermediateConfiguration := framework.intermediateConfiguration
  selectedFinalConfiguration := framework.finalConfiguration
  selectedHistory := framework.representativePath
  selectedPartition := framework.timePartition
  selectedAction := framework.localAction
  selectedLocalAmplitude := framework.pathContribution
  selectedComposedAmplitude := framework.totalAmplitude
  selectedRegime := .classicalLimit
  validAt := fun system regime =>
    system = framework.system ∧ regime = .classicalLimit ∧
      framework.validity.validAt system regime
  systemSelectedAt := fun system regime =>
    system = framework.system ∧ regime = .classicalLimit ∧
      framework.quantumSystemAt system regime
  endpointsSelectedAt := fun initial final system regime =>
    initial = framework.initialConfiguration ∧
      final = framework.finalConfiguration ∧
        system = framework.system ∧ regime = .classicalLimit ∧
          framework.pathConnectsEndpointConfigurationsAt
            framework.representativePath initial final system
              .finiteTimePathSum
  partitionSelectsIntermediateAt := fun partition intermediate system regime =>
    partition = framework.timePartition ∧
      intermediate = framework.intermediateConfiguration ∧
        system = framework.system ∧ regime = .classicalLimit ∧
          framework.partitionDefinesPathAlternativesAt
              partition framework.selectedPathRegion system
                .finiteTimePathSum ∧
            framework.intermediateConfigurationsIntegratedAt
              partition intermediate system .finiteTimePathSum
  historyConnectsEndpointsAt := fun history initial final system regime =>
    history = framework.representativePath ∧
      initial = framework.initialConfiguration ∧
        final = framework.finalConfiguration ∧
          system = framework.system ∧ regime = .classicalLimit ∧
            framework.pathConnectsEndpointConfigurationsAt
              history initial final system .finiteTimePathSum
  actionAssignedToHistoryAt := fun action history system regime =>
    action = framework.localAction ∧ history = framework.representativePath ∧
      system = framework.system ∧ regime = .classicalLimit ∧
        framework.pathActionCalculatedAt
          action framework.lagrangian history system .finiteTimePathSum
  actionAdditiveOverPartitionAt := fun action history partition system regime =>
    action = framework.localAction ∧ history = framework.representativePath ∧
      partition = framework.timePartition ∧
        system = framework.system ∧ regime = .classicalLimit ∧
          framework.actionAdditiveOverPartitionAt
            action partition history system .waveFunctionFactorization
  localAmplitudeHasActionPhaseAt :=
    fun localAmplitude action history system regime =>
      localAmplitude = framework.pathContribution ∧
        action = framework.localAction ∧
          history = framework.representativePath ∧
            system = framework.system ∧ regime = .classicalLimit ∧
              framework.pathContributionHasActionPhaseAt
                localAmplitude action history system .finiteTimePathSum
  intermediateCompositionCalculatedAt :=
    fun composed localAmplitude partition intermediate system regime =>
      composed = framework.totalAmplitude ∧
        localAmplitude = framework.pathContribution ∧
          partition = framework.timePartition ∧
            intermediate = framework.intermediateConfiguration ∧
              system = framework.system ∧ regime = .classicalLimit ∧
                framework.pathContributionsSummedOverRegionAt
                    composed localAmplitude framework.selectedPathRegion
                      partition system .finiteTimePathSum ∧
                  framework.intermediateConfigurationsIntegratedAt
                    partition intermediate system .finiteTimePathSum
  composedAmplitudeRepresentsEndpointTransitionAt :=
    fun composed initial final system regime =>
      composed = framework.totalAmplitude ∧
        initial = framework.initialConfiguration ∧
          final = framework.finalConfiguration ∧
            system = framework.system ∧ regime = .classicalLimit ∧
              framework.totalAmplitudeConnectsEndpointConfigurationsAt
                composed initial final system .finiteTimePathSum
  zeroParameterLimitAt := fun system regime =>
    system = framework.system ∧ regime = .classicalLimit ∧
      framework.planckConstantTendsToZeroAt system regime
  nonstationaryContributionsCancelAt :=
    fun composed partition system regime =>
      composed = framework.totalAmplitude ∧
        partition = framework.timePartition ∧
          system = framework.system ∧ regime = .classicalLimit ∧
            framework.nonstationaryPathPhasesCancelInLimitAt
              composed partition system regime
  stationaryContributionCalculatedAt :=
    fun history action partition system regime =>
      history = framework.representativePath ∧
        action = framework.localAction ∧
          partition = framework.timePartition ∧
            system = framework.system ∧ regime = .classicalLimit ∧
              framework.stationaryPhasePathCalculatedAt
                history action partition system regime
  stationaryContributionRepresentsStationaryActionAt :=
    fun history action system regime =>
      history = framework.representativePath ∧
        action = framework.localAction ∧
          system = framework.system ∧ regime = .classicalLimit ∧
            framework.stationaryPhaseMeansStationaryActionAt
              history action system regime
  stationaryHistoryAt := fun history action system regime =>
    history = framework.representativePath ∧
      action = framework.localAction ∧
        system = framework.system ∧ regime = .classicalLimit ∧
          framework.classicalEquationOfMotionRecoveredAt
            history framework.lagrangian system regime

def selectedActionPhaseCompositionModel
    (framework : Framework T) :
    ActionPhaseCompositionModel
      T.System T.Configuration T.Path T.Partition T.Action T.Contribution
        T.Amplitude Regime :=
  framework.selectedActionPhaseCompositionContext.selectedModel

theorem action_phase_composition_model_retains_paper_semantics
    (framework : Framework T) :
    framework.selectedActionPhaseCompositionContext
      |>.SelectedActionPhaseSemanticsAt
        framework.selectedActionPhaseCompositionModel :=
  rfl

/--
The source derivation retains the alternative rules, path postulates,
past/future factorization, and exact zero-parameter stationary-path route,
but no shared or paper-level terminal result.
-/
def feynmanActionPhaseDerivationObtains
    (framework : Framework T) : FeynmanActionPhaseDerivation -> Prop
  | .pathAmplitudeStationaryAction =>
      framework.AlternativeSuperpositionSetup ∧
        framework.CoherentAlternativeCalculation ∧
          framework.MeasuredAlternativeCalculation ∧
            framework.coherentAndMeasuredRulesDistinguishedAt
              framework.initialOutcome framework.finalOutcome
                framework.intermediateMeasurement framework.system ∧
              framework.PathPostulateSetup ∧
                framework.PathSuperpositionCalculation ∧
                  framework.ActionPhasePostulate ∧
                    framework.CombinedPathAmplitudeCalculation ∧
                      framework.PathProbabilityInterpretation ∧
                        framework.WaveFunctionSetup ∧
                          framework.WaveFunctionFactorizationCalculation ∧
                            framework.WaveFunctionPredictionBridge ∧
                              framework.ClassicalLimitSetup ∧
                                framework.ClassicalStationaryPhaseCalculation ∧
                                  framework.ClassicalActionBridge

/--
The paper-local premises needed to ground the shared model before using any
path phase, path sum, cancellation, or stationary-action output.
-/
def SharedActionPhaseGroundingSetup (framework : Framework T) : Prop :=
  framework.validity.validAt framework.system .classicalLimit ∧
    framework.quantumSystemAt framework.system .classicalLimit ∧
      framework.pathConnectsEndpointConfigurationsAt
          framework.representativePath framework.initialConfiguration
            framework.finalConfiguration framework.system .finiteTimePathSum ∧
        framework.partitionDefinesPathAlternativesAt
            framework.timePartition framework.selectedPathRegion
              framework.system .finiteTimePathSum ∧
          framework.intermediateConfigurationsIntegratedAt
              framework.timePartition framework.intermediateConfiguration
                framework.system .finiteTimePathSum ∧
            framework.planckConstantTendsToZeroAt
              framework.system .classicalLimit

theorem paper_setups_supply_shared_action_phase_grounding_setup
    (framework : Framework T)
    (pathSetup : framework.PathPostulateSetup)
    (classicalSetup : framework.ClassicalLimitSetup) :
    framework.SharedActionPhaseGroundingSetup :=
  ⟨classicalSetup.1, classicalSetup.2.1, pathSetup.2.2.2.2.1,
    pathSetup.2.2.2.1, pathSetup.2.2.2.2.2.1, classicalSetup.2.2⟩

theorem paper_setups_realize_shared_selected_action_phase_setup
    (framework : Framework T)
    (groundingSetup : framework.SharedActionPhaseGroundingSetup) :
    framework.selectedActionPhaseCompositionContext
      |>.SelectedActionPhaseCompositionSetupAt
        framework.selectedActionPhaseCompositionModel := by
  rcases groundingSetup with
    ⟨classicalValid, quantumSystem, endpoints, partition, intermediate,
      zeroLimit⟩
  exact
    ⟨framework.action_phase_composition_model_retains_paper_semantics,
      ⟨⟨⟨rfl, rfl, classicalValid⟩,
          ⟨rfl, rfl, quantumSystem⟩,
          ⟨rfl, rfl, rfl, rfl, endpoints⟩,
          ⟨rfl, rfl, rfl, rfl, partition, intermediate⟩,
          ⟨rfl, rfl, rfl, rfl, rfl, endpoints⟩⟩,
        ⟨rfl, rfl, zeroLimit⟩⟩⟩

def selectedActionPhaseCompositionInterpretation
    (framework : Framework T) :
    ActionPhaseCompositionInterpretation
      Theory World T.System T.Configuration T.Path T.Partition T.Action
        T.Contribution T.Amplitude Regime where
  theoryUsesActionPhaseModel := fun theory model =>
    theory = .nonrelativisticSpaceTimeQuantumMechanics ∧
      framework.theoryUsesSystem theory model.system
  actionPhaseModelRepresentsWorld := fun model world =>
    world = .selectedNonrelativisticProcess ∧
      framework.systemRepresentsWorld model.system world
  theoryClaim := fun theory model claim =>
    theory = .nonrelativisticSpaceTimeQuantumMechanics ∧
      (framework.selectedActionPhaseCompositionContext
        |>.SharedClaimHoldsAt model claim)
  physicalClaim := fun world model claim =>
    world = .selectedNonrelativisticProcess ∧
      (framework.selectedActionPhaseCompositionContext
        |>.SharedClaimHoldsAt model claim)

theorem feynman_routes_make_shared_action_phase_route_applicable
    (framework : Framework T)
    (paths : framework.EstablishedPathAmplitudePostulates)
    (wave : framework.EstablishedWaveFunctionFactorization)
    (classical : framework.EstablishedClassicalLimit) :
    framework.selectedActionPhaseCompositionContext
      |>.ActionPhaseCompositionRouteApplicableAt
        framework.selectedActionPhaseCompositionModel := by
  have paperPaths := paths
  rcases paths with
    ⟨alternatives, pathSetup, superpositionCalculation, phasePostulate,
      _combinationCalculation, _probabilityInterpretation, _phase, _sum,
      _probability, _equationNine, _actionPhaseFormula, _equationTen,
      _equationEleven, _equationTwelve⟩
  have paperPathSetup := pathSetup
  rcases pathSetup with
    ⟨_pathValid, _pathSystem, _idealMeasurement, partition,
      pathEndpoints, intermediate, _finiteTime⟩
  rcases superpositionCalculation alternatives paperPathSetup with
    ⟨pathSum, endpointAmplitude, _normalization, _equationNine⟩
  rcases phasePostulate paperPathSetup with
    ⟨_equalMagnitude, actionCalculated, phase, _actionPhaseFormula,
      _equationTen, _equationEleven⟩
  rcases wave with
    ⟨_wavePaths, waveSetup, _waveCalculation, _waveBridge, _sufficient,
      _recursive⟩
  rcases waveSetup with
    ⟨_waveValid, additive, _waveIntermediate⟩
  rcases classical with
    ⟨_classicalPaths, classicalSetup, stationaryCalculation,
      _classicalBridge, _zeroLimit, _cancellation, _stationary,
      stationaryIdentification, recovered⟩
  have paperClassicalSetup := classicalSetup
  rcases classicalSetup with
    ⟨classicalValid, quantumSystem, zeroLimit⟩
  have sharedSetup :
      framework.selectedActionPhaseCompositionContext
        |>.ActionPhaseSetupAt
          framework.selectedActionPhaseCompositionModel :=
    ⟨⟨rfl, rfl, classicalValid⟩,
      ⟨rfl, rfl, quantumSystem⟩,
      ⟨rfl, rfl, rfl, rfl, pathEndpoints⟩,
      ⟨rfl, rfl, rfl, rfl, partition, intermediate⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, pathEndpoints⟩⟩
  have sharedActionPhase :
      framework.selectedActionPhaseCompositionContext
        |>.ActionPhaseCalculationAt
          framework.selectedActionPhaseCompositionModel := by
    intro _setup
    exact
      ⟨⟨rfl, rfl, rfl, rfl, actionCalculated⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, phase⟩⟩
  have sharedComposition :
      framework.selectedActionPhaseCompositionContext
        |>.IntermediateCompositionCalculationAt
          framework.selectedActionPhaseCompositionModel := by
    intro _setup _assigned _phase
    exact
      ⟨⟨rfl, rfl, rfl, rfl, rfl, additive⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, pathSum, intermediate⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, endpointAmplitude⟩⟩
  have sharedClassicalSetup :
      framework.selectedActionPhaseCompositionContext
        |>.ClassicalLimitSetupAt
          framework.selectedActionPhaseCompositionModel :=
    ⟨sharedSetup, ⟨rfl, rfl, zeroLimit⟩⟩
  have sharedStationaryPhase :
      framework.selectedActionPhaseCompositionContext
        |>.StationaryPhaseCalculationAt
          framework.selectedActionPhaseCompositionModel := by
    intro _setup _phase _composition
    exact
      ⟨⟨rfl, rfl, rfl, rfl,
          (stationaryCalculation paperPaths paperClassicalSetup).1⟩,
        ⟨rfl, rfl, rfl, rfl, rfl,
          (stationaryCalculation paperPaths paperClassicalSetup).2⟩⟩
  have sharedStationaryAction :
      framework.selectedActionPhaseCompositionContext
        |>.StationaryActionBridgeAt
          framework.selectedActionPhaseCompositionModel := by
    intro _setup _stationary
    exact
      ⟨⟨rfl, rfl, rfl, rfl, stationaryIdentification⟩,
        ⟨rfl, rfl, rfl, rfl, recovered⟩⟩
  exact
    framework.selectedActionPhaseCompositionContext
      |>.setup_and_calculations_make_action_phase_route_applicable
        framework.action_phase_composition_model_retains_paper_semantics
          sharedSetup sharedActionPhase sharedComposition sharedClassicalSetup
            sharedStationaryPhase sharedStationaryAction

/--
Feynman's journal pp. 368-378 source chain constructs the shared route from
the alternative rules, path postulates, factorization, and exact classical-
limit inputs without accepting any paper-level terminal result.
-/
theorem feynman_source_inputs_make_shared_action_phase_route_applicable
    (framework : Framework T)
    (alternativeSetup : framework.AlternativeSuperpositionSetup)
    (coherentCalculation : framework.CoherentAlternativeCalculation)
    (measuredCalculation : framework.MeasuredAlternativeCalculation)
    (alternativeDistinction :
      framework.coherentAndMeasuredRulesDistinguishedAt
        framework.initialOutcome framework.finalOutcome
          framework.intermediateMeasurement framework.system)
    (pathSetup : framework.PathPostulateSetup)
    (pathSuperposition : framework.PathSuperpositionCalculation)
    (phasePostulate : framework.ActionPhasePostulate)
    (combinationCalculation : framework.CombinedPathAmplitudeCalculation)
    (probabilityInterpretation : framework.PathProbabilityInterpretation)
    (waveSetup : framework.WaveFunctionSetup)
    (waveCalculation : framework.WaveFunctionFactorizationCalculation)
    (waveBridge : framework.WaveFunctionPredictionBridge)
    (classicalSetup : framework.ClassicalLimitSetup)
    (stationaryCalculation : framework.ClassicalStationaryPhaseCalculation)
    (classicalBridge : framework.ClassicalActionBridge) :
    framework.selectedActionPhaseCompositionContext
      |>.ActionPhaseCompositionRouteApplicableAt
        framework.selectedActionPhaseCompositionModel := by
  have alternatives :=
    framework.measurement_choice_distinguishes_probability_and_amplitude_sums
      alternativeSetup coherentCalculation measuredCalculation
        alternativeDistinction
  have paths :=
    framework.two_postulates_establish_path_region_probability_amplitude
      alternatives pathSetup pathSuperposition phasePostulate
        combinationCalculation probabilityInterpretation
  have wave :=
    framework.additive_action_factorization_defines_predictive_wave_function
      paths waveSetup waveCalculation waveBridge
  have classical :=
    framework.stationary_path_phase_recovers_classical_equations
      paths classicalSetup stationaryCalculation classicalBridge
  exact
    framework.feynman_routes_make_shared_action_phase_route_applicable
      paths wave classical

/--
Feynman's source inputs execute the shared route to give the ordinary
stationary-action explanation without requiring paper provenance or consuming
a path-postulate, wave-factorization, classical-limit, or shared endpoint.
-/
theorem feynman_source_inputs_realize_structural_stationary_action_recovery
    (framework : Framework T)
    (alternativeSetup : framework.AlternativeSuperpositionSetup)
    (coherentCalculation : framework.CoherentAlternativeCalculation)
    (measuredCalculation : framework.MeasuredAlternativeCalculation)
    (alternativeDistinction :
      framework.coherentAndMeasuredRulesDistinguishedAt
        framework.initialOutcome framework.finalOutcome
          framework.intermediateMeasurement framework.system)
    (pathSetup : framework.PathPostulateSetup)
    (pathSuperposition : framework.PathSuperpositionCalculation)
    (phasePostulate : framework.ActionPhasePostulate)
    (combinationCalculation : framework.CombinedPathAmplitudeCalculation)
    (probabilityInterpretation : framework.PathProbabilityInterpretation)
    (waveSetup : framework.WaveFunctionSetup)
    (waveCalculation : framework.WaveFunctionFactorizationCalculation)
    (waveBridge : framework.WaveFunctionPredictionBridge)
    (classicalSetup : framework.ClassicalLimitSetup)
    (stationaryCalculation : framework.ClassicalStationaryPhaseCalculation)
    (classicalBridge : framework.ClassicalActionBridge) :
    framework.selectedActionPhaseCompositionContext
      |>.DirectStructuralStationaryActionRecoveryExplanationAt
        framework.selectedActionPhaseCompositionModel := by
  exact
    framework.selectedActionPhaseCompositionContext
      |>.applicable_route_realizes_structural_stationary_action_recovery
        framework.selectedActionPhaseCompositionModel
        (framework.feynman_source_inputs_make_shared_action_phase_route_applicable
          alternativeSetup coherentCalculation measuredCalculation
            alternativeDistinction pathSetup pathSuperposition phasePostulate
              combinationCalculation probabilityInterpretation waveSetup
                waveCalculation waveBridge classicalSetup stationaryCalculation
                  classicalBridge)

/--
Feynman's typed path-amplitude derivation refines the ordinary explanation
without identifying it with Dirac's transformation-function route.
-/
theorem
    feynman_source_inputs_realize_source_structural_stationary_action_recovery
    (framework : Framework T)
    (alternativeSetup : framework.AlternativeSuperpositionSetup)
    (coherentCalculation : framework.CoherentAlternativeCalculation)
    (measuredCalculation : framework.MeasuredAlternativeCalculation)
    (alternativeDistinction :
      framework.coherentAndMeasuredRulesDistinguishedAt
        framework.initialOutcome framework.finalOutcome
          framework.intermediateMeasurement framework.system)
    (pathSetup : framework.PathPostulateSetup)
    (pathSuperposition : framework.PathSuperpositionCalculation)
    (phasePostulate : framework.ActionPhasePostulate)
    (combinationCalculation : framework.CombinedPathAmplitudeCalculation)
    (probabilityInterpretation : framework.PathProbabilityInterpretation)
    (waveSetup : framework.WaveFunctionSetup)
    (waveCalculation : framework.WaveFunctionFactorizationCalculation)
    (waveBridge : framework.WaveFunctionPredictionBridge)
    (classicalSetup : framework.ClassicalLimitSetup)
    (stationaryCalculation : framework.ClassicalStationaryPhaseCalculation)
    (classicalBridge : framework.ClassicalActionBridge) :
    framework.selectedActionPhaseCompositionContext
      |>.DirectSourceStructuralStationaryActionRecoveryExplanationAt
        framework.selectedActionPhaseCompositionModel
        .pathAmplitudeStationaryAction
        framework.feynmanActionPhaseDerivationObtains := by
  exact
    framework.selectedActionPhaseCompositionContext
      |>.source_derivation_and_applicable_route_realize_source_structural_stationary_action_recovery
        framework.selectedActionPhaseCompositionModel
        FeynmanActionPhaseDerivation.pathAmplitudeStationaryAction
        framework.feynmanActionPhaseDerivationObtains
        ⟨alternativeSetup, coherentCalculation, measuredCalculation,
          alternativeDistinction, pathSetup, pathSuperposition, phasePostulate,
          combinationCalculation, probabilityInterpretation, waveSetup,
          waveCalculation, waveBridge, classicalSetup, stationaryCalculation,
          classicalBridge⟩
        (framework.feynman_source_inputs_make_shared_action_phase_route_applicable
          alternativeSetup coherentCalculation measuredCalculation
            alternativeDistinction pathSetup pathSuperposition phasePostulate
              combinationCalculation probabilityInterpretation waveSetup
                waveCalculation waveBridge classicalSetup stationaryCalculation
                  classicalBridge)

theorem feynman_routes_establish_shared_action_phase_composition
    (framework : Framework T)
    (paths : framework.EstablishedPathAmplitudePostulates)
    (wave : framework.EstablishedWaveFunctionFactorization)
    (classical : framework.EstablishedClassicalLimit) :
    framework.selectedActionPhaseCompositionContext
      |>.EstablishedActionPhaseCompositionAt
        framework.selectedActionPhaseCompositionModel :=
  framework.selectedActionPhaseCompositionContext
    |>.applicable_route_establishes_action_phase_composition
      (framework.feynman_routes_make_shared_action_phase_route_applicable
        paths wave classical)

/--
Feynman's journal p. 371 phase/path-amplitude postulates and p. 378
stationary-phase argument supply one inhabited shared route, not merely
implication-valued calculation contracts.
-/
theorem feynman_routes_exhibit_nonvacuous_shared_action_phase_composition
    (framework : Framework T)
    (paths : framework.EstablishedPathAmplitudePostulates)
    (wave : framework.EstablishedWaveFunctionFactorization)
    (classical : framework.EstablishedClassicalLimit) :
    framework.selectedActionPhaseCompositionModel
      |>.NonvacuousActionPhaseCompositionAt :=
  framework.selectedActionPhaseCompositionContext
    |>.established_action_phase_exhibits_nonvacuous_action_phase_composition
      (framework.feynman_routes_establish_shared_action_phase_composition
        paths wave classical)

/--
Feynman's explicit zero-Planck-constant stationary-action branch realizes the
neutral controlled-classical-recovery contract. This is distinct from his
finite-small-Planck effective-but-not-exact recovery theorem.
-/
theorem feynman_zero_parameter_limit_realizes_controlled_classical_recovery
    (framework : Framework T)
    (paths : framework.EstablishedPathAmplitudePostulates)
    (wave : framework.EstablishedWaveFunctionFactorization)
    (classical : framework.EstablishedClassicalLimit) :
    framework.selectedActionPhaseCompositionModel
      |>.DirectZeroLimitClassicalRecoveryAt :=
  framework.selectedActionPhaseCompositionContext
    |>.established_action_phase_realizes_zero_limit_classical_recovery
      (framework.feynman_routes_establish_shared_action_phase_composition
        paths wave classical)

theorem action_phase_model_inputs_establish_theory_model_grounding
    (framework : Framework T)
    (groundingSetup : framework.SharedActionPhaseGroundingSetup)
    (grounding : framework.TheoryModelGrounding) :
    framework.selectedActionPhaseCompositionContext
      |>.TheoryModelGroundingAt
        framework.selectedActionPhaseCompositionInterpretation
          .nonrelativisticSpaceTimeQuantumMechanics
            .selectedNonrelativisticProcess
              framework.selectedActionPhaseCompositionModel := by
  apply
    framework.selectedActionPhaseCompositionContext
      |>.theory_model_inputs_establish_grounding
        framework.selectedActionPhaseCompositionInterpretation
  · exact framework.paper_setups_realize_shared_selected_action_phase_setup
      groundingSetup
  · exact ⟨rfl, grounding.1⟩
  · exact ⟨rfl, grounding.2⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩
  · intro _claim modelClaim
    exact ⟨rfl, modelClaim⟩

theorem feynman_routes_establish_grounded_shared_action_phase_composition
    (framework : Framework T)
    (groundingSetup : framework.SharedActionPhaseGroundingSetup)
    (paths : framework.EstablishedPathAmplitudePostulates)
    (wave : framework.EstablishedWaveFunctionFactorization)
    (classical : framework.EstablishedClassicalLimit)
    (grounding : framework.TheoryModelGrounding) :
    framework.selectedActionPhaseCompositionContext
      |>.TheoryModelGroundedActionPhaseCompositionAt
        framework.selectedActionPhaseCompositionInterpretation
          .nonrelativisticSpaceTimeQuantumMechanics
            .selectedNonrelativisticProcess
              framework.selectedActionPhaseCompositionModel := by
  apply
    framework.selectedActionPhaseCompositionContext
      |>.established_action_phase_and_grounding_establish_grounded_result
        framework.selectedActionPhaseCompositionInterpretation
  · exact framework.feynman_routes_establish_shared_action_phase_composition
      paths wave classical
  · exact framework.action_phase_model_inputs_establish_theory_model_grounding
      groundingSetup grounding

theorem grounded_feynman_action_phase_transfers_every_shared_claim
    (framework : Framework T)
    (grounded :
      framework.selectedActionPhaseCompositionContext
        |>.TheoryModelGroundedActionPhaseCompositionAt
          framework.selectedActionPhaseCompositionInterpretation
            .nonrelativisticSpaceTimeQuantumMechanics
              .selectedNonrelativisticProcess
                framework.selectedActionPhaseCompositionModel) :
    forall claim : ActionPhaseCompositionClaim,
      ((framework.selectedActionPhaseCompositionContext
        |>.toTheoryModelContext
          framework.selectedActionPhaseCompositionInterpretation)
        |>.theoryEntails
          (ActionPhaseCompositionContext.actionPhaseTheoryAt
            Theory.nonrelativisticSpaceTimeQuantumMechanics
              framework.selectedActionPhaseCompositionModel) claim ()) ∧
        ((framework.selectedActionPhaseCompositionContext
          |>.toTheoryModelContext
            framework.selectedActionPhaseCompositionInterpretation)
          |>.trueIn
            (ActionPhaseCompositionContext.actionPhaseWorldAt
              World.selectedNonrelativisticProcess
                framework.selectedActionPhaseCompositionModel) claim ()) :=
  framework.selectedActionPhaseCompositionContext
    |>.grounded_action_phase_transfers_all_claims_to_theory_and_world
      framework.selectedActionPhaseCompositionInterpretation grounded

namespace Countermodels

def twoPathCoherentProbability : Real :=
  Complex.normSq
    (((1 : Complex) * 1) + ((1 : Complex) * 1))

def twoPathMeasuredProbability : Real :=
  Complex.normSq (1 : Complex) * Complex.normSq (1 : Complex) +
    Complex.normSq (1 : Complex) * Complex.normSq (1 : Complex)

/--
Two equal unit segment amplitudes give coherent value four but measured value
two. The example is intentionally unnormalized: it witnesses the algebraic
non-equivalence of sum-then-square and square-then-sum without pretending to
be a complete experimental probability model.
-/
theorem
    two_equal_alternatives_make_coherent_and_measured_sums_differ :
    twoPathCoherentProbability = 4 ∧
      twoPathMeasuredProbability = 2 ∧
        twoPathCoherentProbability ≠ twoPathMeasuredProbability := by
  norm_num [twoPathCoherentProbability, twoPathMeasuredProbability,
    Complex.normSq]

structure MeasurementAlternativeReadout where
  firstContributionValue : Complex
  secondContributionValue : Complex
  recordedProbabilityValue : Real

def HasMeasuredProbabilitySumAt
    (readout : MeasurementAlternativeReadout) : Prop :=
  readout.recordedProbabilityValue =
    Complex.normSq readout.firstContributionValue +
      Complex.normSq readout.secondContributionValue

def HasCoherentAmplitudeSumAt
    (readout : MeasurementAlternativeReadout) : Prop :=
  readout.recordedProbabilityValue =
    Complex.normSq
      (readout.firstContributionValue + readout.secondContributionValue)

def measuredEqualAlternatives : MeasurementAlternativeReadout where
  firstContributionValue := 1
  secondContributionValue := 1
  recordedProbabilityValue := 2

theorem measured_alternatives_do_not_obey_unmeasured_coherent_sum :
    HasMeasuredProbabilitySumAt measuredEqualAlternatives ∧
      ¬HasCoherentAmplitudeSumAt measuredEqualAlternatives := by
  norm_num [HasMeasuredProbabilitySumAt, HasCoherentAmplitudeSumAt,
    measuredEqualAlternatives, Complex.normSq]

noncomputable def feynmanPhaseWithoutCompositionReadout :
    ActionPhaseCompositionBoundaryReadout where
  planckValue := 1
  actionValue := 0
  phaseNormalizationValue := 1
  localAmplitudeValue := 1
  composedEndpointAmplitudeValue := 0
  intermediateCompositionValue := 1

theorem action_phase_postulate_does_not_define_path_measure_or_sum :
    feynmanPhaseWithoutCompositionReadout.HasLocalActionPhaseAt ∧
      ¬feynmanPhaseWithoutCompositionReadout.HasIntermediateCompositionAt := by
  norm_num [ActionPhaseCompositionBoundaryReadout.HasLocalActionPhaseAt,
    ActionPhaseCompositionBoundaryReadout.HasIntermediateCompositionAt,
    feynmanPhaseWithoutCompositionReadout]

structure ReducedNamedPathPostulateReadout where
  timeSliceValue : Real
  segmentCountValue : Nat
  normalizationValue : Complex
  regionalAmplitude : Complex
  timeSlicedRegionalAmplitude : Complex
  pathContribution : Complex
  actionPhaseContribution : Complex
  actionValue : Real
  segmentedActionValue : Real
  segmentActionValue : Real
  minimalSegmentActionValue : Real

def namedPathPostulates
    (readout : ReducedNamedPathPostulateReadout) : Prop :=
  0 < readout.timeSliceValue ∧
    0 < readout.segmentCountValue ∧
      readout.normalizationValue ≠ 0

def displayedPathPostulateFormulae
    (readout : ReducedNamedPathPostulateReadout) : Prop :=
  readout.regionalAmplitude = readout.timeSlicedRegionalAmplitude ∧
    readout.pathContribution = readout.actionPhaseContribution ∧
      readout.actionValue = readout.segmentedActionValue ∧
        readout.segmentActionValue = readout.minimalSegmentActionValue

def wrongNamedPathPostulates : ReducedNamedPathPostulateReadout where
  timeSliceValue := 1
  segmentCountValue := 2
  normalizationValue := 1
  regionalAmplitude := 1
  timeSlicedRegionalAmplitude := 0
  pathContribution := 0
  actionPhaseContribution := 0
  actionValue := 0
  segmentedActionValue := 0
  segmentActionValue := 0
  minimalSegmentActionValue := 0

theorem
    named_path_postulates_do_not_supply_equations_nine_through_eleven :
    namedPathPostulates wrongNamedPathPostulates ∧
      ¬displayedPathPostulateFormulae wrongNamedPathPostulates := by
  norm_num [namedPathPostulates, displayedPathPostulateFormulae,
    wrongNamedPathPostulates]

/--
A reduced value model separates the displayed formulas that precede equation
(12) from the new normalized exponential integral. Equalities for equations
(9)-(11) can all hold while the equation-(12) amplitude equality fails.
-/
structure ReducedPathFormulaModel where
  regionalAmplitude : Complex
  timeSlicedRegionalAmplitude : Complex
  normalizedExponentialAmplitude : Complex
  pathContribution : Complex
  actionPhaseContribution : Complex
  actionValue : Real
  segmentedActionValue : Real
  segmentActionValue : Real
  minimalSegmentActionValue : Real

def retainsEquationsNineThroughEleven
    (model : ReducedPathFormulaModel) : Prop :=
  model.regionalAmplitude = model.timeSlicedRegionalAmplitude ∧
    model.pathContribution = model.actionPhaseContribution ∧
      model.actionValue = model.segmentedActionValue ∧
        model.segmentActionValue = model.minimalSegmentActionValue

def retainsCombinedEquationTwelve
    (model : ReducedPathFormulaModel) : Prop :=
  model.regionalAmplitude = model.normalizedExponentialAmplitude

def missingCombinedPathFormula : ReducedPathFormulaModel :=
  { regionalAmplitude := 0
    timeSlicedRegionalAmplitude := 0
    normalizedExponentialAmplitude := 1
    pathContribution := 0
    actionPhaseContribution := 0
    actionValue := 0
    segmentedActionValue := 0
    segmentActionValue := 0
    minimalSegmentActionValue := 0 }

theorem
    equations_nine_through_eleven_do_not_supply_combined_equation_twelve :
    retainsEquationsNineThroughEleven missingCombinedPathFormula ∧
      ¬retainsCombinedEquationTwelve missingCombinedPathFormula := by
  norm_num [retainsEquationsNineThroughEleven,
    retainsCombinedEquationTwelve, missingCombinedPathFormula]

structure ShortTimeActionPhaseBoundaryReadout where
  planckValue : Real
  actionValue : Real
  phaseNormalizationValue : Complex
  phaseContributionValue : Complex
  massValue : Real
  timeStepValue : Real
  totalIntervalValue : Real
  sliceCountValue : Nat
  segmentErrorValue : Real
  accumulatedErrorValue : Real
  schrodingerResidualValue : Real
  equationToleranceValue : Real

def HasPhaseContributionAt
    (readout : ShortTimeActionPhaseBoundaryReadout) : Prop :=
  0 < readout.planckValue ∧
    readout.phaseNormalizationValue ≠ 0 ∧
      readout.phaseContributionValue =
        readout.phaseNormalizationValue *
          Complex.exp
            (Complex.I * (readout.actionValue : Complex) /
              (readout.planckValue : Complex))

def HasControlledShortTimeSchrodingerLimitAt
    (readout : ShortTimeActionPhaseBoundaryReadout) : Prop :=
  0 < readout.massValue ∧
    0 < readout.timeStepValue ∧
      readout.timeStepValue < 1 ∧
        0 < readout.sliceCountValue ∧
          readout.totalIntervalValue =
            readout.timeStepValue * readout.sliceCountValue ∧
              0 ≤ readout.segmentErrorValue ∧
                readout.segmentErrorValue ≤ readout.timeStepValue ^ 2 ∧
                  0 ≤ readout.accumulatedErrorValue ∧
                    readout.accumulatedErrorValue ≤
                      readout.sliceCountValue * readout.segmentErrorValue ∧
                        0 ≤ readout.equationToleranceValue ∧
                          |readout.schrodingerResidualValue| ≤
                            readout.equationToleranceValue

noncomputable def phaseWithoutShortTimeControl :
    ShortTimeActionPhaseBoundaryReadout where
  planckValue := 1
  actionValue := 0
  phaseNormalizationValue := 1
  phaseContributionValue := 1
  massValue := 1
  timeStepValue := 1 / 10
  totalIntervalValue := 1
  sliceCountValue := 10
  segmentErrorValue := 1 / 10
  accumulatedErrorValue := 1
  schrodingerResidualValue := 1
  equationToleranceValue := 0

theorem action_phase_without_short_time_control_does_not_derive_wave_equation :
    HasPhaseContributionAt phaseWithoutShortTimeControl ∧
      ¬HasControlledShortTimeSchrodingerLimitAt
        phaseWithoutShortTimeControl := by
  norm_num [HasPhaseContributionAt,
    HasControlledShortTimeSchrodingerLimitAt, phaseWithoutShortTimeControl]

structure ClassicalQuantumCancellationReadout where
  stationarityResidualValue : Real
  planckValue : Real
  nonstationaryActionVariationValue : Real
  cancellationResidualValue : Real
  cancellationToleranceValue : Real

def HasClassicalStationaryActionAt
    (readout : ClassicalQuantumCancellationReadout) : Prop :=
  readout.stationarityResidualValue = 0

def HasQuantumPathCancellationAt
    (readout : ClassicalQuantumCancellationReadout) : Prop :=
  0 < readout.planckValue ∧
    readout.planckValue <
      |readout.nonstationaryActionVariationValue| ∧
        0 ≤ readout.cancellationToleranceValue ∧
          |readout.cancellationResidualValue| ≤
            readout.cancellationToleranceValue

noncomputable def stationaryPathWithoutCancellation :
    ClassicalQuantumCancellationReadout where
  stationarityResidualValue := 0
  planckValue := 1
  nonstationaryActionVariationValue := 2
  cancellationResidualValue := 1
  cancellationToleranceValue := 1 / 10

theorem classical_stationarity_does_not_reconstruct_quantum_path_sum :
    HasClassicalStationaryActionAt stationaryPathWithoutCancellation ∧
      ¬HasQuantumPathCancellationAt stationaryPathWithoutCancellation := by
  norm_num [HasClassicalStationaryActionAt, HasQuantumPathCancellationAt,
    stationaryPathWithoutCancellation]

def feynmanFiniteSmallActionPhaseModel :
    ActionPhaseCompositionModel Unit Unit Unit Unit Unit Unit Unit Unit where
  system := ()
  initialConfiguration := ()
  intermediateConfiguration := ()
  finalConfiguration := ()
  history := ()
  partition := ()
  action := ()
  localAmplitude := ()
  composedAmplitude := ()
  regime := ()
  validAt := fun _ _ => True
  systemSelectedAt := fun _ _ => True
  endpointsSelectedAt := fun _ _ _ _ => True
  partitionSelectsIntermediateAt := fun _ _ _ _ => True
  historyConnectsEndpointsAt := fun _ _ _ _ _ => True
  actionAssignedToHistoryAt := fun _ _ _ _ => True
  actionAdditiveOverPartitionAt := fun _ _ _ _ _ => True
  localAmplitudeHasActionPhaseAt := fun _ _ _ _ _ => True
  intermediateCompositionCalculatedAt := fun _ _ _ _ _ _ => True
  composedAmplitudeRepresentsEndpointTransitionAt := fun _ _ _ _ _ => True
  zeroParameterLimitAt := fun _ _ => False
  nonstationaryContributionsCancelAt := fun _ _ _ _ => True
  stationaryContributionCalculatedAt := fun _ _ _ _ _ => True
  stationaryContributionRepresentsStationaryActionAt := fun _ _ _ _ => False
  stationaryHistoryAt := fun _ _ _ _ => False

noncomputable def feynmanFiniteSmallActionPhaseReadout :
    ActionPhaseLimitBoundaryReadout Unit Unit Unit Unit Unit Unit Unit Unit where
  system := ()
  initialConfiguration := ()
  intermediateConfiguration := ()
  finalConfiguration := ()
  history := ()
  partition := ()
  action := ()
  localAmplitude := ()
  composedAmplitude := ()
  regime := ()
  finitePlanckValue := 1 / 1000
  actionScaleValue := 1
  nonstationaryActionVariationValue := 1 / 2
  cancellationResidualValue := 1 / 1000
  finiteStationarityResidualValue := 1 / 1000
  approximationToleranceValue := 1 / 100
  limitPlanckValue := 1 / 1000
  limitStationarityResidualValue := 1 / 1000

theorem finite_small_planck_approximation_does_not_supply_zero_limit_stationarity :
    feynmanFiniteSmallActionPhaseModel.MatchesActionPhaseLimitBoundaryAt
        feynmanFiniteSmallActionPhaseReadout ∧
      feynmanFiniteSmallActionPhaseReadout.HasFiniteSmallStationaryPhaseAt ∧
        ¬feynmanFiniteSmallActionPhaseReadout.HasZeroParameterStationaryActionAt ∧
          ¬feynmanFiniteSmallActionPhaseModel.zeroParameterLimitAt
            feynmanFiniteSmallActionPhaseModel.system
              feynmanFiniteSmallActionPhaseModel.regime ∧
            ¬feynmanFiniteSmallActionPhaseModel.NonvacuousActionPhaseCompositionAt := by
  norm_num [ActionPhaseCompositionModel.MatchesActionPhaseLimitBoundaryAt,
    ActionPhaseLimitBoundaryReadout.HasFiniteSmallStationaryPhaseAt,
    ActionPhaseLimitBoundaryReadout.HasZeroParameterStationaryActionAt,
    ActionPhaseCompositionModel.NonvacuousActionPhaseCompositionAt,
    feynmanFiniteSmallActionPhaseModel, feynmanFiniteSmallActionPhaseReadout]

structure TransitionVariationReadout where
  planckValue : Real
  newtonResidualValue : Real
  commutatorResidualValue : Real
  hamiltonianResidualValue : Real
  momentumResidualValue : Real
  boundaryTermValue : Complex
  functionalDerivativeValue : Complex
  actionDerivativeInsertionValue : Complex

def HasOperatorConsequencesAt
    (readout : TransitionVariationReadout) : Prop :=
  readout.newtonResidualValue = 0 ∧
    readout.commutatorResidualValue = 0 ∧
      readout.hamiltonianResidualValue = 0 ∧
        readout.momentumResidualValue = 0

def HasIntegrationByPartsCalculationAt
    (readout : TransitionVariationReadout) : Prop :=
  0 < readout.planckValue ∧
    readout.boundaryTermValue = 0 ∧
      readout.functionalDerivativeValue =
        -(Complex.I / (readout.planckValue : Complex)) *
          readout.actionDerivativeInsertionValue

def operatorConsequencesWithBoundaryTerm : TransitionVariationReadout where
  planckValue := 1
  newtonResidualValue := 0
  commutatorResidualValue := 0
  hamiltonianResidualValue := 0
  momentumResidualValue := 0
  boundaryTermValue := 1
  functionalDerivativeValue := 0
  actionDerivativeInsertionValue := 0

theorem operator_consequences_do_not_reconstruct_integration_by_parts :
    HasOperatorConsequencesAt operatorConsequencesWithBoundaryTerm ∧
      ¬HasIntegrationByPartsCalculationAt
        operatorConsequencesWithBoundaryTerm := by
  norm_num [HasOperatorConsequencesAt, HasIntegrationByPartsCalculationAt,
    operatorConsequencesWithBoundaryTerm]

structure NonlocalActionReadout where
  transitionAmplitudeValue : Complex
  pastAmplitudeValue : Complex
  futureAmplitudeValue : Complex
  factorizedAmplitudeValue : Complex
  memoryCouplingValue : Real
  actionAdditivityDefectValue : Real

def HasTransitionAmplitudeAt
    (readout : NonlocalActionReadout) : Prop :=
  readout.transitionAmplitudeValue ≠ 0

def HasNonlocalTemporalMemoryAt
    (readout : NonlocalActionReadout) : Prop :=
  readout.memoryCouplingValue ≠ 0 ∧
    readout.actionAdditivityDefectValue ≠ 0

def HasIntermediateWaveFunctionAt
    (readout : NonlocalActionReadout) : Prop :=
  readout.actionAdditivityDefectValue = 0 ∧
    readout.factorizedAmplitudeValue =
      readout.pastAmplitudeValue * readout.futureAmplitudeValue ∧
        readout.transitionAmplitudeValue =
          readout.factorizedAmplitudeValue

def nonlocalTransitionReadout : NonlocalActionReadout where
  transitionAmplitudeValue := 1
  pastAmplitudeValue := 1
  futureAmplitudeValue := 1
  factorizedAmplitudeValue := 1
  memoryCouplingValue := 1
  actionAdditivityDefectValue := 1

theorem nonlocal_transition_amplitude_does_not_supply_wave_function :
    HasTransitionAmplitudeAt nonlocalTransitionReadout ∧
      HasNonlocalTemporalMemoryAt nonlocalTransitionReadout ∧
        ¬HasIntermediateWaveFunctionAt nonlocalTransitionReadout := by
  norm_num [HasTransitionAmplitudeAt, HasNonlocalTemporalMemoryAt,
    HasIntermediateWaveFunctionAt, nonlocalTransitionReadout]

structure OscillatorEliminationReadout where
  initialOscillatorCoordinateCountValue : Nat
  remainingOscillatorCoordinateCountValue : Nat
  quadraticCoefficientValue : Real
  sourceCouplingValue : Real
  gaussianIntegralValue : Complex
  expectedGaussianValue : Complex
  influenceFunctionalValue : Complex

def HasEliminatedOscillatorCoordinatesAt
    (readout : OscillatorEliminationReadout) : Prop :=
  0 < readout.initialOscillatorCoordinateCountValue ∧
    readout.remainingOscillatorCoordinateCountValue = 0 ∧
      readout.influenceFunctionalValue ≠ 0

def HasGaussianIntegrationCalculationAt
    (readout : OscillatorEliminationReadout) : Prop :=
  readout.quadraticCoefficientValue ≠ 0 ∧
    readout.gaussianIntegralValue = readout.expectedGaussianValue ∧
      readout.influenceFunctionalValue = readout.gaussianIntegralValue

def eliminatedOscillatorWithoutGaussianValue :
    OscillatorEliminationReadout where
  initialOscillatorCoordinateCountValue := 1
  remainingOscillatorCoordinateCountValue := 0
  quadraticCoefficientValue := 1
  sourceCouplingValue := 1
  gaussianIntegralValue := 0
  expectedGaussianValue := 1
  influenceFunctionalValue := 1

theorem eliminated_oscillator_coordinates_do_not_supply_gaussian_calculation :
    HasEliminatedOscillatorCoordinatesAt
        eliminatedOscillatorWithoutGaussianValue ∧
      ¬HasGaussianIntegrationCalculationAt
        eliminatedOscillatorWithoutGaussianValue := by
  norm_num [HasEliminatedOscillatorCoordinatesAt,
    HasGaussianIntegrationCalculationAt,
    eliminatedOscillatorWithoutGaussianValue]

structure TwoHistoryDensityReadout where
  planckValue : Real
  transitionAmplitudeValue : Complex
  squaredTransitionValue : Real
  unprimedActionValue : Real
  primedActionValue : Real
  unprimedHistorySlotValue : Nat
  primedHistorySlotValue : Nat
  densityPhaseValue : Complex

def HasSquaredTransitionElementAt
    (readout : TwoHistoryDensityReadout) : Prop :=
  readout.squaredTransitionValue =
    Complex.normSq readout.transitionAmplitudeValue

def HasTwoHistoryActionDifferenceAt
    (readout : TwoHistoryDensityReadout) : Prop :=
  0 < readout.planckValue ∧
    readout.unprimedHistorySlotValue ≠ readout.primedHistorySlotValue ∧
      readout.densityPhaseValue =
        Complex.exp
          (Complex.I *
              ((readout.unprimedActionValue -
                readout.primedActionValue : Real) : Complex) /
            (readout.planckValue : Complex))

noncomputable def squaredTransitionWithoutTwoHistories :
    TwoHistoryDensityReadout where
  planckValue := 1
  transitionAmplitudeValue := 1
  squaredTransitionValue := 1
  unprimedActionValue := 0
  primedActionValue := 0
  unprimedHistorySlotValue := 0
  primedHistorySlotValue := 0
  densityPhaseValue := 0

theorem squared_transition_element_does_not_supply_two_history_density_matrix :
    HasSquaredTransitionElementAt squaredTransitionWithoutTwoHistories ∧
      ¬HasTwoHistoryActionDifferenceAt
        squaredTransitionWithoutTwoHistories := by
  norm_num [HasSquaredTransitionElementAt,
    HasTwoHistoryActionDifferenceAt, squaredTransitionWithoutTwoHistories,
    Complex.normSq]

structure FinalOscillatorStateSumReadout where
  firstFinalStateProbabilityValue : Real
  secondFinalStateProbabilityValue : Real
  inclusiveProbabilityValue : Real

def HasEliminatedOscillatorWithFixedStateAt
    (readout : FinalOscillatorStateSumReadout) : Prop :=
  0 ≤ readout.firstFinalStateProbabilityValue ∧
    0 ≤ readout.secondFinalStateProbabilityValue

def HasInclusiveFinalStateSumAt
    (readout : FinalOscillatorStateSumReadout) : Prop :=
  readout.inclusiveProbabilityValue =
    readout.firstFinalStateProbabilityValue +
      readout.secondFinalStateProbabilityValue

def fixedFinalOscillatorReadout : FinalOscillatorStateSumReadout where
  firstFinalStateProbabilityValue := 1
  secondFinalStateProbabilityValue := 1
  inclusiveProbabilityValue := 1

theorem fixed_final_oscillator_state_does_not_supply_statistical_sum :
    HasEliminatedOscillatorWithFixedStateAt
        fixedFinalOscillatorReadout ∧
      ¬HasInclusiveFinalStateSumAt fixedFinalOscillatorReadout := by
  norm_num [HasEliminatedOscillatorWithFixedStateAt,
    HasInclusiveFinalStateSumAt, fixedFinalOscillatorReadout]

structure SpinExtensionReadout where
  spinMatrixDimensionValue : Nat
  vectorPotentialInteractionValue : Real
  magneticSpinCouplingValue : Real
  spinInteractionValue : Real
  pauliEquationResidualValue : Real

def HasSpinInteractionReplacementAt
    (readout : SpinExtensionReadout) : Prop :=
  readout.spinMatrixDimensionValue = 2 ∧
    readout.spinInteractionValue =
      readout.vectorPotentialInteractionValue +
        readout.magneticSpinCouplingValue

def HasPauliEquationAt
    (readout : SpinExtensionReadout) : Prop :=
  readout.pauliEquationResidualValue = 0

def spinReplacementWithoutPauliEquation : SpinExtensionReadout where
  spinMatrixDimensionValue := 2
  vectorPotentialInteractionValue := 0
  magneticSpinCouplingValue := 0
  spinInteractionValue := 0
  pauliEquationResidualValue := 1

theorem spin_interaction_replacement_does_not_supply_pauli_equation :
    HasSpinInteractionReplacementAt spinReplacementWithoutPauliEquation ∧
      ¬HasPauliEquationAt spinReplacementWithoutPauliEquation := by
  norm_num [HasSpinInteractionReplacementAt, HasPauliEquationAt,
    spinReplacementWithoutPauliEquation]

structure RelativisticExtensionReadout where
  coordinateCountValue : Nat
  parameterStepValue : Real
  parameterPeriodValue : Real
  kleinGordonLagrangianValue : Real
  diracModificationValue : Real
  modifiedDiracLagrangianValue : Real
  squaredDiracResidualValue : Real

def HasFourCoordinatePathAt
    (readout : RelativisticExtensionReadout) : Prop :=
  readout.coordinateCountValue = 4 ∧
    0 < readout.parameterStepValue

def HasSquaredDiracOperatorAt
    (readout : RelativisticExtensionReadout) : Prop :=
  0 < readout.parameterPeriodValue ∧
    readout.modifiedDiracLagrangianValue =
      readout.kleinGordonLagrangianValue +
        readout.diracModificationValue ∧
          readout.squaredDiracResidualValue = 0

def fourCoordinatePathWithoutDiracOperator :
    RelativisticExtensionReadout where
  coordinateCountValue := 4
  parameterStepValue := 1
  parameterPeriodValue := 1
  kleinGordonLagrangianValue := 0
  diracModificationValue := 0
  modifiedDiracLagrangianValue := 0
  squaredDiracResidualValue := 1

theorem four_coordinate_path_does_not_supply_squared_dirac_operator :
    HasFourCoordinatePathAt fourCoordinatePathWithoutDiracOperator ∧
      ¬HasSquaredDiracOperatorAt
        fourCoordinatePathWithoutDiracOperator := by
  norm_num [HasFourCoordinatePathAt, HasSquaredDiracOperatorAt,
    fourCoordinatePathWithoutDiracOperator]

structure FormalEquationInterpretationReadout where
  pauliEquationResidualValue : Real
  squaredDiracResidualValue : Real
  calibratedObservableCountValue : Nat
  predictionResidualValue : Real
  predictionToleranceValue : Real

def HasFormalEquationsAt
    (readout : FormalEquationInterpretationReadout) : Prop :=
  readout.pauliEquationResidualValue = 0 ∧
    readout.squaredDiracResidualValue = 0

def HasCalibratedPhysicalInterpretationAt
    (readout : FormalEquationInterpretationReadout) : Prop :=
  0 < readout.calibratedObservableCountValue ∧
    0 ≤ readout.predictionToleranceValue ∧
      |readout.predictionResidualValue| ≤
        readout.predictionToleranceValue

def formalEquationsWithoutInterpretation :
    FormalEquationInterpretationReadout where
  pauliEquationResidualValue := 0
  squaredDiracResidualValue := 0
  calibratedObservableCountValue := 0
  predictionResidualValue := 1
  predictionToleranceValue := 0

theorem formal_relativistic_equation_does_not_supply_physical_understanding :
    HasFormalEquationsAt formalEquationsWithoutInterpretation ∧
      ¬HasCalibratedPhysicalInterpretationAt
        formalEquationsWithoutInterpretation := by
  norm_num [HasFormalEquationsAt, HasCalibratedPhysicalInterpretationAt,
    formalEquationsWithoutInterpretation]

structure FormalScopeReadout where
  formalExtensionCountValue : Nat
  positionMeasurementCountValue : Nat
  unsupportedMeasurementCountValue : Nat
  newPredictionCountValue : Nat

def HasFormalExtensionsAt
    (readout : FormalScopeReadout) : Prop :=
  0 < readout.formalExtensionCountValue

def HasMeasurementAndPredictionLimitsAt
    (readout : FormalScopeReadout) : Prop :=
  0 < readout.positionMeasurementCountValue ∧
    0 < readout.unsupportedMeasurementCountValue ∧
      readout.newPredictionCountValue = 0

def formalExtensionsWithoutScopeLimits : FormalScopeReadout where
  formalExtensionCountValue := 2
  positionMeasurementCountValue := 1
  unsupportedMeasurementCountValue := 0
  newPredictionCountValue := 1

theorem formal_extensions_do_not_supply_measurement_and_prediction_limits :
    HasFormalExtensionsAt formalExtensionsWithoutScopeLimits ∧
      ¬HasMeasurementAndPredictionLimitsAt
        formalExtensionsWithoutScopeLimits := by
  norm_num [HasFormalExtensionsAt, HasMeasurementAndPredictionLimitsAt,
    formalExtensionsWithoutScopeLimits]

structure ActionPhaseGroundingReadout where
  phaseCompositionResidualValue : Real
  stationaryActionResidualValue : Real
  theoryPredictionValue : Real
  worldObservationValue : Real
  observationToleranceValue : Real

def HasCompleteTechnicalRouteAt
    (readout : ActionPhaseGroundingReadout) : Prop :=
  readout.phaseCompositionResidualValue = 0 ∧
    readout.stationaryActionResidualValue = 0

def HasTheoryWorldGroundingAt
    (readout : ActionPhaseGroundingReadout) : Prop :=
  0 ≤ readout.observationToleranceValue ∧
    |readout.theoryPredictionValue - readout.worldObservationValue| ≤
      readout.observationToleranceValue

def technicalRouteWithoutGrounding : ActionPhaseGroundingReadout where
  phaseCompositionResidualValue := 0
  stationaryActionResidualValue := 0
  theoryPredictionValue := 0
  worldObservationValue := 1
  observationToleranceValue := 0

def groundingWithoutTechnicalRoute : ActionPhaseGroundingReadout where
  phaseCompositionResidualValue := 1
  stationaryActionResidualValue := 1
  theoryPredictionValue := 1
  worldObservationValue := 1
  observationToleranceValue := 0

theorem technical_completion_does_not_supply_theory_world_grounding :
    HasCompleteTechnicalRouteAt technicalRouteWithoutGrounding ∧
      ¬HasTheoryWorldGroundingAt technicalRouteWithoutGrounding := by
  norm_num [HasCompleteTechnicalRouteAt, HasTheoryWorldGroundingAt,
    technicalRouteWithoutGrounding]

theorem theory_world_grounding_does_not_reconstruct_technical_route :
    HasTheoryWorldGroundingAt groundingWithoutTechnicalRoute ∧
      ¬HasCompleteTechnicalRouteAt groundingWithoutTechnicalRoute := by
  norm_num [HasCompleteTechnicalRouteAt, HasTheoryWorldGroundingAt,
    groundingWithoutTechnicalRoute]

end Countermodels

end Framework

end PhysicsLogic.Papers.Feynman1948
