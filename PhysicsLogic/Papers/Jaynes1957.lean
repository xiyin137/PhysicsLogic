import PhysicsLogic.Framework.CanonicalGibbsNormalization
import PhysicsLogic.Paradigm.EntropyAndIrreversibility
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Formal Logic of Jaynes 1957

This module parses the logic of both parts of E. T. Jaynes's 1957
information-theoretic statistical-mechanics program. It keeps statistical
inference, physical state enumeration, macroscopic concentration,
thermodynamic interpretation, microscopic dynamics, information loss, and
controlled relaxation approximations logically distinct.

Shannon uniqueness, constrained optimization, matrix algebra, concentration
estimates, the subjective H theorem, spectral calculations, and perturbation
theory occur as named proposition-valued hypotheses with exact outputs. The
printed discrete expectation, normalization, Shannon entropy, canonical
weight, logarithmic normalization, and partition-sum equations are retained
as real-valued propositions. Lean checks the deductions from those outputs
without claiming to reproduce the calculations.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Jaynes1957

open PhysicsLogic.Philosophy
open PhysicsLogic.Framework
open PhysicsLogic.Paradigm

universe u

/-- Jaynes's source argument is constrained epistemic inference, not a
Markov-chain, ergodicity, or molecular-dynamics derivation. -/
inductive JaynesCanonicalGibbsDerivation where
  | shannonMaximumEntropyMeanEnergyAndDiscretePartition
deriving DecidableEq, Repr

structure Jaynes1957Types where
  System : Type u
  PhysicalState : Type u
  Macrostate : Type u
  Information : Type u
  Constraint : Type u
  ProbabilityAssignment : Type u
  EntropyRule : Type u
  EntropyValue : Type u
  Event : Type u
  Number : Type u
  Observable : Type u
  Prediction : Type u
  Regime : Type u
  Energy : Type u
  Temperature : Type u
  Quantity : Type u
  Conjugate : Type u
  Bath : Type u
  PureState : Type u
  Array : Type u
  DensityMatrix : Type u
  Operator : Type u
  Experiment : Type u
  Ensemble : Type u
  Time : Type u
  Perturbation : Type u
  Transformation : Type u
  History : Type u
  Rate : Type u
  MixingMap : Type u
  Approximation : Type u
  CorrelationTime : Type u
  TimeStep : Type u
  Spin : Type u
  AngularVelocity : Type u
  Polarization : Type u
  Subsystem : Type u

namespace JaynesFramework

/-- Physical values occurring in the heat-bath and thermometer calculation
on Part I, p. 628, equations (5.4)-(5.10). -/
structure ThermometerFactorizationReadout where
  bathLevelSpacingValue : Real
  macroscopicEnergyResolutionValue : Real
  bathMechanicalParameterVariationValue : Real
  interactionEnergyValue : Real
  systemEnergyScaleValue : Real
  bathEnergyScaleValue : Real
  nonEnergyTransferValue : Real
  firstSystemWeightValue : Real
  secondSystemWeightValue : Real
  firstBathWeightValue : Real
  secondBathWeightValue : Real
  systemPartitionValue : Real
  bathPartitionValue : Real
  jointPartitionValue : Real
  firstSystemProbabilityValue : Real
  secondSystemProbabilityValue : Real
  firstBathProbabilityValue : Real
  secondBathProbabilityValue : Real
  jointFirstStateProbabilityValue : Real
  bathEntropySlopeValue : Real
  energyConjugateValue : Real
  temperatureValue : Real
  systemEntropyValue : Real
  bathEntropyValue : Real
  jointEntropyValue : Real

/-- The original rotating nuclear-spin example, Part I, p. 629,
equations (5.12)-(5.17), specialized to spin one-half. -/
structure RotationalPolarizationReadout where
  boltzmannConstantValue : Real
  temperatureValue : Real
  inverseTemperatureValue : Real
  reducedPlanckValue : Real
  angularVelocityValue : Real
  momentOfInertiaValue : Real
  bathAngularMomentumValue : Real
  angularMomentumConjugateValue : Real
  firstSpinEnergyValue : Real
  secondSpinEnergyValue : Real
  spinEnergyTransferValue : Real
  firstSpinProjectionValue : Real
  secondSpinProjectionValue : Real
  firstSpinWeightValue : Real
  secondSpinWeightValue : Real
  spinPartitionValue : Real
  firstSpinProbabilityValue : Real
  secondSpinProbabilityValue : Real
  spinPolarizationValue : Real
  larmorFrequencyValue : Real
  appliedMagneticFieldValue : Real

/-- Two normalized real two-state arrays representing one density matrix,
the finite real specialization of Part II, equations (7.2) and (7.5). -/
structure DensityArrayReadout where
  firstArrayWeightValue : Real
  secondArrayWeightValue : Real
  firstStateFirstAmplitudeValue : Real
  firstStateSecondAmplitudeValue : Real
  secondStateFirstAmplitudeValue : Real
  secondStateSecondAmplitudeValue : Real
  firstAlternativeWeightValue : Real
  secondAlternativeWeightValue : Real
  firstAlternativeFirstAmplitudeValue : Real
  firstAlternativeSecondAmplitudeValue : Real
  secondAlternativeFirstAmplitudeValue : Real
  secondAlternativeSecondAmplitudeValue : Real
  firstDensityDiagonalValue : Real
  secondDensityDiagonalValue : Real
  densityOffDiagonalValue : Real

/-- The four joint probabilities, reduced marginals, additive means,
correlations, and entropies in Part II, equations (11.3)-(11.5). -/
structure CorrelationRemovalReadout where
  jointFirstFirstProbabilityValue : Real
  jointFirstSecondProbabilityValue : Real
  jointSecondFirstProbabilityValue : Real
  jointSecondSecondProbabilityValue : Real
  firstSubsystemFirstProbabilityValue : Real
  firstSubsystemSecondProbabilityValue : Real
  secondSubsystemFirstProbabilityValue : Real
  secondSubsystemSecondProbabilityValue : Real
  productFirstFirstProbabilityValue : Real
  productFirstSecondProbabilityValue : Real
  productSecondFirstProbabilityValue : Real
  productSecondSecondProbabilityValue : Real
  firstSubsystemFirstObservableValue : Real
  firstSubsystemSecondObservableValue : Real
  secondSubsystemFirstObservableValue : Real
  secondSubsystemSecondObservableValue : Real
  originalAdditiveMeanValue : Real
  productAdditiveMeanValue : Real
  originalCorrelationValue : Real
  productCorrelationValue : Real
  originalJointEntropyValue : Real
  firstSubsystemEntropyValue : Real
  secondSubsystemEntropyValue : Real
  productJointEntropyValue : Real
  exactInitialEntropyValue : Real
  exactFinalEntropyValue : Real

end JaynesFramework

/-!
The temporal context exposes the information that an instantaneous density
matrix suppresses. It lets the information-game and non-Markovian arguments
be stated as ordinary quantified propositions.
-/
structure TemporalPredictionContext
    (History Time DensityMatrix Rate Perturbation : Type u) where
  densityAt : History -> Time -> DensityMatrix
  rateAt : History -> Time -> Rate
  compatibleWith : History -> Perturbation -> Prop
  sameTemporalPredictions : History -> History -> Prop

namespace TemporalPredictionContext

variable
  {History Time DensityMatrix Rate Perturbation : Type u}

def SamePerturbationKnowledge
    (context :
      TemporalPredictionContext
        History Time DensityMatrix Rate Perturbation)
    (left right : History) : Prop :=
  forall perturbation,
    context.compatibleWith left perturbation ↔
      context.compatibleWith right perturbation

def TemporallyCompleteAt
    (context :
      TemporalPredictionContext
        History Time DensityMatrix Rate Perturbation)
    (density : DensityMatrix) (time : Time) : Prop :=
  forall left right,
    context.densityAt left time = density ->
      context.densityAt right time = density ->
        context.SamePerturbationKnowledge left right ->
          context.sameTemporalPredictions left right

def InformationGameWitness
    (context :
      TemporalPredictionContext
        History Time DensityMatrix Rate Perturbation)
    (density : DensityMatrix) (time : Time) : Prop :=
  exists left right,
    context.densityAt left time = density ∧
      context.densityAt right time = density ∧
        context.SamePerturbationKnowledge left right ∧
          ¬context.sameTemporalPredictions left right

theorem information_game_witness_excludes_temporal_completeness
    (context :
      TemporalPredictionContext
        History Time DensityMatrix Rate Perturbation)
    (density : DensityMatrix) (time : Time)
    (witness : context.InformationGameWitness density time) :
    ¬context.TemporallyCompleteAt density time := by
  intro complete
  rcases witness with
    ⟨left, right, leftDensity, rightDensity, samePerturbations, different⟩
  exact different
    (complete left right leftDensity rightDensity samePerturbations)

def StateLocalRateLaw
    (context :
      TemporalPredictionContext
        History Time DensityMatrix Rate Perturbation) : Prop :=
  forall left right time,
    context.densityAt left time = context.densityAt right time ->
      context.rateAt left time = context.rateAt right time

def HistoryDependenceWitness
    (context :
      TemporalPredictionContext
        History Time DensityMatrix Rate Perturbation) : Prop :=
  exists left right time,
    context.densityAt left time = context.densityAt right time ∧
      context.rateAt left time ≠ context.rateAt right time

theorem history_dependence_excludes_state_local_rate_law
    (context :
      TemporalPredictionContext
        History Time DensityMatrix Rate Perturbation)
    (witness : context.HistoryDependenceWitness) :
    ¬context.StateLocalRateLaw := by
  intro rateLaw
  rcases witness with ⟨left, right, time, sameDensity, differentRate⟩
  exact differentRate (rateLaw left right time sameDensity)

end TemporalPredictionContext

structure JaynesFramework (T : Jaynes1957Types) where
  selectedSystem : T.System
  selectedInformation : T.Information
  selectedConstraint : T.Constraint
  selectedAssignment : T.ProbabilityAssignment
  canonicalAssignment : T.ProbabilityAssignment
  selectedEntropyRule : T.EntropyRule
  selectedEvent : T.Event
  selectedNumber : T.Number
  selectedObservable : T.Observable
  selectedPrediction : T.Prediction
  equilibriumRegime : T.Regime
  experimentalRegime : T.Regime
  semiclassicalRegime : T.Regime
  fullQuantumRegime : T.Regime
  selectedEnergy : T.Energy
  enumeratedPossibilities : List T.PhysicalState
  enumeratedEnergyStates : List T.PhysicalState
  selectedTemperature : T.Temperature
  selectedQuantity : T.Quantity
  selectedConjugate : T.Conjugate
  selectedBath : T.Bath
  selectedThermometerReadout : JaynesFramework.ThermometerFactorizationReadout
  selectedSpin : T.Spin
  selectedAngularVelocity : T.AngularVelocity
  selectedPolarization : T.Polarization
  selectedRotationalReadout : JaynesFramework.RotationalPolarizationReadout
  selectedArray : T.Array
  orthogonalArray : T.Array
  selectedDensityArrayReadout : JaynesFramework.DensityArrayReadout
  candidateMinimalArray : T.Array
  selectedCandidateState : T.PureState
  selectedArrayProbability : T.Number
  selectedMeasurementProbability : T.Number
  selectedDensity : T.DensityMatrix
  unitarilyEvolvedDensity : T.DensityMatrix
  mixedDensity : T.DensityMatrix
  selectedCorrelationRemovalReadout : JaynesFramework.CorrelationRemovalReadout
  canonicalDensity : T.DensityMatrix
  completeDensity : T.DensityMatrix
  reducedDensity : T.DensityMatrix
  selectedOperator : T.Operator
  secondOperator : T.Operator
  singleSystemExperiment : T.Experiment
  correlatedExperiment : T.Experiment
  selectedEnsemble : T.Ensemble
  initialTime : T.Time
  transferTime : T.Time
  selectedPerturbation : T.Perturbation
  unitaryTransformation : T.Transformation
  mixtureTransformation : T.Transformation
  selectedMixingMap : T.MixingMap
  semiclassicalApproximation : T.Approximation
  selectedCorrelationTime : T.CorrelationTime
  selectedTimeStep : T.TimeStep
  selectedSubsystem : T.Subsystem

  assignmentProbabilityValueAt :
    T.ProbabilityAssignment -> T.PhysicalState -> Real
  constraintFunctionValueAt : T.Constraint -> T.PhysicalState -> Real
  constraintExpectationValueAt : T.Information -> T.Constraint -> Real
  entropyScaleValueAt : T.EntropyRule -> Real
  entropyFunctionalValueAt :
    T.EntropyRule -> T.ProbabilityAssignment -> Real
  energyLevelValueAt : T.Energy -> T.PhysicalState -> Real
  canonicalNormalizationMultiplierValueAt :
    T.ProbabilityAssignment -> Real
  canonicalEnergyMultiplierValueAt : T.Energy -> Real
  canonicalPartitionValueAt : T.ProbabilityAssignment -> Real

  partialInformation : T.Information -> Prop
  possibilityEnumerationAt :
    List T.PhysicalState -> T.Information -> Prop
  constraintKnown : T.Information -> T.Constraint -> Prop
  constraintsUnderdetermineAssignment : T.Information -> Prop
  assignmentAdmissible :
    T.ProbabilityAssignment -> T.Information -> Prop
  assignmentSatisfiesConstraint :
    T.ProbabilityAssignment -> T.Constraint -> Prop
  informationRulesOut : T.Information -> T.PhysicalState -> Prop
  assignmentPositiveOn :
    T.ProbabilityAssignment -> T.PhysicalState -> Prop
  entropyRuleContinuous : T.EntropyRule -> Prop
  entropyRuleMonotoneForEquiprobableAlternatives : T.EntropyRule -> Prop
  entropyRuleSatisfiesCompositionLaw : T.EntropyRule -> Prop
  entropyRuleIsShannon : T.EntropyRule -> Prop
  entropyRuleUniqueUpToPositiveScale : T.EntropyRule -> Prop
  assignmentMaximizesEntropy :
    T.ProbabilityAssignment -> T.EntropyRule -> T.Information -> Prop
  assignmentLeastCommitted :
    T.ProbabilityAssignment -> T.Information -> Prop
  assignmentGives :
    T.ProbabilityAssignment -> T.Event -> T.Number -> T.Regime -> Prop
  epistemicProbability :
    T.Information -> T.Event -> T.Number -> T.Regime -> Prop
  objectiveChance :
    T.PhysicalState -> T.Event -> T.Number -> T.Regime -> Prop
  ensembleFrequency :
    T.Ensemble -> T.Event -> T.Number -> T.Regime -> Prop
  informationAdmissibleFor :
    T.Information -> T.PhysicalState -> T.Regime -> Prop

  energyLevelsEnumerated : T.System -> Prop
  energyStateEnumerationAt :
    List T.PhysicalState -> T.System -> Prop
  meanEnergyConstrained : T.Information -> T.Energy -> Prop
  canonicalExponentialForm :
    T.ProbabilityAssignment -> T.Energy -> Prop
  partitionRelationsHold : T.ProbabilityAssignment -> Prop
  canonicalEquilibriumInference :
    T.System -> T.ProbabilityAssignment -> T.Regime -> Prop
  microscopicDynamicsDerivedFromInference :
    T.ProbabilityAssignment -> Prop

  distributionSharpFor :
    T.ProbabilityAssignment -> T.Observable -> Prop
  distributionBroadFor :
    T.ProbabilityAssignment -> T.Observable -> Prop
  predictsFrom :
    T.ProbabilityAssignment -> T.Observable -> T.Prediction -> Prop
  macroscopicUniformity : T.System -> T.Observable -> Prop
  predictionExperimentallyTestable : T.Prediction -> Prop
  experimentDisagreesWith : T.Prediction -> Prop
  physicalStateEnumerationComplete : T.System -> Prop
  evidenceForMissingPhysicalStructure : T.System -> Prop

  statisticallyConjugate : T.Quantity -> T.Conjugate -> Prop
  selectedQuantityIsEnergy : T.Quantity -> T.Energy -> Prop
  heatBathConditions : T.Bath -> Prop
  thermalContact : T.System -> T.Bath -> Prop
  weakInteraction : T.System -> T.Bath -> Prop
  onlyEnergyTransferred : T.System -> T.Bath -> Prop
  thermometerCalibrated : T.Bath -> T.Temperature -> Prop
  jointAssignmentFactorizes :
    T.System -> T.Bath -> T.ProbabilityAssignment -> Prop
  conjugateRepresentsReciprocalTemperature :
    T.Conjugate -> T.Temperature -> Prop
  macroOf : T.DensityMatrix -> T.Macrostate
  thermodynamicEntropyValue : T.Macrostate -> T.Regime -> T.EntropyValue
  informationEntropyValue : T.DensityMatrix -> T.Regime -> T.EntropyValue
  entropyLe : T.EntropyValue -> T.EntropyValue -> Prop
  entropyLt : T.EntropyValue -> T.EntropyValue -> Prop
  thermodynamicDictionaryApplies : T.System -> T.Regime -> Prop

  angularMomentumExchangeOnly : T.System -> T.Bath -> Prop
  bathRotatesAt : T.Bath -> T.AngularVelocity -> Prop
  spinPolarizedAs : T.Spin -> T.Polarization -> Prop
  polarizationEquivalentToLarmorResponse :
    T.Polarization -> T.AngularVelocity -> Prop
  microscopicPolarizationMechanismSpecified : T.System -> Prop

  arrayRepresentsInformation : T.Array -> T.Information -> Prop
  densityMatrixOf : T.Array -> T.DensityMatrix -> Prop
  arraysDiffer : T.Array -> T.Array -> Prop
  arrayMinimalForDensity : T.Array -> T.DensityMatrix -> Prop
  pureStateInArray : T.PureState -> T.Array -> Prop
  arrayProbabilityOf : T.Array -> T.PureState -> T.Number -> Prop
  measurementProbabilityOfPureState :
    T.DensityMatrix -> T.PureState -> T.Number -> Prop
  probabilityNoLessThan : T.Number -> T.Number -> Prop
  pureStateEigenstateOfDensity :
    T.PureState -> T.DensityMatrix -> Prop
  densityPredictsExpectation :
    T.DensityMatrix -> T.Operator -> T.Number -> Prop
  densityPredictsMeasurementProbability :
    T.DensityMatrix -> T.Event -> T.Number -> Prop
  arrayOrthogonal : T.Array -> Prop
  arrayEntropyValue : T.Array -> T.EntropyValue
  vonNeumannEntropyValue : T.DensityMatrix -> T.EntropyValue
  arrayEntropyNoLessThan : T.Array -> T.Array -> Prop
  densitySufficientFor : T.DensityMatrix -> T.Experiment -> Prop
  densityCompleteFor : T.DensityMatrix -> T.System -> Prop
  probabilityEmpiricallyVerifiableFor :
    T.DensityMatrix -> T.Experiment -> Prop
  relinquishesMutualPredictionsFor :
    T.DensityMatrix -> T.Experiment -> Prop

  operatorExpectationKnown : T.Information -> T.Operator -> Prop
  operatorsNeedNotCommute : T.Operator -> T.Operator -> Prop
  densityMaximizesEntropy :
    T.DensityMatrix -> T.Information -> Prop
  exponentialDensityMatrix : T.DensityMatrix -> T.Information -> Prop
  directProductFactorizes : T.DensityMatrix -> Prop
  noncommutingConstraintsHandledTogether : T.DensityMatrix -> Prop

  transforms :
    T.Transformation -> T.DensityMatrix -> T.DensityMatrix -> Prop
  transformationUnitary : T.Transformation -> Prop
  removesCoherences : T.Transformation -> Prop
  removesCorrelations : T.Transformation -> Prop
  predictiveInformationLostBy : T.Transformation -> Prop
  unknownPerturbationMixture : T.Transformation -> T.Perturbation -> Prop
  signalEntropyValue : T.Perturbation -> T.EntropyValue
  entropyIncreaseBoundedBySignal :
    T.Transformation -> T.Perturbation -> T.Regime -> Prop
  microscopicProcessIrreversible : T.Transformation -> Prop
  epistemicPredictionIrreversible : T.Transformation -> Prop
  entropyTemporallyMonotoneFrom : T.Time -> Prop

  temporalPrediction :
    TemporalPredictionContext
      T.History T.Time T.DensityMatrix T.Rate T.Perturbation
  entropyOrderFollowsInformationTransfer : T.Time -> T.Time -> Prop

  repeatedMixing : T.MixingMap -> Prop
  entropySequenceConverges : T.MixingMap -> Prop
  uniqueUnitModulusMode : T.MixingMap -> Prop
  additionalUnitModulusMode : T.MixingMap -> Prop
  approachesMaximallyMixedState : T.MixingMap -> Prop
  retainsInitialInformation : T.MixingMap -> Prop
  establishesFiniteTemperatureEquilibrium : T.MixingMap -> Prop

  stationaryStochasticPerturbation : T.Perturbation -> Prop
  weakPerturbation : T.Perturbation -> Prop
  correlationTimeShortRelativeTo :
    T.CorrelationTime -> T.TimeStep -> Prop
  stepLongEnoughToForgetCorrelations :
    T.TimeStep -> T.CorrelationTime -> Prop
  stateChangesPerturbativelyOver : T.TimeStep -> Prop
  approximateCompositionLaw : T.Approximation -> Prop
  exactGroupLaw : T.Approximation -> Prop
  localRateEquationValid : T.Approximation -> T.Regime -> Prop
  approximationValidAt : T.Approximation -> T.Regime -> Prop

  perturbationCommutesWithUnperturbedHamiltonian :
    T.Perturbation -> Prop
  perturbationGaussian : T.Perturbation -> Prop
  populationsFixed : T.DensityMatrix -> Prop
  coherencesDamped : T.DensityMatrix -> Prop
  exactRelaxationFasterThanResetApproximation : T.Approximation -> Prop
  approximationInjectsFalseInformation : T.Approximation -> Prop

  secondOrderPerturbationValid : T.Approximation -> Prop
  secularConditionsHold : T.Approximation -> Prop
  semiclassicalTransitionRatesSymmetric : T.Approximation -> Prop
  quantumBathTreated : T.Bath -> Prop
  quantumBathTransitionRatesUnequal : T.Bath -> Prop
  approachesFiniteTemperatureBoltzmannState : T.Bath -> Prop
  fullQuantumBathTreatmentSupplied : T.System -> Prop

  projectsTo : T.DensityMatrix -> T.Subsystem -> T.DensityMatrix -> Prop
  totalObservableAdditive : T.Operator -> T.Subsystem -> Prop
  globalObservableDistributionSharp :
    T.DensityMatrix -> T.Operator -> Prop
  predictedMean : T.DensityMatrix -> T.Operator -> T.Number -> Prop
  subsystemMeanSumsToGlobalMean :
    T.DensityMatrix -> T.DensityMatrix -> T.Operator -> Prop
  predictionReliabilityAssessableFrom :
    T.DensityMatrix -> T.Experiment -> Prop

  reverseTime : T.Time -> T.Time
  positiveTime : T.Time -> Prop
  densityEvolves :
    T.Time -> T.DensityMatrix -> T.DensityMatrix -> Prop
  stationaryDensity : T.DensityMatrix -> T.Regime -> Prop
  equilibriumMacrostate : T.Macrostate -> T.Regime -> Prop
  typicalDensity : T.DensityMatrix -> T.Regime -> Prop
  attractsDensity :
    T.DensityMatrix -> T.DensityMatrix -> T.Regime -> Prop

namespace JaynesFramework

variable {T : Jaynes1957Types}

/-! ## Part I: inference, canonical form, and physical interpretation -/

/-! ### Part I, equations (2.1), (2.2), and (2.3) value data -/

/-- The boundary extension of the printed term p_i log p_i. Jaynes works
with probability values, so the zero-probability boundary contributes zero
rather than asking Lean's totalized logarithm to carry that convention
silently. -/
noncomputable def shannonEntropyTermValue (probability : Real) : Real :=
  if probability = 0 then 0 else probability * Real.log probability

/-- Jaynes's p. 621 equation (2.1): the known expectation of f(x) is the
finite probability-weighted sum over the selected discrete possibilities. -/
def EquationTwoOneExpectationConstraintFormulaAt
    (framework : JaynesFramework T) : Prop :=
  framework.constraintExpectationValueAt
      framework.selectedInformation framework.selectedConstraint =
    (framework.enumeratedPossibilities.map fun state =>
      framework.assignmentProbabilityValueAt
          framework.selectedAssignment state *
        framework.constraintFunctionValueAt
          framework.selectedConstraint state).sum

/-- Jaynes's p. 621 equation (2.2): the selected probability values normalize
to one over the same discrete possibility enumeration. -/
def EquationTwoTwoNormalizationFormulaAt
    (framework : JaynesFramework T) : Prop :=
  (framework.enumeratedPossibilities.map fun state =>
      framework.assignmentProbabilityValueAt
        framework.selectedAssignment state).sum = 1

/-- The probability-domain hypothesis implicit in equations (2.1)-(2.3).
The finite list is separately certified as the selected possibility
enumeration, and every displayed p_i is a nonnegative real probability. -/
def ProbabilityValuesNonnegativeOnEnumeratedPossibilitiesAt
    (framework : JaynesFramework T) : Prop :=
  ∀ state,
    state ∈ framework.enumeratedPossibilities ->
      0 ≤ framework.assignmentProbabilityValueAt
        framework.selectedAssignment state

/-- A candidate probability assignment on Jaynes's selected finite
possibility list. This is the domain on which the printed Shannon functional
is asserted before the constrained optimizer chooses the selected
assignment. -/
def ProbabilityAssignmentOnEnumeratedPossibilitiesAt
    (framework : JaynesFramework T)
    (assignment : T.ProbabilityAssignment) : Prop :=
  (∀ state,
    state ∈ framework.enumeratedPossibilities ->
      0 ≤ framework.assignmentProbabilityValueAt assignment state) ∧
    (framework.enumeratedPossibilities.map fun state =>
      framework.assignmentProbabilityValueAt assignment state).sum = 1

/-- Jaynes's p. 622 equation (2.3): Shannon entropy is
S(p) = -K sum_i p_i log p_i, with K strictly positive, for every
probability assignment on the selected discrete possibility list. -/
def EquationTwoThreeShannonEntropyFormulaAt
    (framework : JaynesFramework T) : Prop :=
  0 < framework.entropyScaleValueAt framework.selectedEntropyRule ∧
    ∀ assignment,
      framework.ProbabilityAssignmentOnEnumeratedPossibilitiesAt assignment ->
        framework.entropyFunctionalValueAt
            framework.selectedEntropyRule assignment =
          -framework.entropyScaleValueAt framework.selectedEntropyRule *
            (framework.enumeratedPossibilities.map fun state =>
              shannonEntropyTermValue
                (framework.assignmentProbabilityValueAt
                  assignment state)).sum

/-- The p. 621 constraint data: a finite possibility enumeration, genuine
nonnegative probability values, and the printed equations (2.1) and (2.2). -/
def EquationsTwoOneAndTwoConstraintFormulaAt
    (framework : JaynesFramework T) : Prop :=
  framework.possibilityEnumerationAt
      framework.enumeratedPossibilities framework.selectedInformation ∧
    framework.ProbabilityValuesNonnegativeOnEnumeratedPossibilitiesAt ∧
      framework.EquationTwoOneExpectationConstraintFormulaAt ∧
        framework.EquationTwoTwoNormalizationFormulaAt

/-- The value-level maximum-entropy formula bundle retained by the selected
inference: the given constraints (2.1)-(2.2) and Shannon's entropy (2.3). -/
def EquationsTwoOneTwoAndThreeMaximumEntropyFormulaAt
    (framework : JaynesFramework T) : Prop :=
  framework.EquationsTwoOneAndTwoConstraintFormulaAt ∧
    framework.EquationTwoThreeShannonEntropyFormulaAt

/-! ### Part I, equations (2.4), (2.6), and (2.7) value data -/

/-- Jaynes's p. 623 equation (2.4) one-constraint weight
exp(-lambda - mu f(x_i)), specialized here to the selected energy
constraint. This helper is isolated so a finite countermodel can distinguish
the printed value from a named canonical-exponential predicate. -/
noncomputable def equationTwoFourCanonicalWeightValue
    (normalizationMultiplier energyMultiplier energyValue : Real) : Real :=
  Real.exp (-normalizationMultiplier - energyMultiplier * energyValue)

/-- Jaynes's p. 623 equation (2.7), specialized to the selected enumerated
energy states: Z(mu) = sum_i exp(-mu E_i). -/
noncomputable def equationTwoSevenPartitionValueAt
    (framework : JaynesFramework T) : Real :=
  (framework.enumeratedEnergyStates.map fun state =>
      Real.exp
        (-framework.canonicalEnergyMultiplierValueAt framework.selectedEnergy *
          framework.energyLevelValueAt framework.selectedEnergy state)).sum

/-- Jaynes's p. 623 equation (2.4), specialized to each state in the
selected energy-level enumeration. -/
def EquationTwoFourCanonicalWeightFormulaAt
    (framework : JaynesFramework T) : Prop :=
  ∀ state,
    state ∈ framework.enumeratedEnergyStates ->
      framework.assignmentProbabilityValueAt
          framework.canonicalAssignment state =
        equationTwoFourCanonicalWeightValue
          (framework.canonicalNormalizationMultiplierValueAt
            framework.canonicalAssignment)
          (framework.canonicalEnergyMultiplierValueAt framework.selectedEnergy)
          (framework.energyLevelValueAt framework.selectedEnergy state)

/-- Jaynes's p. 623 equation (2.6): the normalization multiplier is
lambda = ln Z(mu). -/
def EquationTwoSixNormalizationFormulaAt
    (framework : JaynesFramework T) : Prop :=
  framework.canonicalNormalizationMultiplierValueAt
      framework.canonicalAssignment =
    Real.log
      (framework.canonicalPartitionValueAt framework.canonicalAssignment)

/-- Jaynes's p. 623 equation (2.7), with a positive selected partition
value and the explicit finite sum over the selected energy-state list. -/
def EquationTwoSevenPartitionFormulaAt
    (framework : JaynesFramework T) : Prop :=
  0 < framework.canonicalPartitionValueAt framework.canonicalAssignment ∧
    framework.canonicalPartitionValueAt framework.canonicalAssignment =
      framework.equationTwoSevenPartitionValueAt

/-- The paper-local value bundle retained by the selected canonical
calculation. The state list is certified separately as an energy-level
enumeration; these equalities do not pretend to redo Jaynes's constrained
optimization. -/
def EquationsTwoFourSixAndSevenCanonicalFormulaAt
    (framework : JaynesFramework T) : Prop :=
  framework.EquationTwoFourCanonicalWeightFormulaAt ∧
    framework.EquationTwoSixNormalizationFormulaAt ∧
      framework.EquationTwoSevenPartitionFormulaAt

def MaximumEntropySetup
    (framework : JaynesFramework T) : Prop :=
  framework.partialInformation framework.selectedInformation ∧
    framework.constraintKnown
      framework.selectedInformation framework.selectedConstraint ∧
    framework.constraintsUnderdetermineAssignment
      framework.selectedInformation ∧
    framework.entropyRuleContinuous framework.selectedEntropyRule ∧
    framework.entropyRuleMonotoneForEquiprobableAlternatives
      framework.selectedEntropyRule ∧
    framework.entropyRuleSatisfiesCompositionLaw
      framework.selectedEntropyRule

def ShannonUniquenessCalculation
    (framework : JaynesFramework T) : Prop :=
  framework.MaximumEntropySetup →
    framework.entropyRuleIsShannon framework.selectedEntropyRule ∧
      framework.entropyRuleUniqueUpToPositiveScale
        framework.selectedEntropyRule ∧
      framework.EquationTwoThreeShannonEntropyFormulaAt

def ConstrainedMaximumEntropyCalculation
    (framework : JaynesFramework T) : Prop :=
  framework.MaximumEntropySetup →
    framework.EquationsTwoOneAndTwoConstraintFormulaAt →
      framework.EquationTwoThreeShannonEntropyFormulaAt →
        framework.entropyRuleIsShannon framework.selectedEntropyRule →
          framework.assignmentAdmissible
              framework.selectedAssignment framework.selectedInformation ∧
            framework.assignmentSatisfiesConstraint
              framework.selectedAssignment framework.selectedConstraint ∧
            framework.assignmentMaximizesEntropy
              framework.selectedAssignment framework.selectedEntropyRule
                framework.selectedInformation ∧
            framework.assignmentLeastCommitted
              framework.selectedAssignment framework.selectedInformation ∧
            (∀ state,
              ¬framework.informationRulesOut framework.selectedInformation state →
                framework.assignmentPositiveOn framework.selectedAssignment state) ∧
            framework.assignmentGives
              framework.selectedAssignment framework.selectedEvent
                framework.selectedNumber framework.equilibriumRegime ∧
            framework.epistemicProbability
              framework.selectedInformation framework.selectedEvent
                framework.selectedNumber framework.equilibriumRegime

def MaximumEntropyInferenceResult
    (framework : JaynesFramework T) : Prop :=
  framework.EquationsTwoOneTwoAndThreeMaximumEntropyFormulaAt ∧
    framework.entropyRuleIsShannon framework.selectedEntropyRule ∧
      framework.entropyRuleUniqueUpToPositiveScale
        framework.selectedEntropyRule ∧
      framework.assignmentAdmissible
        framework.selectedAssignment framework.selectedInformation ∧
      framework.assignmentSatisfiesConstraint
        framework.selectedAssignment framework.selectedConstraint ∧
      framework.assignmentMaximizesEntropy
        framework.selectedAssignment framework.selectedEntropyRule
          framework.selectedInformation ∧
      framework.assignmentLeastCommitted
        framework.selectedAssignment framework.selectedInformation ∧
      (∀ state,
        ¬framework.informationRulesOut framework.selectedInformation state →
          framework.assignmentPositiveOn framework.selectedAssignment state) ∧
      framework.epistemicProbability
        framework.selectedInformation framework.selectedEvent
          framework.selectedNumber framework.equilibriumRegime

/-- Appendix A's imported uniqueness calculation retains the literal
equation (2.3), not only the name of the Shannon rule. -/
theorem shannon_uniqueness_retains_equation_two_three
    (framework : JaynesFramework T)
    (setup : framework.MaximumEntropySetup)
    (uniqueness : framework.ShannonUniquenessCalculation) :
    framework.EquationTwoThreeShannonEntropyFormulaAt :=
  (uniqueness setup).2.2

theorem shannon_consistency_and_constrained_optimization_establish_maximum_entropy_inference
    (framework : JaynesFramework T)
    (setup : framework.MaximumEntropySetup)
    (constraintFormula :
      framework.EquationsTwoOneAndTwoConstraintFormulaAt)
    (shannonFormula :
      framework.EquationTwoThreeShannonEntropyFormulaAt)
    (uniqueness : framework.ShannonUniquenessCalculation)
    (optimization : framework.ConstrainedMaximumEntropyCalculation) :
    framework.MaximumEntropyInferenceResult := by
  have shannon := uniqueness setup
  have selected :=
    optimization setup constraintFormula shannonFormula shannon.1
  exact
    ⟨⟨constraintFormula, shannonFormula⟩, shannon.1, shannon.2.1,
      selected.1, selected.2.1, selected.2.2.1,
      selected.2.2.2.1, selected.2.2.2.2.1,
      selected.2.2.2.2.2.2⟩

/-- The selected maximum-entropy result retains the actual equations
(2.1)-(2.3), not only a named maximum-entropy predicate. -/
theorem maximum_entropy_inference_retains_equations_two_one_two_and_three
    (framework : JaynesFramework T)
    (result : framework.MaximumEntropyInferenceResult) :
    framework.EquationsTwoOneTwoAndThreeMaximumEntropyFormulaAt :=
  result.1

def CanonicalInferenceSetup
    (framework : JaynesFramework T) : Prop :=
  framework.MaximumEntropyInferenceResult ∧
    framework.energyLevelsEnumerated framework.selectedSystem ∧
    framework.energyStateEnumerationAt
      framework.enumeratedEnergyStates framework.selectedSystem ∧
      framework.meanEnergyConstrained
        framework.selectedInformation framework.selectedEnergy

def CanonicalPartitionCalculation
    (framework : JaynesFramework T) : Prop :=
  framework.CanonicalInferenceSetup →
    framework.canonicalExponentialForm
        framework.canonicalAssignment framework.selectedEnergy ∧
      framework.partitionRelationsHold framework.canonicalAssignment ∧
        framework.EquationsTwoFourSixAndSevenCanonicalFormulaAt

def CanonicalInferenceScope
    (framework : JaynesFramework T) : Prop :=
  framework.canonicalExponentialForm
      framework.canonicalAssignment framework.selectedEnergy →
    framework.partitionRelationsHold framework.canonicalAssignment →
      framework.canonicalEquilibriumInference
          framework.selectedSystem framework.canonicalAssignment
            framework.equilibriumRegime ∧
        ¬framework.microscopicDynamicsDerivedFromInference
          framework.canonicalAssignment

def CanonicalInferenceResult
    (framework : JaynesFramework T) : Prop :=
  framework.energyLevelsEnumerated framework.selectedSystem ∧
    framework.energyStateEnumerationAt
      framework.enumeratedEnergyStates framework.selectedSystem ∧
      framework.meanEnergyConstrained
        framework.selectedInformation framework.selectedEnergy ∧
        framework.canonicalExponentialForm
          framework.canonicalAssignment framework.selectedEnergy ∧
          framework.partitionRelationsHold framework.canonicalAssignment ∧
            framework.EquationsTwoFourSixAndSevenCanonicalFormulaAt ∧
              framework.canonicalEquilibriumInference
                framework.selectedSystem framework.canonicalAssignment
                  framework.equilibriumRegime ∧
              ¬framework.microscopicDynamicsDerivedFromInference
                framework.canonicalAssignment

/-- The imported canonical calculation retains Jaynes's literal p. 623
equations (2.4), (2.6), and (2.7), not only named exponential and partition
relations. -/
theorem canonical_calculation_retains_equations_two_four_six_and_seven
    (framework : JaynesFramework T)
    (setup : framework.CanonicalInferenceSetup)
    (calculation : framework.CanonicalPartitionCalculation) :
    framework.EquationsTwoFourSixAndSevenCanonicalFormulaAt :=
  (calculation setup).2.2

theorem energy_enumeration_and_maximum_entropy_yield_scoped_canonical_inference
    (framework : JaynesFramework T)
    (setup : framework.CanonicalInferenceSetup)
    (calculation : framework.CanonicalPartitionCalculation)
    (scope : framework.CanonicalInferenceScope)
    (formula : framework.EquationsTwoFourSixAndSevenCanonicalFormulaAt) :
    framework.CanonicalInferenceResult := by
  have calculated := calculation setup
  have interpretation := scope calculated.1 calculated.2.1
  exact
    ⟨setup.2.1, setup.2.2.1, setup.2.2.2, calculated.1,
      calculated.2.1, formula, interpretation.1, interpretation.2⟩

/-- Equations (2.4), (2.6), and (2.7) determine the actual normalized
probability of every enumerated energy state. -/
theorem printed_canonical_equations_determine_normalized_boltzmann_weights
    (framework : JaynesFramework T)
    (formula : framework.EquationsTwoFourSixAndSevenCanonicalFormulaAt)
    (state : T.PhysicalState)
    (enumerated : state ∈ framework.enumeratedEnergyStates) :
    framework.assignmentProbabilityValueAt
        framework.canonicalAssignment state =
      Real.exp
          (-framework.canonicalEnergyMultiplierValueAt
              framework.selectedEnergy *
            framework.energyLevelValueAt framework.selectedEnergy state) /
        framework.canonicalPartitionValueAt framework.canonicalAssignment := by
  have positive := formula.2.2.1
  calc
    framework.assignmentProbabilityValueAt
        framework.canonicalAssignment state =
      Real.exp
        (-framework.canonicalNormalizationMultiplierValueAt
            framework.canonicalAssignment -
          framework.canonicalEnergyMultiplierValueAt framework.selectedEnergy *
            framework.energyLevelValueAt framework.selectedEnergy state) :=
      formula.1 state enumerated
    _ = Real.exp
        (-framework.canonicalEnergyMultiplierValueAt framework.selectedEnergy *
            framework.energyLevelValueAt framework.selectedEnergy state -
          Real.log
            (framework.canonicalPartitionValueAt
              framework.canonicalAssignment)) := by
      rw [formula.2.1]
      congr 1
      ring
    _ = Real.exp
          (-framework.canonicalEnergyMultiplierValueAt
              framework.selectedEnergy *
            framework.energyLevelValueAt framework.selectedEnergy state) /
        Real.exp
          (Real.log
            (framework.canonicalPartitionValueAt
              framework.canonicalAssignment)) := by
      rw [Real.exp_sub]
    _ = Real.exp
          (-framework.canonicalEnergyMultiplierValueAt
              framework.selectedEnergy *
            framework.energyLevelValueAt framework.selectedEnergy state) /
        framework.canonicalPartitionValueAt framework.canonicalAssignment := by
      rw [Real.exp_log positive]

/-- The discrete normalization in equation (2.7) applies to the exact state
list used by equation (2.4), not to a configuration-space measure integral. -/
theorem printed_canonical_equations_normalize_the_enumerated_probability_sum
    (framework : JaynesFramework T)
    (formula : framework.EquationsTwoFourSixAndSevenCanonicalFormulaAt) :
    (framework.enumeratedEnergyStates.map fun state =>
      framework.assignmentProbabilityValueAt
        framework.canonicalAssignment state).sum = 1 := by
  let boltzmannWeight : T.PhysicalState -> Real := fun state =>
    Real.exp
      (-framework.canonicalEnergyMultiplierValueAt framework.selectedEnergy *
        framework.energyLevelValueAt framework.selectedEnergy state)
  have sumDivided :
      ∀ (states : List T.PhysicalState),
        (∀ state, state ∈ states ->
          state ∈ framework.enumeratedEnergyStates) ->
          (states.map fun state =>
            framework.assignmentProbabilityValueAt
              framework.canonicalAssignment state).sum =
            (states.map boltzmannWeight).sum /
              framework.canonicalPartitionValueAt
                framework.canonicalAssignment := by
    intro states
    induction states with
    | nil =>
        intro _included
        simp
    | cons head tail induction =>
        intro included
        have headIncluded := included head (by simp)
        have tailIncluded :
            ∀ state, state ∈ tail ->
              state ∈ framework.enumeratedEnergyStates := by
          intro state membership
          exact included state (by simp [membership])
        simp only [List.map_cons, List.sum_cons]
        rw [framework
          |>.printed_canonical_equations_determine_normalized_boltzmann_weights
            formula head headIncluded,
          induction tailIncluded, add_div]
  rw [sumDivided framework.enumeratedEnergyStates
    (fun _state membership => membership)]
  have partition := formula.2.2.2
  change
    (framework.enumeratedEnergyStates.map boltzmannWeight).sum /
        framework.canonicalPartitionValueAt framework.canonicalAssignment = 1
  change
    framework.equationTwoSevenPartitionValueAt /
        framework.canonicalPartitionValueAt framework.canonicalAssignment = 1
  rw [← partition]
  exact div_self (ne_of_gt formula.2.2.1)

/-- Jaynes realizes the shared energy law using the original finite state sum
and retains the source's maximum-entropy and epistemic premises. -/
noncomputable def toCanonicalGibbsContext
    (framework : JaynesFramework T) :
    CanonicalGibbsContext
      T.System T.PhysicalState T.ProbabilityAssignment T.Energy T.Regime where
  selectedSystem := framework.selectedSystem
  selectedDistribution := framework.canonicalAssignment
  selectedEnergy := framework.selectedEnergy
  selectedRegime := framework.equilibriumRegime
  selectedBranch := .discreteMaximumEntropyInference
  selectedNormalization := .finiteEnumeratedEnergySum
  selectedInverseTemperature :=
    framework.canonicalEnergyMultiplierValueAt framework.selectedEnergy
  selectedPartitionValue :=
    framework.canonicalPartitionValueAt framework.canonicalAssignment
  validity.validAt := fun system regime =>
    system = framework.selectedSystem /\
      regime = framework.equilibriumRegime /\
        framework.energyLevelsEnumerated system /\
          framework.energyStateEnumerationAt
            framework.enumeratedEnergyStates system
  stateAdmissibleAt := fun state system regime =>
    state ∈ framework.enumeratedEnergyStates /\
      system = framework.selectedSystem /\
        regime = framework.equilibriumRegime
  stateEnergyValueAt := framework.energyLevelValueAt
  probabilityValueAt := framework.assignmentProbabilityValueAt
  normalizationValueAt := fun values _system _regime =>
    (framework.enumeratedEnergyStates.map values).sum
  energySpectrumSelectedAt := fun energy system regime =>
    energy = framework.selectedEnergy /\
      system = framework.selectedSystem /\
        regime = framework.equilibriumRegime /\
          framework.energyStateEnumerationAt
            framework.enumeratedEnergyStates system
  distributionSelectedAt := fun distribution system regime =>
    distribution = framework.canonicalAssignment /\
      system = framework.selectedSystem /\
        regime = framework.equilibriumRegime /\
          framework.canonicalEquilibriumInference
            system distribution regime
  branchSupportsNormalizationAt := fun branch normalization system regime =>
    branch = .discreteMaximumEntropyInference /\
      normalization = .finiteEnumeratedEnergySum /\
        system = framework.selectedSystem /\
          regime = framework.equilibriumRegime /\
            framework.energyStateEnumerationAt
              framework.enumeratedEnergyStates system
  sourceCanonicalCalculationCompletedAt :=
    fun branch distribution energy inverseTemperature partition system regime =>
      branch = .discreteMaximumEntropyInference /\
        distribution = framework.canonicalAssignment /\
          energy = framework.selectedEnergy /\
            inverseTemperature =
                framework.canonicalEnergyMultiplierValueAt
                  framework.selectedEnergy /\
              partition =
                  framework.canonicalPartitionValueAt
                    framework.canonicalAssignment /\
                system = framework.selectedSystem /\
                  regime = framework.equilibriumRegime /\
                    framework.MaximumEntropyInferenceResult /\
                      framework.EquationsTwoFourSixAndSevenCanonicalFormulaAt

theorem maximum_entropy_canonical_inference_realizes_nonvacuous_gibbs_normalization
    (framework : JaynesFramework T)
    (maximumEntropy : framework.MaximumEntropyInferenceResult)
    (result : framework.CanonicalInferenceResult) :
    framework.toCanonicalGibbsContext
      |>.NonvacuousCanonicalGibbsNormalizationAt := by
  obtain ⟨energyLevels, enumeration, _meanEnergy, _exponential,
      _partitionRelations, formula, equilibriumInference,
      _noMicroscopicDynamics⟩ := result
  have inhabited : ∃ state, state ∈ framework.enumeratedEnergyStates := by
    cases listEquation : framework.enumeratedEnergyStates with
    | nil =>
        have partition := formula.2.2.2
        rw [equationTwoSevenPartitionValueAt, listEquation] at partition
        simp at partition
        exact False.elim ((ne_of_gt formula.2.2.1) partition)
    | cons head tail =>
        exact ⟨head, by simp⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine
      ⟨⟨rfl, rfl, energyLevels, enumeration⟩,
        ⟨rfl, rfl, rfl, enumeration⟩,
        ⟨rfl, rfl, rfl, equilibriumInference⟩,
        ⟨rfl, rfl, rfl, rfl, enumeration⟩, ?_⟩
    obtain ⟨state, membership⟩ := inhabited
    exact ⟨state, membership, rfl, rfl⟩
  · refine ⟨formula.2.2.1, ?_⟩
    change
      framework.equationTwoSevenPartitionValueAt =
        framework.canonicalPartitionValueAt framework.canonicalAssignment
    exact formula.2.2.2.symm
  · constructor
    · intro state admissible
      exact
        framework
          |>.printed_canonical_equations_determine_normalized_boltzmann_weights
            formula state admissible.1
    · exact
        framework
          |>.printed_canonical_equations_normalize_the_enumerated_probability_sum
            formula
  · exact
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        maximumEntropy, formula⟩

def jaynesCanonicalGibbsDerivationObtains
    (framework : JaynesFramework T) :
    JaynesCanonicalGibbsDerivation -> Prop
  | .shannonMaximumEntropyMeanEnergyAndDiscretePartition =>
      framework.CanonicalInferenceSetup /\
        framework.CanonicalPartitionCalculation /\
          framework.CanonicalInferenceScope /\
            framework.EquationsTwoFourSixAndSevenCanonicalFormulaAt

theorem maximum_entropy_canonical_inputs_realize_source_gibbs_explanation
    (framework : JaynesFramework T)
    (setup : framework.CanonicalInferenceSetup)
    (calculation : framework.CanonicalPartitionCalculation)
    (scope : framework.CanonicalInferenceScope) :
    framework.toCanonicalGibbsContext
      |>.SourceStructuralCanonicalGibbsExplanationAt
        .shannonMaximumEntropyMeanEnergyAndDiscretePartition
        framework.jaynesCanonicalGibbsDerivationObtains := by
  have formula :=
    framework.canonical_calculation_retains_equations_two_four_six_and_seven
      setup calculation
  have inference :=
    framework
      |>.energy_enumeration_and_maximum_entropy_yield_scoped_canonical_inference
        setup calculation scope formula
  exact
    framework.toCanonicalGibbsContext
      |>.source_derivation_and_nonvacuous_canonical_gibbs_realize_source_explanation
        .shannonMaximumEntropyMeanEnergyAndDiscretePartition
        framework.jaynesCanonicalGibbsDerivationObtains
        ⟨setup, calculation, scope, formula⟩
        (framework
          |>.maximum_entropy_canonical_inference_realizes_nonvacuous_gibbs_normalization
            setup.1 inference)

theorem shared_source_jaynes_gibbs_route_retains_original_derivation
    (framework : JaynesFramework T)
    (explanation :
      framework.toCanonicalGibbsContext
        |>.SourceStructuralCanonicalGibbsExplanationAt
          .shannonMaximumEntropyMeanEnergyAndDiscretePartition
          framework.jaynesCanonicalGibbsDerivationObtains) :
    framework.CanonicalInferenceSetup /\
      framework.CanonicalPartitionCalculation /\
        framework.CanonicalInferenceScope /\
          framework.EquationsTwoFourSixAndSevenCanonicalFormulaAt :=
  framework.toCanonicalGibbsContext
    |>.source_structural_canonical_gibbs_explanation_exposes_derivation
      (sourceDerivation :=
        .shannonMaximumEntropyMeanEnergyAndDiscretePartition)
      (derivationObtains := framework.jaynesCanonicalGibbsDerivationObtains)
      explanation

theorem canonical_gibbs_realization_preserves_jaynes_epistemic_and_nondynamical_scope
    (framework : JaynesFramework T)
    (maximumEntropy : framework.MaximumEntropyInferenceResult)
    (canonical : framework.CanonicalInferenceResult) :
    (framework.toCanonicalGibbsContext
        |>.NonvacuousCanonicalGibbsNormalizationAt) /\
      framework.epistemicProbability
          framework.selectedInformation framework.selectedEvent
            framework.selectedNumber framework.equilibriumRegime /\
        Not (framework.microscopicDynamicsDerivedFromInference
          framework.canonicalAssignment) := by
  exact
    ⟨framework
        |>.maximum_entropy_canonical_inference_realizes_nonvacuous_gibbs_normalization
          maximumEntropy canonical,
      maximumEntropy.2.2.2.2.2.2.2.2,
      canonical.2.2.2.2.2.2.2⟩

def MacroscopicPredictionSetup
    (framework : JaynesFramework T) : Prop :=
  framework.MaximumEntropyInferenceResult ∧
    framework.predictsFrom
      framework.selectedAssignment framework.selectedObservable
        framework.selectedPrediction ∧
    framework.distributionSharpFor
      framework.selectedAssignment framework.selectedObservable

def BroadDistributionAssessment
    (framework : JaynesFramework T) : Prop :=
  framework.distributionBroadFor
      framework.selectedAssignment framework.selectedObservable →
    ¬framework.predictionExperimentallyTestable framework.selectedPrediction

def MacroscopicUniformityBridge
    (framework : JaynesFramework T) : Prop :=
  framework.MacroscopicPredictionSetup →
    framework.macroscopicUniformity
        framework.selectedSystem framework.selectedObservable →
      framework.predictionExperimentallyTestable
        framework.selectedPrediction

def SharpPredictionFailureAssessment
    (framework : JaynesFramework T) : Prop :=
  framework.MacroscopicPredictionSetup →
    framework.macroscopicUniformity
        framework.selectedSystem framework.selectedObservable →
      framework.experimentDisagreesWith framework.selectedPrediction →
        ¬framework.physicalStateEnumerationComplete
            framework.selectedSystem ∧
          framework.evidenceForMissingPhysicalStructure
            framework.selectedSystem

def MacroscopicPredictionResult
    (framework : JaynesFramework T) : Prop :=
  (framework.distributionBroadFor
      framework.selectedAssignment framework.selectedObservable →
    ¬framework.predictionExperimentallyTestable
      framework.selectedPrediction) ∧
  (framework.macroscopicUniformity
      framework.selectedSystem framework.selectedObservable →
    framework.predictionExperimentallyTestable
      framework.selectedPrediction) ∧
  (framework.macroscopicUniformity
      framework.selectedSystem framework.selectedObservable →
    framework.experimentDisagreesWith framework.selectedPrediction →
      ¬framework.physicalStateEnumerationComplete
          framework.selectedSystem ∧
        framework.evidenceForMissingPhysicalStructure
          framework.selectedSystem)

theorem sharp_prediction_requires_uniformity_and_failure_diagnoses_physical_enumeration
    (framework : JaynesFramework T)
    (setup : framework.MacroscopicPredictionSetup)
    (broad : framework.BroadDistributionAssessment)
    (uniformity : framework.MacroscopicUniformityBridge)
    (failure : framework.SharpPredictionFailureAssessment) :
    framework.MacroscopicPredictionResult :=
  ⟨broad, uniformity setup, failure setup⟩

namespace ThermometerFactorizationReadout

/-- Part I, p. 628: a dense-level bath has no independently variable
mechanical parameter, exchanges only energy, and interacts weakly. -/
def HasPhysicalHeatBathDomain
    (readout : ThermometerFactorizationReadout) : Prop :=
  0 < readout.bathLevelSpacingValue ∧
    readout.bathLevelSpacingValue <
        readout.macroscopicEnergyResolutionValue ∧
      readout.bathMechanicalParameterVariationValue = 0 ∧
        |readout.interactionEnergyValue| <
            readout.systemEnergyScaleValue ∧
          |readout.interactionEnergyValue| <
              readout.bathEnergyScaleValue ∧
            readout.nonEnergyTransferValue = 0

/-- Equations (5.5)-(5.6): the energy-only joint partition function is the
product of the separately enumerated system and bath partition functions. -/
def HasPrintedPartitionFactorization
    (readout : ThermometerFactorizationReadout) : Prop :=
  0 < readout.firstSystemWeightValue ∧
    0 < readout.secondSystemWeightValue ∧
      0 < readout.firstBathWeightValue ∧
        0 < readout.secondBathWeightValue ∧
          readout.systemPartitionValue =
              readout.firstSystemWeightValue +
                readout.secondSystemWeightValue ∧
            readout.bathPartitionValue =
                readout.firstBathWeightValue +
                  readout.secondBathWeightValue ∧
              readout.jointPartitionValue =
                readout.systemPartitionValue * readout.bathPartitionValue

/-- Equation (5.9), including normalization of each separately selected
probability assignment rather than only its partition value. -/
def HasPrintedProbabilityFactorization
    (readout : ThermometerFactorizationReadout) : Prop :=
  readout.firstSystemProbabilityValue =
      readout.firstSystemWeightValue / readout.systemPartitionValue ∧
    readout.secondSystemProbabilityValue =
        readout.secondSystemWeightValue / readout.systemPartitionValue ∧
      readout.firstBathProbabilityValue =
          readout.firstBathWeightValue / readout.bathPartitionValue ∧
        readout.secondBathProbabilityValue =
            readout.secondBathWeightValue / readout.bathPartitionValue ∧
          readout.firstSystemProbabilityValue +
              readout.secondSystemProbabilityValue = 1 ∧
            readout.firstBathProbabilityValue +
                readout.secondBathProbabilityValue = 1 ∧
              readout.jointFirstStateProbabilityValue =
                readout.firstSystemProbabilityValue *
                  readout.firstBathProbabilityValue

/-- Equations (5.4) and (5.8), in Jaynes's selected entropy-temperature
units: the energy conjugate equals the calibrated bath entropy slope. -/
def HasPrintedTemperatureCalibration
    (readout : ThermometerFactorizationReadout) : Prop :=
  readout.temperatureValue ≠ 0 ∧
    readout.bathEntropySlopeValue * readout.temperatureValue = 1 ∧
      readout.energyConjugateValue = readout.bathEntropySlopeValue

/-- Equation (5.10): entropy additivity is conditional on the selected
factorized joint assignment. -/
def HasPrintedEntropyAdditivity
    (readout : ThermometerFactorizationReadout) : Prop :=
  readout.jointEntropyValue =
    readout.systemEntropyValue + readout.bathEntropyValue

def RetainsEquationsFiveFourThroughFiveTen
    (readout : ThermometerFactorizationReadout) : Prop :=
  readout.HasPhysicalHeatBathDomain ∧
    readout.HasPrintedPartitionFactorization ∧
      readout.HasPrintedProbabilityFactorization ∧
        readout.HasPrintedTemperatureCalibration ∧
          readout.HasPrintedEntropyAdditivity

end ThermometerFactorizationReadout

def GeneralizedConjugacySetup
    (framework : JaynesFramework T) : Prop :=
  framework.MaximumEntropyInferenceResult ∧
    framework.constraintKnown
      framework.selectedInformation framework.selectedConstraint

def GeneralizedConjugacyCalculation
    (framework : JaynesFramework T) : Prop :=
  framework.GeneralizedConjugacySetup →
    framework.statisticallyConjugate
      framework.selectedQuantity framework.selectedConjugate

def ThermometerSetup
    (framework : JaynesFramework T) : Prop :=
  framework.CanonicalInferenceResult ∧
    framework.selectedQuantityIsEnergy
      framework.selectedQuantity framework.selectedEnergy ∧
    framework.heatBathConditions framework.selectedBath ∧
    framework.thermalContact
      framework.selectedSystem framework.selectedBath ∧
    framework.weakInteraction
      framework.selectedSystem framework.selectedBath ∧
    framework.onlyEnergyTransferred
      framework.selectedSystem framework.selectedBath ∧
    framework.thermometerCalibrated
      framework.selectedBath framework.selectedTemperature

def ThermometerFactorizationCalculation
    (framework : JaynesFramework T) : Prop :=
  framework.ThermometerSetup →
    framework.statisticallyConjugate
        framework.selectedQuantity framework.selectedConjugate →
      framework.jointAssignmentFactorizes
          framework.selectedSystem framework.selectedBath
            framework.canonicalAssignment ∧
        framework.conjugateRepresentsReciprocalTemperature
          framework.selectedConjugate framework.selectedTemperature ∧
          framework.selectedThermometerReadout.RetainsEquationsFiveFourThroughFiveTen

def ThermodynamicEntropyDictionaryCalculation
    (framework : JaynesFramework T) : Prop :=
  framework.ThermometerSetup →
    framework.jointAssignmentFactorizes
        framework.selectedSystem framework.selectedBath
          framework.canonicalAssignment →
      framework.thermodynamicDictionaryApplies
          framework.selectedSystem framework.equilibriumRegime ∧
        framework.thermodynamicEntropyValue
            (framework.macroOf framework.canonicalDensity)
              framework.equilibriumRegime =
          framework.informationEntropyValue
            framework.canonicalDensity framework.equilibriumRegime

def ThermodynamicDictionaryResult
    (framework : JaynesFramework T) : Prop :=
  framework.statisticallyConjugate
      framework.selectedQuantity framework.selectedConjugate ∧
    framework.jointAssignmentFactorizes
      framework.selectedSystem framework.selectedBath
        framework.canonicalAssignment ∧
    framework.conjugateRepresentsReciprocalTemperature
      framework.selectedConjugate framework.selectedTemperature ∧
    framework.thermodynamicDictionaryApplies
      framework.selectedSystem framework.equilibriumRegime ∧
    framework.thermodynamicEntropyValue
        (framework.macroOf framework.canonicalDensity)
          framework.equilibriumRegime =
      framework.informationEntropyValue
        framework.canonicalDensity framework.equilibriumRegime ∧
      framework.selectedThermometerReadout.RetainsEquationsFiveFourThroughFiveTen

theorem heat_bath_factorization_supplies_the_thermodynamic_dictionary
    (framework : JaynesFramework T)
    (conjugacySetup : framework.GeneralizedConjugacySetup)
    (conjugacy : framework.GeneralizedConjugacyCalculation)
    (thermometerSetup : framework.ThermometerSetup)
    (factorization : framework.ThermometerFactorizationCalculation)
    (entropyDictionary : framework.ThermodynamicEntropyDictionaryCalculation) :
    framework.ThermodynamicDictionaryResult := by
  have conjugate := conjugacy conjugacySetup
  have factored := factorization thermometerSetup conjugate
  have dictionary := entropyDictionary thermometerSetup factored.1
  exact
    ⟨conjugate, factored.1, factored.2.1, dictionary.1, dictionary.2,
      factored.2.2⟩

/-- The thermodynamic conclusion retains the actual heat-bath domain,
partition and probability factorization, calibration, and entropy sum. -/
theorem thermodynamic_dictionary_retains_printed_thermometer_equations
    (framework : JaynesFramework T)
    (result : framework.ThermodynamicDictionaryResult) :
    framework.selectedThermometerReadout.RetainsEquationsFiveFourThroughFiveTen := by
  exact result.2.2.2.2.2

theorem calibrated_energy_conjugate_is_reciprocal_temperature
    (framework : JaynesFramework T)
    (result : framework.ThermodynamicDictionaryResult) :
    framework.selectedThermometerReadout.energyConjugateValue *
        framework.selectedThermometerReadout.temperatureValue = 1 := by
  have calibration :=
    (framework.thermodynamic_dictionary_retains_printed_thermometer_equations
      result).2.2.2.1
  rw [calibration.2.2]
  exact calibration.2.1

namespace RotationalPolarizationReadout

/-- The nucleus has degenerate spin energies and exchanges angular momentum,
but no energy, with a rotating bath in zero applied magnetic field. -/
def HasAngularMomentumBathDomain
    (readout : RotationalPolarizationReadout) : Prop :=
  0 < readout.boltzmannConstantValue ∧
    0 < readout.temperatureValue ∧
      0 < readout.reducedPlanckValue ∧
        0 < readout.momentOfInertiaValue ∧
          readout.firstSpinEnergyValue = readout.secondSpinEnergyValue ∧
            readout.spinEnergyTransferValue = 0 ∧
              readout.appliedMagneticFieldValue = 0 ∧
                readout.bathAngularMomentumValue *
                    readout.reducedPlanckValue =
                  readout.momentOfInertiaValue *
                    readout.angularVelocityValue

/-- The inverse temperature in equation (5.12) is `1 / (k T)`;
equation (5.17) fixes the distinct angular-momentum multiplier. -/
def HasPrintedAngularMomentumConjugate
    (readout : RotationalPolarizationReadout) : Prop :=
  readout.inverseTemperatureValue *
        readout.boltzmannConstantValue * readout.temperatureValue = 1 ∧
    readout.angularMomentumConjugateValue *
        readout.boltzmannConstantValue * readout.temperatureValue =
      -readout.reducedPlanckValue * readout.angularVelocityValue

/-- Equations (5.14)-(5.15), with the two source spin projections and
their normalized Boltzmann weights retained explicitly. -/
def HasPrintedSpinHalfWeights
    (readout : RotationalPolarizationReadout) : Prop :=
  readout.firstSpinProjectionValue = -(1 / 2 : Real) ∧
    readout.secondSpinProjectionValue = (1 / 2 : Real) ∧
      readout.firstSpinWeightValue =
          Real.exp (readout.angularMomentumConjugateValue / 2) ∧
        readout.secondSpinWeightValue =
            Real.exp (-readout.angularMomentumConjugateValue / 2) ∧
          readout.spinPartitionValue =
              readout.firstSpinWeightValue +
                readout.secondSpinWeightValue ∧
            readout.firstSpinProbabilityValue =
                readout.firstSpinWeightValue / readout.spinPartitionValue ∧
              readout.secondSpinProbabilityValue =
                readout.secondSpinWeightValue / readout.spinPartitionValue

/-- The polarization is the weighted spin projection; the comparison is
with the frequency of a hypothetical Larmor response, not an applied field. -/
def HasPrintedPolarizationAndLarmorComparison
    (readout : RotationalPolarizationReadout) : Prop :=
  readout.spinPolarizationValue =
      readout.firstSpinProbabilityValue *
          readout.firstSpinProjectionValue +
        readout.secondSpinProbabilityValue *
          readout.secondSpinProjectionValue ∧
    readout.larmorFrequencyValue = readout.angularVelocityValue

def RetainsEquationsFiveTwelveThroughFiveSeventeen
    (readout : RotationalPolarizationReadout) : Prop :=
  readout.HasAngularMomentumBathDomain ∧
    readout.HasPrintedAngularMomentumConjugate ∧
      readout.HasPrintedSpinHalfWeights ∧
        readout.HasPrintedPolarizationAndLarmorComparison

/-- Equation (5.16) follows from the two printed spin-one-half weights. -/
theorem printed_spin_half_weights_give_original_tanh_polarization
    (readout : RotationalPolarizationReadout)
    (weights : readout.HasPrintedSpinHalfWeights)
    (polarization : readout.HasPrintedPolarizationAndLarmorComparison) :
    readout.spinPolarizationValue =
      -(1 / 2 : Real) *
        Real.tanh (readout.angularMomentumConjugateValue / 2) := by
  rcases weights with
    ⟨firstProjection, secondProjection, firstWeight, secondWeight,
      partition, firstProbability, secondProbability⟩
  rw [polarization.1, firstProbability, secondProbability, firstProjection,
    secondProjection, partition, firstWeight, secondWeight,
    Real.tanh_eq]
  have denominatorNonzero :
      Real.exp (readout.angularMomentumConjugateValue / 2) +
          Real.exp (-readout.angularMomentumConjugateValue / 2) ≠ 0 := by
    exact ne_of_gt (add_pos (Real.exp_pos _) (Real.exp_pos _))
  field_simp
  ring

end RotationalPolarizationReadout

def RotationalPolarizationSetup
    (framework : JaynesFramework T) : Prop :=
  framework.ThermodynamicDictionaryResult ∧
    framework.angularMomentumExchangeOnly
      framework.selectedSystem framework.selectedBath ∧
    framework.bathRotatesAt
      framework.selectedBath framework.selectedAngularVelocity

def RotationalPolarizationCalculation
    (framework : JaynesFramework T) : Prop :=
  framework.RotationalPolarizationSetup →
    framework.spinPolarizedAs
        framework.selectedSpin framework.selectedPolarization ∧
      framework.polarizationEquivalentToLarmorResponse
        framework.selectedPolarization framework.selectedAngularVelocity ∧
        RotationalPolarizationReadout.RetainsEquationsFiveTwelveThroughFiveSeventeen
          framework.selectedRotationalReadout

def RotationalPolarizationResult
    (framework : JaynesFramework T) : Prop :=
  framework.spinPolarizedAs
      framework.selectedSpin framework.selectedPolarization ∧
    framework.polarizationEquivalentToLarmorResponse
      framework.selectedPolarization framework.selectedAngularVelocity ∧
    ¬framework.microscopicPolarizationMechanismSpecified
      framework.selectedSystem ∧
      RotationalPolarizationReadout.RetainsEquationsFiveTwelveThroughFiveSeventeen
        framework.selectedRotationalReadout

theorem angular_momentum_bath_calculation_yields_scoped_rotation_polarization
    (framework : JaynesFramework T)
    (setup : framework.RotationalPolarizationSetup)
    (calculation : framework.RotationalPolarizationCalculation)
    (mechanismScope :
      ¬framework.microscopicPolarizationMechanismSpecified
        framework.selectedSystem) :
    framework.RotationalPolarizationResult := by
  have result := calculation setup
  exact ⟨result.1, result.2.1, mechanismScope, result.2.2⟩

theorem rotational_polarization_retains_original_spin_and_bath_equations
    (framework : JaynesFramework T)
    (result : framework.RotationalPolarizationResult) :
    RotationalPolarizationReadout.RetainsEquationsFiveTwelveThroughFiveSeventeen
      framework.selectedRotationalReadout := by
  exact result.2.2.2

theorem rotational_polarization_gives_original_spin_half_tanh_formula
    (framework : JaynesFramework T)
    (result : framework.RotationalPolarizationResult) :
    framework.selectedRotationalReadout.spinPolarizationValue =
      -(1 / 2 : Real) *
        Real.tanh
          (framework.selectedRotationalReadout.angularMomentumConjugateValue /
            2) := by
  have source :=
    framework.rotational_polarization_retains_original_spin_and_bath_equations
      result
  exact
    RotationalPolarizationReadout.printed_spin_half_weights_give_original_tanh_polarization
      framework.selectedRotationalReadout source.2.2.1 source.2.2.2

theorem rotational_polarization_requires_no_spin_energy_exchange_or_magnetic_field
    (framework : JaynesFramework T)
    (result : framework.RotationalPolarizationResult) :
    framework.selectedRotationalReadout.firstSpinEnergyValue =
        framework.selectedRotationalReadout.secondSpinEnergyValue ∧
      framework.selectedRotationalReadout.spinEnergyTransferValue = 0 ∧
        framework.selectedRotationalReadout.appliedMagneticFieldValue = 0 := by
  have domain :=
    (framework.rotational_polarization_retains_original_spin_and_bath_equations
      result).1
  exact ⟨domain.2.2.2.2.1, domain.2.2.2.2.2.1,
    domain.2.2.2.2.2.2.1⟩

/-! ## Part II: density matrices and probability interpretation -/

namespace DensityArrayReadout

/-- Equation (7.2), together with normalized nonnegative array weights. -/
def HasNormalizedPrimaryArray
    (readout : DensityArrayReadout) : Prop :=
  0 ≤ readout.firstArrayWeightValue ∧
    0 ≤ readout.secondArrayWeightValue ∧
      readout.firstArrayWeightValue +
          readout.secondArrayWeightValue = 1 ∧
        readout.firstStateFirstAmplitudeValue ^ 2 +
            readout.firstStateSecondAmplitudeValue ^ 2 = 1 ∧
          readout.secondStateFirstAmplitudeValue ^ 2 +
            readout.secondStateSecondAmplitudeValue ^ 2 = 1

/-- Equation (7.5): both diagonal entries and the off-diagonal coherence
are weighted outer products of the selected array amplitudes. -/
def HasPrintedPrimaryDensityEntries
    (readout : DensityArrayReadout) : Prop :=
  readout.firstDensityDiagonalValue =
      readout.firstArrayWeightValue *
          readout.firstStateFirstAmplitudeValue ^ 2 +
        readout.secondArrayWeightValue *
          readout.secondStateFirstAmplitudeValue ^ 2 ∧
    readout.secondDensityDiagonalValue =
        readout.firstArrayWeightValue *
            readout.firstStateSecondAmplitudeValue ^ 2 +
          readout.secondArrayWeightValue *
            readout.secondStateSecondAmplitudeValue ^ 2 ∧
      readout.densityOffDiagonalValue =
        readout.firstArrayWeightValue *
            readout.firstStateFirstAmplitudeValue *
            readout.firstStateSecondAmplitudeValue +
          readout.secondArrayWeightValue *
            readout.secondStateFirstAmplitudeValue *
            readout.secondStateSecondAmplitudeValue

/-- The alternative array obeys the same normalization conditions. -/
def HasNormalizedAlternativeArray
    (readout : DensityArrayReadout) : Prop :=
  0 ≤ readout.firstAlternativeWeightValue ∧
    0 ≤ readout.secondAlternativeWeightValue ∧
      readout.firstAlternativeWeightValue +
          readout.secondAlternativeWeightValue = 1 ∧
        readout.firstAlternativeFirstAmplitudeValue ^ 2 +
            readout.firstAlternativeSecondAmplitudeValue ^ 2 = 1 ∧
          readout.secondAlternativeFirstAmplitudeValue ^ 2 +
            readout.secondAlternativeSecondAmplitudeValue ^ 2 = 1

/-- Equations (7.7)-(7.9): a genuinely different normalized array can have
the same two diagonal entries and the same off-diagonal coherence. -/
def HasSameDensityFromDistinctAlternativeArray
    (readout : DensityArrayReadout) : Prop :=
  readout.firstStateFirstAmplitudeValue ≠
      readout.firstAlternativeFirstAmplitudeValue ∧
    readout.firstDensityDiagonalValue =
        readout.firstAlternativeWeightValue *
            readout.firstAlternativeFirstAmplitudeValue ^ 2 +
          readout.secondAlternativeWeightValue *
            readout.secondAlternativeFirstAmplitudeValue ^ 2 ∧
      readout.secondDensityDiagonalValue =
          readout.firstAlternativeWeightValue *
              readout.firstAlternativeSecondAmplitudeValue ^ 2 +
            readout.secondAlternativeWeightValue *
              readout.secondAlternativeSecondAmplitudeValue ^ 2 ∧
        readout.densityOffDiagonalValue =
          readout.firstAlternativeWeightValue *
              readout.firstAlternativeFirstAmplitudeValue *
              readout.firstAlternativeSecondAmplitudeValue +
            readout.secondAlternativeWeightValue *
              readout.secondAlternativeFirstAmplitudeValue *
              readout.secondAlternativeSecondAmplitudeValue

def RetainsEquationsSevenTwoThroughSevenNine
    (readout : DensityArrayReadout) : Prop :=
  readout.HasNormalizedPrimaryArray ∧
    readout.HasPrintedPrimaryDensityEntries ∧
      readout.HasNormalizedAlternativeArray ∧
        readout.HasSameDensityFromDistinctAlternativeArray

theorem normalized_array_gives_unit_density_trace
    (readout : DensityArrayReadout)
    (normalized : readout.HasNormalizedPrimaryArray)
    (entries : readout.HasPrintedPrimaryDensityEntries) :
    readout.firstDensityDiagonalValue +
        readout.secondDensityDiagonalValue = 1 := by
  rcases normalized with
    ⟨_firstNonnegative, _secondNonnegative, weights,
      firstNormalized, secondNormalized⟩
  rw [entries.1, entries.2.1]
  nlinarith

end DensityArrayReadout

def DensityMatrixRepresentationSetup
    (framework : JaynesFramework T) : Prop :=
  framework.arrayRepresentsInformation
      framework.selectedArray framework.selectedInformation ∧
    framework.densityMatrixOf
      framework.selectedArray framework.selectedDensity ∧
    framework.densityMatrixOf
      framework.orthogonalArray framework.selectedDensity ∧
    framework.arraysDiffer
      framework.selectedArray framework.orthogonalArray

def DensityMatrixPredictionCalculation
    (framework : JaynesFramework T) : Prop :=
  framework.DensityMatrixRepresentationSetup →
    framework.densityPredictsExpectation
        framework.selectedDensity framework.selectedOperator
          framework.selectedNumber ∧
      framework.densityPredictsMeasurementProbability
        framework.selectedDensity framework.selectedEvent
          framework.selectedNumber ∧
        DensityArrayReadout.RetainsEquationsSevenTwoThroughSevenNine
          framework.selectedDensityArrayReadout

/--
Equation (7.12): once the density matrix and candidate state are fixed, the
candidate's minimal-array weight is independent of which other states appear
in the array.
-/
def ArrayProbabilityDeterminedByDensityAndStateAt
    (framework : JaynesFramework T)
    (density : T.DensityMatrix) (state : T.PureState)
    (probability : T.Number) : Prop :=
  ∀ array,
    framework.densityMatrixOf array density →
      framework.arrayMinimalForDensity array density →
        framework.pureStateInArray state array →
          framework.arrayProbabilityOf array state probability

/--
Equations (7.12)-(7.13): the candidate weight in a minimal array and the
probability of finding that state in a measurement are distinct quantities.
The calculation retains Jaynes's inequality and exact eigenstate equality
criterion rather than identifying the two probabilities by name.
-/
def CandidateArrayProbabilityResult
    (framework : JaynesFramework T) : Prop :=
  framework.densityMatrixOf
      framework.candidateMinimalArray framework.selectedDensity ∧
    framework.arrayMinimalForDensity
      framework.candidateMinimalArray framework.selectedDensity ∧
    framework.pureStateInArray
      framework.selectedCandidateState framework.candidateMinimalArray ∧
    framework.arrayProbabilityOf
      framework.candidateMinimalArray framework.selectedCandidateState
        framework.selectedArrayProbability ∧
    framework.ArrayProbabilityDeterminedByDensityAndStateAt
      framework.selectedDensity framework.selectedCandidateState
        framework.selectedArrayProbability ∧
    framework.measurementProbabilityOfPureState
      framework.selectedDensity framework.selectedCandidateState
        framework.selectedMeasurementProbability ∧
    framework.probabilityNoLessThan
      framework.selectedArrayProbability
        framework.selectedMeasurementProbability ∧
    (framework.selectedArrayProbability =
        framework.selectedMeasurementProbability ↔
      framework.pureStateEigenstateOfDensity
        framework.selectedCandidateState framework.selectedDensity)

def CandidateArrayProbabilityCalculation
    (framework : JaynesFramework T) : Prop :=
  framework.DensityMatrixRepresentationSetup →
    framework.CandidateArrayProbabilityResult

theorem candidate_minimal_array_calculation_establishes_probability_distinction
    (framework : JaynesFramework T)
    (setup : framework.DensityMatrixRepresentationSetup)
    (calculation : framework.CandidateArrayProbabilityCalculation) :
    framework.CandidateArrayProbabilityResult :=
  calculation setup

theorem candidate_array_probability_equals_measurement_probability_iff_eigenstate
    (framework : JaynesFramework T)
    (result : framework.CandidateArrayProbabilityResult) :
    framework.selectedArrayProbability =
        framework.selectedMeasurementProbability ↔
      framework.pureStateEigenstateOfDensity
        framework.selectedCandidateState framework.selectedDensity := by
  rcases result with
    ⟨_candidateDensity, _minimal, _member, _arrayProbability,
      _determined, _measurementProbability, _noLess, equalityIff⟩
  exact equalityIff

theorem non_eigenstate_candidate_has_distinct_array_and_measurement_probabilities
    (framework : JaynesFramework T)
    (result : framework.CandidateArrayProbabilityResult)
    (notEigenstate :
      ¬framework.pureStateEigenstateOfDensity
        framework.selectedCandidateState framework.selectedDensity) :
    framework.selectedArrayProbability ≠
      framework.selectedMeasurementProbability := by
  intro equal
  exact notEigenstate
    ((framework.candidate_array_probability_equals_measurement_probability_iff_eigenstate
      result).mp equal)

def OrthogonalArrayEntropyCalculation
    (framework : JaynesFramework T) : Prop :=
  framework.DensityMatrixRepresentationSetup →
    framework.arrayOrthogonal framework.orthogonalArray ∧
      framework.arrayEntropyNoLessThan
        framework.selectedArray framework.orthogonalArray ∧
      framework.arrayEntropyValue framework.orthogonalArray =
        framework.vonNeumannEntropyValue framework.selectedDensity

def DensityMatrixRepresentationResult
    (framework : JaynesFramework T) : Prop :=
  framework.densityMatrixOf
      framework.selectedArray framework.selectedDensity ∧
    framework.densityMatrixOf
      framework.orthogonalArray framework.selectedDensity ∧
    framework.arraysDiffer
      framework.selectedArray framework.orthogonalArray ∧
    framework.CandidateArrayProbabilityResult ∧
    framework.densityPredictsExpectation
      framework.selectedDensity framework.selectedOperator
        framework.selectedNumber ∧
    framework.densityPredictsMeasurementProbability
      framework.selectedDensity framework.selectedEvent
        framework.selectedNumber ∧
    DensityArrayReadout.RetainsEquationsSevenTwoThroughSevenNine
        framework.selectedDensityArrayReadout ∧
    framework.arrayOrthogonal framework.orthogonalArray ∧
    framework.arrayEntropyNoLessThan
      framework.selectedArray framework.orthogonalArray ∧
    framework.arrayEntropyValue framework.orthogonalArray =
      framework.vonNeumannEntropyValue framework.selectedDensity

theorem array_equivalence_and_entropy_minimization_establish_density_matrix_semantics
    (framework : JaynesFramework T)
    (setup : framework.DensityMatrixRepresentationSetup)
    (prediction : framework.DensityMatrixPredictionCalculation)
    (candidate : framework.CandidateArrayProbabilityCalculation)
    (entropy : framework.OrthogonalArrayEntropyCalculation) :
    framework.DensityMatrixRepresentationResult := by
  have predicted := prediction setup
  have candidateResult :=
    framework.candidate_minimal_array_calculation_establishes_probability_distinction
      setup candidate
  have minimized := entropy setup
  exact
    ⟨setup.2.1, setup.2.2.1, setup.2.2.2, candidateResult,
      predicted.1, predicted.2.1, predicted.2.2, minimized.1, minimized.2.1,
      minimized.2.2⟩

theorem density_representation_retains_distinct_arrays_and_printed_matrix_entries
    (framework : JaynesFramework T)
    (result : framework.DensityMatrixRepresentationResult) :
    DensityArrayReadout.RetainsEquationsSevenTwoThroughSevenNine
      framework.selectedDensityArrayReadout := by
  exact result.2.2.2.2.2.2.1

theorem density_representation_has_unit_trace_from_normalized_array
    (framework : JaynesFramework T)
    (result : framework.DensityMatrixRepresentationResult) :
    framework.selectedDensityArrayReadout.firstDensityDiagonalValue +
        framework.selectedDensityArrayReadout.secondDensityDiagonalValue =
      1 := by
  have source :=
    framework
      |>.density_representation_retains_distinct_arrays_and_printed_matrix_entries
        result
  exact DensityArrayReadout.normalized_array_gives_unit_density_trace
    framework.selectedDensityArrayReadout source.1 source.2.1

def StatisticalComplementaritySetup
    (framework : JaynesFramework T) : Prop :=
  framework.DensityMatrixRepresentationResult ∧
    framework.densitySufficientFor
      framework.selectedDensity framework.singleSystemExperiment ∧
    framework.densityCompleteFor
      framework.completeDensity framework.selectedSystem

def StatisticalComplementarityArgument
    (framework : JaynesFramework T) : Prop :=
  framework.StatisticalComplementaritySetup →
    framework.probabilityEmpiricallyVerifiableFor
        framework.selectedDensity framework.singleSystemExperiment ∧
      ¬framework.densityCompleteFor
        framework.selectedDensity framework.selectedSystem ∧
      framework.relinquishesMutualPredictionsFor
        framework.selectedDensity framework.correlatedExperiment ∧
      ¬framework.probabilityEmpiricallyVerifiableFor
        framework.completeDensity framework.correlatedExperiment

def StatisticalComplementarityResult
    (framework : JaynesFramework T) : Prop :=
  framework.densitySufficientFor
      framework.selectedDensity framework.singleSystemExperiment ∧
    framework.probabilityEmpiricallyVerifiableFor
      framework.selectedDensity framework.singleSystemExperiment ∧
    ¬framework.densityCompleteFor
      framework.selectedDensity framework.selectedSystem ∧
    framework.relinquishesMutualPredictionsFor
      framework.selectedDensity framework.correlatedExperiment ∧
    framework.densityCompleteFor
      framework.completeDensity framework.selectedSystem ∧
    ¬framework.probabilityEmpiricallyVerifiableFor
      framework.completeDensity framework.correlatedExperiment

theorem restricted_verifiability_and_complete_prediction_are_statistically_complementary
    (framework : JaynesFramework T)
    (setup : framework.StatisticalComplementaritySetup)
    (argument : framework.StatisticalComplementarityArgument) :
    framework.StatisticalComplementarityResult := by
  have result := argument setup
  exact
    ⟨setup.2.1, result.1, result.2.1, result.2.2.1, setup.2.2,
      result.2.2.2⟩

def QuantumMaximumEntropySetup
    (framework : JaynesFramework T) : Prop :=
  framework.DensityMatrixRepresentationResult ∧
    framework.operatorExpectationKnown
      framework.selectedInformation framework.selectedOperator ∧
    framework.operatorExpectationKnown
      framework.selectedInformation framework.secondOperator ∧
    framework.operatorsNeedNotCommute
      framework.selectedOperator framework.secondOperator

def QuantumMaximumEntropyCalculation
    (framework : JaynesFramework T) : Prop :=
  framework.QuantumMaximumEntropySetup →
    framework.densityMaximizesEntropy
        framework.canonicalDensity framework.selectedInformation ∧
      framework.exponentialDensityMatrix
        framework.canonicalDensity framework.selectedInformation ∧
      framework.directProductFactorizes framework.canonicalDensity ∧
      framework.noncommutingConstraintsHandledTogether
        framework.canonicalDensity

def QuantumMaximumEntropyResult
    (framework : JaynesFramework T) : Prop :=
  framework.densityMaximizesEntropy
      framework.canonicalDensity framework.selectedInformation ∧
    framework.exponentialDensityMatrix
      framework.canonicalDensity framework.selectedInformation ∧
    framework.directProductFactorizes framework.canonicalDensity ∧
    framework.noncommutingConstraintsHandledTogether
      framework.canonicalDensity

theorem constrained_density_matrix_maximization_handles_noncommuting_information
    (framework : JaynesFramework T)
    (setup : framework.QuantumMaximumEntropySetup)
    (calculation : framework.QuantumMaximumEntropyCalculation) :
    framework.QuantumMaximumEntropyResult :=
  calculation setup

/-! ## Information loss, the subjective H theorem, and temporal prediction -/

def UnitaryEvolutionSetup
    (framework : JaynesFramework T) : Prop :=
  framework.DensityMatrixRepresentationResult ∧
    framework.transformationUnitary framework.unitaryTransformation ∧
    framework.transforms
      framework.unitaryTransformation framework.selectedDensity
        framework.unitarilyEvolvedDensity

def UnitaryEntropyCalculation
    (framework : JaynesFramework T) : Prop :=
  framework.UnitaryEvolutionSetup →
    framework.informationEntropyValue
        framework.selectedDensity framework.semiclassicalRegime =
      framework.informationEntropyValue
        framework.unitarilyEvolvedDensity framework.semiclassicalRegime

namespace CorrelationRemovalReadout

def HasNormalizedJointDistribution
    (readout : CorrelationRemovalReadout) : Prop :=
  0 ≤ readout.jointFirstFirstProbabilityValue ∧
    0 ≤ readout.jointFirstSecondProbabilityValue ∧
      0 ≤ readout.jointSecondFirstProbabilityValue ∧
        0 ≤ readout.jointSecondSecondProbabilityValue ∧
          readout.jointFirstFirstProbabilityValue +
              readout.jointFirstSecondProbabilityValue +
              readout.jointSecondFirstProbabilityValue +
              readout.jointSecondSecondProbabilityValue = 1

/-- Equation (11.4): each subsystem state is obtained by tracing over the
other subsystem, not by asserting independence. -/
def HasPrintedPartialTraceMarginals
    (readout : CorrelationRemovalReadout) : Prop :=
  readout.firstSubsystemFirstProbabilityValue =
      readout.jointFirstFirstProbabilityValue +
        readout.jointFirstSecondProbabilityValue ∧
    readout.firstSubsystemSecondProbabilityValue =
        readout.jointSecondFirstProbabilityValue +
          readout.jointSecondSecondProbabilityValue ∧
      readout.secondSubsystemFirstProbabilityValue =
          readout.jointFirstFirstProbabilityValue +
            readout.jointSecondFirstProbabilityValue ∧
        readout.secondSubsystemSecondProbabilityValue =
          readout.jointFirstSecondProbabilityValue +
            readout.jointSecondSecondProbabilityValue

/-- Equation (11.5): the correlation-removing replacement is exactly the
tensor product of the two reduced density matrices. -/
def HasPrintedProductOfMarginals
    (readout : CorrelationRemovalReadout) : Prop :=
  readout.productFirstFirstProbabilityValue =
      readout.firstSubsystemFirstProbabilityValue *
        readout.secondSubsystemFirstProbabilityValue ∧
    readout.productFirstSecondProbabilityValue =
        readout.firstSubsystemFirstProbabilityValue *
          readout.secondSubsystemSecondProbabilityValue ∧
      readout.productSecondFirstProbabilityValue =
          readout.firstSubsystemSecondProbabilityValue *
            readout.secondSubsystemFirstProbabilityValue ∧
        readout.productSecondSecondProbabilityValue =
          readout.firstSubsystemSecondProbabilityValue *
            readout.secondSubsystemSecondProbabilityValue

/-- Equations (11.3)-(11.5) preserve additive one-subsystem predictions,
even when the original joint state had correlations. -/
def HasPrintedAdditiveMeanPreservation
    (readout : CorrelationRemovalReadout) : Prop :=
  readout.originalAdditiveMeanValue =
      readout.jointFirstFirstProbabilityValue *
          (readout.firstSubsystemFirstObservableValue +
            readout.secondSubsystemFirstObservableValue) +
        readout.jointFirstSecondProbabilityValue *
          (readout.firstSubsystemFirstObservableValue +
            readout.secondSubsystemSecondObservableValue) +
        readout.jointSecondFirstProbabilityValue *
          (readout.firstSubsystemSecondObservableValue +
            readout.secondSubsystemFirstObservableValue) +
        readout.jointSecondSecondProbabilityValue *
          (readout.firstSubsystemSecondObservableValue +
            readout.secondSubsystemSecondObservableValue) ∧
    readout.productAdditiveMeanValue =
        readout.productFirstFirstProbabilityValue *
            (readout.firstSubsystemFirstObservableValue +
              readout.secondSubsystemFirstObservableValue) +
          readout.productFirstSecondProbabilityValue *
            (readout.firstSubsystemFirstObservableValue +
              readout.secondSubsystemSecondObservableValue) +
          readout.productSecondFirstProbabilityValue *
            (readout.firstSubsystemSecondObservableValue +
              readout.secondSubsystemFirstObservableValue) +
          readout.productSecondSecondProbabilityValue *
            (readout.firstSubsystemSecondObservableValue +
              readout.secondSubsystemSecondObservableValue) ∧
      readout.originalAdditiveMeanValue = readout.productAdditiveMeanValue

def HasPrintedCorrelationAccounting
    (readout : CorrelationRemovalReadout) : Prop :=
  readout.originalCorrelationValue =
      readout.jointSecondSecondProbabilityValue -
        readout.firstSubsystemSecondProbabilityValue *
          readout.secondSubsystemSecondProbabilityValue ∧
    readout.productCorrelationValue =
      readout.productSecondSecondProbabilityValue -
        readout.firstSubsystemSecondProbabilityValue *
          readout.secondSubsystemSecondProbabilityValue

/-- The source's explicit entropy formulas distinguish unitary conservation
from entropy growth caused by replacing a joint state by its marginals. -/
def HasPrintedEntropyAccounting
    (readout : CorrelationRemovalReadout) : Prop :=
  readout.originalJointEntropyValue =
      -(shannonEntropyTermValue readout.jointFirstFirstProbabilityValue +
        shannonEntropyTermValue readout.jointFirstSecondProbabilityValue +
        shannonEntropyTermValue readout.jointSecondFirstProbabilityValue +
        shannonEntropyTermValue readout.jointSecondSecondProbabilityValue) ∧
    readout.firstSubsystemEntropyValue =
        -(shannonEntropyTermValue
            readout.firstSubsystemFirstProbabilityValue +
          shannonEntropyTermValue
            readout.firstSubsystemSecondProbabilityValue) ∧
      readout.secondSubsystemEntropyValue =
          -(shannonEntropyTermValue
              readout.secondSubsystemFirstProbabilityValue +
            shannonEntropyTermValue
              readout.secondSubsystemSecondProbabilityValue) ∧
        readout.productJointEntropyValue =
            readout.firstSubsystemEntropyValue +
              readout.secondSubsystemEntropyValue ∧
          readout.originalJointEntropyValue ≤
              readout.productJointEntropyValue ∧
            readout.exactInitialEntropyValue = readout.exactFinalEntropyValue

def RetainsEquationsElevenThreeThroughElevenFive
    (readout : CorrelationRemovalReadout) : Prop :=
  readout.HasNormalizedJointDistribution ∧
    readout.HasPrintedPartialTraceMarginals ∧
      readout.HasPrintedProductOfMarginals ∧
        readout.HasPrintedAdditiveMeanPreservation ∧
          readout.HasPrintedCorrelationAccounting ∧
            readout.HasPrintedEntropyAccounting

theorem product_replacement_has_zero_connected_correlation
    (readout : CorrelationRemovalReadout)
    (product : readout.HasPrintedProductOfMarginals)
    (correlation : readout.HasPrintedCorrelationAccounting) :
    readout.productCorrelationValue = 0 := by
  rw [correlation.2, product.2.2.2]
  ring

end CorrelationRemovalReadout

def InformationDiscardingSetup
    (framework : JaynesFramework T) : Prop :=
  framework.DensityMatrixRepresentationResult ∧
    (framework.removesCoherences framework.mixtureTransformation ∨
      framework.removesCorrelations framework.mixtureTransformation) ∧
    framework.unknownPerturbationMixture
      framework.mixtureTransformation framework.selectedPerturbation ∧
    framework.transforms
      framework.mixtureTransformation framework.selectedDensity
        framework.mixedDensity

def SubjectiveHTheoremCalculation
    (framework : JaynesFramework T) : Prop :=
  framework.InformationDiscardingSetup →
    framework.entropyLe
        (framework.informationEntropyValue
          framework.selectedDensity framework.semiclassicalRegime)
        (framework.informationEntropyValue
          framework.mixedDensity framework.semiclassicalRegime) ∧
      framework.entropyIncreaseBoundedBySignal
        framework.mixtureTransformation framework.selectedPerturbation
          framework.semiclassicalRegime ∧
        CorrelationRemovalReadout.RetainsEquationsElevenThreeThroughElevenFive
          framework.selectedCorrelationRemovalReadout

def InformationLossInterpretation
    (framework : JaynesFramework T) : Prop :=
  framework.InformationDiscardingSetup →
    framework.predictiveInformationLostBy framework.mixtureTransformation ∧
      framework.epistemicPredictionIrreversible
        framework.mixtureTransformation ∧
      ¬framework.microscopicProcessIrreversible
        framework.unitaryTransformation ∧
      ¬framework.entropyTemporallyMonotoneFrom framework.initialTime

def InformationLossResult
    (framework : JaynesFramework T) : Prop :=
  framework.informationEntropyValue
      framework.selectedDensity framework.semiclassicalRegime =
    framework.informationEntropyValue
      framework.unitarilyEvolvedDensity framework.semiclassicalRegime ∧
  framework.entropyLe
      (framework.informationEntropyValue
        framework.selectedDensity framework.semiclassicalRegime)
      (framework.informationEntropyValue
        framework.mixedDensity framework.semiclassicalRegime) ∧
  framework.entropyIncreaseBoundedBySignal
    framework.mixtureTransformation framework.selectedPerturbation
      framework.semiclassicalRegime ∧
  framework.predictiveInformationLostBy framework.mixtureTransformation ∧
  framework.epistemicPredictionIrreversible
    framework.mixtureTransformation ∧
  ¬framework.microscopicProcessIrreversible
    framework.unitaryTransformation ∧
  ¬framework.entropyTemporallyMonotoneFrom framework.initialTime ∧
    CorrelationRemovalReadout.RetainsEquationsElevenThreeThroughElevenFive
      framework.selectedCorrelationRemovalReadout

theorem unitary_preservation_and_unknown_perturbations_yield_subjective_H_scope
    (framework : JaynesFramework T)
    (unitarySetup : framework.UnitaryEvolutionSetup)
    (unitaryCalculation : framework.UnitaryEntropyCalculation)
    (discardingSetup : framework.InformationDiscardingSetup)
    (hTheorem : framework.SubjectiveHTheoremCalculation)
    (interpretation : framework.InformationLossInterpretation) :
    framework.InformationLossResult := by
  have preserved := unitaryCalculation unitarySetup
  have bounded := hTheorem discardingSetup
  have scope := interpretation discardingSetup
  exact
    ⟨preserved, bounded.1, bounded.2.1, scope.1, scope.2.1,
      scope.2.2.1, scope.2.2.2, bounded.2.2⟩

theorem information_loss_retains_printed_partial_trace_and_correlation_removal
    (framework : JaynesFramework T)
    (result : framework.InformationLossResult) :
    CorrelationRemovalReadout.RetainsEquationsElevenThreeThroughElevenFive
      framework.selectedCorrelationRemovalReadout := by
  exact result.2.2.2.2.2.2.2

theorem correlation_removal_preserves_additive_means_but_erases_correlations
    (framework : JaynesFramework T)
    (result : framework.InformationLossResult) :
    framework.selectedCorrelationRemovalReadout.originalAdditiveMeanValue =
        framework.selectedCorrelationRemovalReadout.productAdditiveMeanValue ∧
      framework.selectedCorrelationRemovalReadout.productCorrelationValue =
        0 := by
  have source :=
    framework
      |>.information_loss_retains_printed_partial_trace_and_correlation_removal
        result
  exact
    ⟨source.2.2.2.1.2.2,
      CorrelationRemovalReadout.product_replacement_has_zero_connected_correlation
        framework.selectedCorrelationRemovalReadout source.2.2.1
          source.2.2.2.2.1⟩

def InformationGameSetup
    (framework : JaynesFramework T) : Prop :=
  framework.InformationLossResult ∧
    framework.temporalPrediction.InformationGameWitness
      framework.selectedDensity framework.transferTime

def InformationGameResult
    (framework : JaynesFramework T) : Prop :=
  framework.temporalPrediction.InformationGameWitness
      framework.selectedDensity framework.transferTime ∧
    ¬framework.temporalPrediction.TemporallyCompleteAt
      framework.selectedDensity framework.transferTime ∧
    framework.entropyOrderFollowsInformationTransfer
      framework.initialTime framework.transferTime

theorem lost_array_perturbation_correlations_make_density_matrix_temporally_incomplete
    (framework : JaynesFramework T)
    (setup : framework.InformationGameSetup)
    (transferOrder :
      framework.entropyOrderFollowsInformationTransfer
        framework.initialTime framework.transferTime) :
    framework.InformationGameResult := by
  exact
    ⟨setup.2,
      framework.temporalPrediction
        |>.information_game_witness_excludes_temporal_completeness
          framework.selectedDensity framework.transferTime setup.2,
      transferOrder⟩

/-! ## Relaxation models and approximation scope -/

def StepRelaxationSetup
    (framework : JaynesFramework T) : Prop :=
  framework.InformationLossResult ∧
    framework.repeatedMixing framework.selectedMixingMap

def StepRelaxationCalculation
    (framework : JaynesFramework T) : Prop :=
  framework.StepRelaxationSetup →
    framework.entropySequenceConverges framework.selectedMixingMap ∧
      (framework.uniqueUnitModulusMode framework.selectedMixingMap →
        framework.approachesMaximallyMixedState
          framework.selectedMixingMap) ∧
      (framework.additionalUnitModulusMode framework.selectedMixingMap →
        framework.retainsInitialInformation framework.selectedMixingMap)

def StepRelaxationThermalScope
    (framework : JaynesFramework T) : Prop :=
  framework.approachesMaximallyMixedState framework.selectedMixingMap →
    ¬framework.establishesFiniteTemperatureEquilibrium
      framework.selectedMixingMap

def StepRelaxationResult
    (framework : JaynesFramework T) : Prop :=
  framework.entropySequenceConverges framework.selectedMixingMap ∧
    (framework.uniqueUnitModulusMode framework.selectedMixingMap →
      framework.approachesMaximallyMixedState
          framework.selectedMixingMap ∧
        ¬framework.establishesFiniteTemperatureEquilibrium
          framework.selectedMixingMap) ∧
    (framework.additionalUnitModulusMode framework.selectedMixingMap →
      framework.retainsInitialInformation framework.selectedMixingMap)

theorem spectral_modes_determine_step_relaxation_without_finite_temperature_claim
    (framework : JaynesFramework T)
    (setup : framework.StepRelaxationSetup)
    (calculation : framework.StepRelaxationCalculation)
    (thermalScope : framework.StepRelaxationThermalScope) :
    framework.StepRelaxationResult := by
  have result := calculation setup
  exact
    ⟨result.1,
      fun unique =>
        ⟨result.2.1 unique, thermalScope (result.2.1 unique)⟩,
      result.2.2⟩

def StochasticMarkovSetup
    (framework : JaynesFramework T) : Prop :=
  framework.stationaryStochasticPerturbation
      framework.selectedPerturbation ∧
    framework.weakPerturbation framework.selectedPerturbation ∧
    framework.correlationTimeShortRelativeTo
      framework.selectedCorrelationTime framework.selectedTimeStep ∧
    framework.stepLongEnoughToForgetCorrelations
      framework.selectedTimeStep framework.selectedCorrelationTime ∧
    framework.stateChangesPerturbativelyOver framework.selectedTimeStep

def MarkovApproximationCalculation
    (framework : JaynesFramework T) : Prop :=
  framework.StochasticMarkovSetup →
    framework.approximateCompositionLaw
        framework.semiclassicalApproximation ∧
      framework.localRateEquationValid
        framework.semiclassicalApproximation framework.semiclassicalRegime ∧
      framework.approximationValidAt
        framework.semiclassicalApproximation framework.semiclassicalRegime ∧
      ¬framework.exactGroupLaw framework.semiclassicalApproximation

def ExactHistoryDependence
    (framework : JaynesFramework T) : Prop :=
  framework.InformationGameResult ∧
    framework.temporalPrediction.HistoryDependenceWitness

def MarkovApproximationResult
    (framework : JaynesFramework T) : Prop :=
  ¬framework.temporalPrediction.StateLocalRateLaw ∧
    framework.approximateCompositionLaw
      framework.semiclassicalApproximation ∧
    framework.localRateEquationValid
      framework.semiclassicalApproximation framework.semiclassicalRegime ∧
    framework.approximationValidAt
      framework.semiclassicalApproximation framework.semiclassicalRegime ∧
    ¬framework.exactGroupLaw framework.semiclassicalApproximation

theorem history_dependence_and_time_scale_separation_yield_only_approximate_rate_dynamics
    (framework : JaynesFramework T)
    (history : framework.ExactHistoryDependence)
    (setup : framework.StochasticMarkovSetup)
    (calculation : framework.MarkovApproximationCalculation) :
    framework.MarkovApproximationResult := by
  have notLocal :=
    framework.temporalPrediction
      |>.history_dependence_excludes_state_local_rate_law history.2
  have approximate := calculation setup
  exact
    ⟨notLocal, approximate.1, approximate.2.1, approximate.2.2.1,
      approximate.2.2.2⟩

def ExactDephasingSetup
    (framework : JaynesFramework T) : Prop :=
  framework.MarkovApproximationResult ∧
    framework.stationaryStochasticPerturbation
      framework.selectedPerturbation ∧
    framework.perturbationCommutesWithUnperturbedHamiltonian
      framework.selectedPerturbation ∧
    framework.perturbationGaussian framework.selectedPerturbation

def ExactDephasingCalculation
    (framework : JaynesFramework T) : Prop :=
  framework.ExactDephasingSetup →
    framework.populationsFixed framework.selectedDensity ∧
      framework.coherencesDamped framework.selectedDensity

def CorrelationResetComparison
    (framework : JaynesFramework T) : Prop :=
  framework.ExactDephasingSetup →
    framework.exactRelaxationFasterThanResetApproximation
        framework.semiclassicalApproximation ∧
      framework.approximationInjectsFalseInformation
        framework.semiclassicalApproximation

def ExactDephasingResult
    (framework : JaynesFramework T) : Prop :=
  framework.populationsFixed framework.selectedDensity ∧
    framework.coherencesDamped framework.selectedDensity ∧
    framework.exactRelaxationFasterThanResetApproximation
      framework.semiclassicalApproximation ∧
    framework.approximationInjectsFalseInformation
      framework.semiclassicalApproximation

theorem commuting_gaussian_perturbation_exposes_correlation_reset_error
    (framework : JaynesFramework T)
    (setup : framework.ExactDephasingSetup)
    (exactCalculation : framework.ExactDephasingCalculation)
    (comparison : framework.CorrelationResetComparison) :
    framework.ExactDephasingResult := by
  have exact := exactCalculation setup
  have compared := comparison setup
  exact ⟨exact.1, exact.2, compared.1, compared.2⟩

def PerturbativeRateSetup
    (framework : JaynesFramework T) : Prop :=
  framework.MarkovApproximationResult ∧
    framework.StochasticMarkovSetup ∧
    framework.secondOrderPerturbationValid
      framework.semiclassicalApproximation ∧
    framework.secularConditionsHold framework.semiclassicalApproximation

def SemiclassicalRateCalculation
    (framework : JaynesFramework T) : Prop :=
  framework.PerturbativeRateSetup →
    framework.semiclassicalTransitionRatesSymmetric
        framework.semiclassicalApproximation ∧
      framework.localRateEquationValid
        framework.semiclassicalApproximation framework.semiclassicalRegime

def QuantumBathApproximationSetup
    (framework : JaynesFramework T) : Prop :=
  framework.ThermodynamicDictionaryResult ∧
    framework.heatBathConditions framework.selectedBath ∧
    framework.quantumBathTreated framework.selectedBath

def QuantumBathApproximationCalculation
    (framework : JaynesFramework T) : Prop :=
  framework.QuantumBathApproximationSetup →
    framework.quantumBathTransitionRatesUnequal framework.selectedBath ∧
      framework.approachesFiniteTemperatureBoltzmannState
        framework.selectedBath

def QuantumBathScopeAssessment
    (framework : JaynesFramework T) : Prop :=
  ¬framework.fullQuantumBathTreatmentSupplied framework.selectedSystem ∧
    ¬framework.approximationValidAt
      framework.semiclassicalApproximation framework.fullQuantumRegime

def PerturbativeRateResult
    (framework : JaynesFramework T) : Prop :=
  framework.semiclassicalTransitionRatesSymmetric
      framework.semiclassicalApproximation ∧
    framework.localRateEquationValid
      framework.semiclassicalApproximation framework.semiclassicalRegime ∧
    framework.quantumBathTransitionRatesUnequal framework.selectedBath ∧
    framework.approachesFiniteTemperatureBoltzmannState
      framework.selectedBath ∧
    ¬framework.fullQuantumBathTreatmentSupplied framework.selectedSystem ∧
    ¬framework.approximationValidAt
      framework.semiclassicalApproximation framework.fullQuantumRegime

theorem perturbative_rates_separate_semiclassical_symmetry_from_quantum_bath_equilibrium
    (framework : JaynesFramework T)
    (semiclassicalSetup : framework.PerturbativeRateSetup)
    (semiclassical : framework.SemiclassicalRateCalculation)
    (quantumSetup : framework.QuantumBathApproximationSetup)
    (quantum : framework.QuantumBathApproximationCalculation)
    (scope : framework.QuantumBathScopeAssessment) :
    framework.PerturbativeRateResult := by
  have semi := semiclassical semiclassicalSetup
  have bath := quantum quantumSetup
  exact
    ⟨semi.1, semi.2, bath.1, bath.2, scope.1, scope.2⟩

/-! ## Global and reduced predictions -/

def ReducedPredictionSetup
    (framework : JaynesFramework T) : Prop :=
  framework.StatisticalComplementarityResult ∧
    framework.projectsTo
      framework.completeDensity framework.selectedSubsystem
        framework.reducedDensity ∧
    framework.totalObservableAdditive
      framework.selectedOperator framework.selectedSubsystem ∧
    framework.globalObservableDistributionSharp
      framework.completeDensity framework.selectedOperator

def ReducedMeanCalculation
    (framework : JaynesFramework T) : Prop :=
  framework.ReducedPredictionSetup →
    framework.predictedMean
        framework.completeDensity framework.selectedOperator
          framework.selectedNumber ∧
      framework.predictedMean
        framework.reducedDensity framework.selectedOperator
          framework.selectedNumber ∧
      framework.subsystemMeanSumsToGlobalMean
        framework.completeDensity framework.reducedDensity
          framework.selectedOperator

def ReducedReliabilityScope
    (framework : JaynesFramework T) : Prop :=
  framework.ReducedPredictionSetup →
    ¬framework.predictionReliabilityAssessableFrom
      framework.reducedDensity framework.correlatedExperiment

def ReducedPredictionResult
    (framework : JaynesFramework T) : Prop :=
  framework.predictedMean
      framework.completeDensity framework.selectedOperator
        framework.selectedNumber ∧
    framework.predictedMean
      framework.reducedDensity framework.selectedOperator
        framework.selectedNumber ∧
    framework.subsystemMeanSumsToGlobalMean
      framework.completeDensity framework.reducedDensity
        framework.selectedOperator ∧
    ¬framework.predictionReliabilityAssessableFrom
      framework.reducedDensity framework.correlatedExperiment

theorem subsystem_projection_preserves_additive_mean_but_not_reliability_information
    (framework : JaynesFramework T)
    (setup : framework.ReducedPredictionSetup)
    (calculation : framework.ReducedMeanCalculation)
    (scope : framework.ReducedReliabilityScope) :
    framework.ReducedPredictionResult := by
  have mean := calculation setup
  exact ⟨mean.1, mean.2.1, mean.2.2, scope setup⟩

def CompleteJaynesResult
    (framework : JaynesFramework T) : Prop :=
  framework.MaximumEntropyInferenceResult ∧
    framework.CanonicalInferenceResult ∧
    framework.MacroscopicPredictionResult ∧
    framework.ThermodynamicDictionaryResult ∧
    framework.RotationalPolarizationResult ∧
    framework.DensityMatrixRepresentationResult ∧
    framework.StatisticalComplementarityResult ∧
    framework.QuantumMaximumEntropyResult ∧
    framework.InformationLossResult ∧
    framework.InformationGameResult ∧
    framework.StepRelaxationResult ∧
    framework.MarkovApproximationResult ∧
    framework.ExactDephasingResult ∧
    framework.PerturbativeRateResult ∧
    framework.ReducedPredictionResult

theorem independent_routes_establish_complete_jaynes_program
    (framework : JaynesFramework T)
    (maximumEntropy : framework.MaximumEntropyInferenceResult)
    (canonical : framework.CanonicalInferenceResult)
    (macroscopic : framework.MacroscopicPredictionResult)
    (thermodynamic : framework.ThermodynamicDictionaryResult)
    (polarization : framework.RotationalPolarizationResult)
    (densityMatrix : framework.DensityMatrixRepresentationResult)
    (complementarity : framework.StatisticalComplementarityResult)
    (quantumMaximumEntropy : framework.QuantumMaximumEntropyResult)
    (informationLoss : framework.InformationLossResult)
    (informationGame : framework.InformationGameResult)
    (stepRelaxation : framework.StepRelaxationResult)
    (markov : framework.MarkovApproximationResult)
    (dephasing : framework.ExactDephasingResult)
    (rates : framework.PerturbativeRateResult)
    (reduced : framework.ReducedPredictionResult) :
    framework.CompleteJaynesResult :=
  ⟨maximumEntropy, canonical, macroscopic, thermodynamic, polarization,
    densityMatrix, complementarity, quantumMaximumEntropy, informationLoss,
    informationGame, stepRelaxation, markov, dephasing, rates, reduced⟩

/-! ## Exact adapters into the philosophy and paradigm layers -/

def toEntropyInformationContext
    (framework : JaynesFramework T) :
    EntropyAndIrreversibility.EntropyInformationContext
      T.Macrostate T.DensityMatrix T.EntropyValue T.Regime where
  systemEntropy := framework.thermodynamicEntropyValue
  informationEntropy := framework.informationEntropyValue
  describesSystemAt := fun density macrostate regime =>
    macrostate = framework.macroOf density ∧
      framework.thermodynamicDictionaryApplies
        framework.selectedSystem regime

theorem thermodynamic_dictionary_realizes_scoped_entropy_as_information
    (framework : JaynesFramework T)
    (result : framework.ThermodynamicDictionaryResult) :
    framework.toEntropyInformationContext.EntropyAsInformationAt
      (framework.macroOf framework.canonicalDensity)
        framework.canonicalDensity framework.equilibriumRegime := by
  rcases result with
    ⟨_conjugacy, _factorization, _temperature, dictionary, agreement,
      _printedThermometerEquations⟩
  exact ⟨⟨rfl, dictionary⟩, agreement⟩

theorem maximum_entropy_result_realizes_epistemic_probability_role
    (framework : JaynesFramework T)
    (result : framework.MaximumEntropyInferenceResult) :
    framework.epistemicProbability
      framework.selectedInformation framework.selectedEvent
        framework.selectedNumber framework.equilibriumRegime := by
  rcases result with
    ⟨_, _, _, _, _, _, _, _, epistemic⟩
  exact epistemic

theorem complete_program_retains_epistemic_probability_role
    (framework : JaynesFramework T)
    (complete : framework.CompleteJaynesResult) :
    framework.CompleteJaynesResult ∧
      framework.epistemicProbability
        framework.selectedInformation framework.selectedEvent
          framework.selectedNumber framework.equilibriumRegime :=
  ⟨complete,
    framework.maximum_entropy_result_realizes_epistemic_probability_role
      complete.1⟩

theorem thermometer_dictionary_realizes_selected_entropy_agreement
    (framework : JaynesFramework T)
    (result : framework.ThermodynamicDictionaryResult) :
    framework.thermodynamicEntropyValue
        (framework.macroOf framework.canonicalDensity)
          framework.equilibriumRegime =
      framework.informationEntropyValue
        framework.canonicalDensity framework.equilibriumRegime := by
  exact
    (framework
      |>.thermodynamic_dictionary_realizes_scoped_entropy_as_information
        result).2

def toValidityContext
    (framework : JaynesFramework T) :
    ScaleAndRegime.ValidityContext T.Approximation T.Regime where
  validAt := framework.approximationValidAt

theorem semiclassical_rate_description_is_regime_restricted
    (framework : JaynesFramework T)
    (markov : framework.MarkovApproximationResult)
    (rates : framework.PerturbativeRateResult) :
    framework.toValidityContext.RegimeRestricted
      framework.semiclassicalApproximation := by
  exact
    ⟨framework.semiclassicalRegime, framework.fullQuantumRegime,
      markov.2.2.2.1, rates.2.2.2.2.2⟩

namespace Countermodels

/-!
The finite witnesses below retain the values that make Jaynes's cautions
physical. A named inference or approximation cannot replace probability
normalization, entropy and variance data, propagator residuals, detailed
balance, or the correlations discarded by a reduced description.
-/

noncomputable def calibratedFactorizedHeatBath :
    ThermometerFactorizationReadout where
  bathLevelSpacingValue := 1 / 10
  macroscopicEnergyResolutionValue := 1
  bathMechanicalParameterVariationValue := 0
  interactionEnergyValue := 1 / 10
  systemEnergyScaleValue := 1
  bathEnergyScaleValue := 2
  nonEnergyTransferValue := 0
  firstSystemWeightValue := 1
  secondSystemWeightValue := 1
  firstBathWeightValue := 1
  secondBathWeightValue := 1
  systemPartitionValue := 2
  bathPartitionValue := 2
  jointPartitionValue := 4
  firstSystemProbabilityValue := 1 / 2
  secondSystemProbabilityValue := 1 / 2
  firstBathProbabilityValue := 1 / 2
  secondBathProbabilityValue := 1 / 2
  jointFirstStateProbabilityValue := 1 / 4
  bathEntropySlopeValue := 1 / 2
  energyConjugateValue := 1 / 2
  temperatureValue := 2
  systemEntropyValue := 1
  bathEntropyValue := 1
  jointEntropyValue := 2

theorem calibrated_heat_bath_realizes_original_thermometer_equations :
    ThermometerFactorizationReadout.RetainsEquationsFiveFourThroughFiveTen
        calibratedFactorizedHeatBath ∧
      calibratedFactorizedHeatBath.jointPartitionValue = 4 ∧
        calibratedFactorizedHeatBath.jointFirstStateProbabilityValue =
            (1 : Real) / 4 ∧
          calibratedFactorizedHeatBath.energyConjugateValue =
            (1 : Real) / 2 := by
  norm_num [ThermometerFactorizationReadout.RetainsEquationsFiveFourThroughFiveTen,
    ThermometerFactorizationReadout.HasPhysicalHeatBathDomain,
    ThermometerFactorizationReadout.HasPrintedPartitionFactorization,
    ThermometerFactorizationReadout.HasPrintedProbabilityFactorization,
    ThermometerFactorizationReadout.HasPrintedTemperatureCalibration,
    ThermometerFactorizationReadout.HasPrintedEntropyAdditivity,
    calibratedFactorizedHeatBath]

noncomputable def factorizedPartitionWithoutCalibratedConjugate :
    ThermometerFactorizationReadout :=
  { calibratedFactorizedHeatBath with energyConjugateValue := 3 / 4 }

theorem partition_factorization_does_not_identify_an_uncalibrated_conjugate_with_temperature :
    ThermometerFactorizationReadout.HasPrintedPartitionFactorization
        factorizedPartitionWithoutCalibratedConjugate ∧
      ThermometerFactorizationReadout.HasPrintedProbabilityFactorization
        factorizedPartitionWithoutCalibratedConjugate ∧
        factorizedPartitionWithoutCalibratedConjugate.energyConjugateValue =
            (3 : Real) / 4 ∧
          ¬ThermometerFactorizationReadout.HasPrintedTemperatureCalibration
            factorizedPartitionWithoutCalibratedConjugate := by
  norm_num [ThermometerFactorizationReadout.HasPrintedPartitionFactorization,
    ThermometerFactorizationReadout.HasPrintedProbabilityFactorization,
    ThermometerFactorizationReadout.HasPrintedTemperatureCalibration,
    factorizedPartitionWithoutCalibratedConjugate,
    calibratedFactorizedHeatBath]

noncomputable def factorizedWeightsWithNonEnergyTransfer :
    ThermometerFactorizationReadout :=
  { calibratedFactorizedHeatBath with nonEnergyTransferValue := 1 }

theorem factorized_canonical_weights_do_not_supply_energy_only_thermal_contact :
    ThermometerFactorizationReadout.HasPrintedPartitionFactorization
        factorizedWeightsWithNonEnergyTransfer ∧
      factorizedWeightsWithNonEnergyTransfer.nonEnergyTransferValue = 1 ∧
        ¬ThermometerFactorizationReadout.HasPhysicalHeatBathDomain
          factorizedWeightsWithNonEnergyTransfer := by
  norm_num [ThermometerFactorizationReadout.HasPrintedPartitionFactorization,
    ThermometerFactorizationReadout.HasPhysicalHeatBathDomain,
    factorizedWeightsWithNonEnergyTransfer, calibratedFactorizedHeatBath]

noncomputable def energyOnlyTransferWithStrongInteraction :
    ThermometerFactorizationReadout :=
  { calibratedFactorizedHeatBath with interactionEnergyValue := 2 }

theorem energy_only_transfer_does_not_supply_weak_thermal_contact :
    energyOnlyTransferWithStrongInteraction.nonEnergyTransferValue = 0 ∧
      ThermometerFactorizationReadout.HasPrintedPartitionFactorization
        energyOnlyTransferWithStrongInteraction ∧
        ¬ThermometerFactorizationReadout.HasPhysicalHeatBathDomain
          energyOnlyTransferWithStrongInteraction := by
  norm_num [ThermometerFactorizationReadout.HasPrintedPartitionFactorization,
    ThermometerFactorizationReadout.HasPhysicalHeatBathDomain,
    energyOnlyTransferWithStrongInteraction, calibratedFactorizedHeatBath]

def HasNormalizedSubsystemMarginals
    (readout : ThermometerFactorizationReadout) : Prop :=
  readout.firstSystemProbabilityValue +
      readout.secondSystemProbabilityValue = 1 ∧
    readout.firstBathProbabilityValue +
      readout.secondBathProbabilityValue = 1

noncomputable def normalizedMarginalsWithoutJointFactorization :
    ThermometerFactorizationReadout :=
  { calibratedFactorizedHeatBath with
    jointFirstStateProbabilityValue := 1 / 2 }

theorem normalized_subsystem_probabilities_do_not_determine_independent_joint_probabilities :
    HasNormalizedSubsystemMarginals
        normalizedMarginalsWithoutJointFactorization ∧
      normalizedMarginalsWithoutJointFactorization.jointFirstStateProbabilityValue =
          (1 : Real) / 2 ∧
        ¬ThermometerFactorizationReadout.HasPrintedProbabilityFactorization
          normalizedMarginalsWithoutJointFactorization := by
  norm_num [HasNormalizedSubsystemMarginals,
    ThermometerFactorizationReadout.HasPrintedProbabilityFactorization,
    normalizedMarginalsWithoutJointFactorization,
    calibratedFactorizedHeatBath]

noncomputable def rotatingSpinWithoutAppliedMagneticField :
    RotationalPolarizationReadout where
  boltzmannConstantValue := 1
  temperatureValue := 1
  inverseTemperatureValue := 1
  reducedPlanckValue := 1
  angularVelocityValue := 1
  momentOfInertiaValue := 1
  bathAngularMomentumValue := 1
  angularMomentumConjugateValue := -1
  firstSpinEnergyValue := 0
  secondSpinEnergyValue := 0
  spinEnergyTransferValue := 0
  firstSpinProjectionValue := -1 / 2
  secondSpinProjectionValue := 1 / 2
  firstSpinWeightValue := Real.exp (-(1 / 2 : Real))
  secondSpinWeightValue := Real.exp (1 / 2 : Real)
  spinPartitionValue :=
    Real.exp (-(1 / 2 : Real)) + Real.exp (1 / 2 : Real)
  firstSpinProbabilityValue :=
    Real.exp (-(1 / 2 : Real)) /
      (Real.exp (-(1 / 2 : Real)) + Real.exp (1 / 2 : Real))
  secondSpinProbabilityValue :=
    Real.exp (1 / 2 : Real) /
      (Real.exp (-(1 / 2 : Real)) + Real.exp (1 / 2 : Real))
  spinPolarizationValue :=
    Real.exp (-(1 / 2 : Real)) /
          (Real.exp (-(1 / 2 : Real)) + Real.exp (1 / 2 : Real)) *
        (-(1 / 2 : Real)) +
      Real.exp (1 / 2 : Real) /
          (Real.exp (-(1 / 2 : Real)) + Real.exp (1 / 2 : Real)) *
        (1 / 2 : Real)
  larmorFrequencyValue := 1
  appliedMagneticFieldValue := 0

theorem rotating_spin_realizes_original_energy_degenerate_polarization :
    RotationalPolarizationReadout.RetainsEquationsFiveTwelveThroughFiveSeventeen
        rotatingSpinWithoutAppliedMagneticField ∧
      rotatingSpinWithoutAppliedMagneticField.angularVelocityValue = 1 ∧
        rotatingSpinWithoutAppliedMagneticField.angularMomentumConjugateValue =
            -1 ∧
          rotatingSpinWithoutAppliedMagneticField.appliedMagneticFieldValue =
            0 := by
  norm_num [RotationalPolarizationReadout.RetainsEquationsFiveTwelveThroughFiveSeventeen,
    RotationalPolarizationReadout.HasAngularMomentumBathDomain,
    RotationalPolarizationReadout.HasPrintedAngularMomentumConjugate,
    RotationalPolarizationReadout.HasPrintedSpinHalfWeights,
    RotationalPolarizationReadout.HasPrintedPolarizationAndLarmorComparison,
    rotatingSpinWithoutAppliedMagneticField]

def HasAppliedMagneticPolarizationMechanism
    (readout : RotationalPolarizationReadout) : Prop :=
  readout.appliedMagneticFieldValue ≠ 0

theorem larmor_equivalent_rotational_polarization_does_not_supply_a_magnetic_mechanism :
    RotationalPolarizationReadout.RetainsEquationsFiveTwelveThroughFiveSeventeen
        rotatingSpinWithoutAppliedMagneticField ∧
      rotatingSpinWithoutAppliedMagneticField.larmorFrequencyValue = 1 ∧
        ¬HasAppliedMagneticPolarizationMechanism
          rotatingSpinWithoutAppliedMagneticField := by
  refine ⟨rotating_spin_realizes_original_energy_degenerate_polarization.1,
    ?_, ?_⟩
  · norm_num [rotatingSpinWithoutAppliedMagneticField]
  · norm_num [HasAppliedMagneticPolarizationMechanism,
      rotatingSpinWithoutAppliedMagneticField]

def HasNonzeroSpinEnergyExchange
    (readout : RotationalPolarizationReadout) : Prop :=
  readout.spinEnergyTransferValue ≠ 0

theorem rotating_bath_polarization_does_not_require_spin_energy_exchange :
    RotationalPolarizationReadout.RetainsEquationsFiveTwelveThroughFiveSeventeen
        rotatingSpinWithoutAppliedMagneticField ∧
      rotatingSpinWithoutAppliedMagneticField.angularVelocityValue = 1 ∧
        ¬HasNonzeroSpinEnergyExchange
          rotatingSpinWithoutAppliedMagneticField := by
  refine ⟨rotating_spin_realizes_original_energy_degenerate_polarization.1,
    ?_, ?_⟩
  · norm_num [rotatingSpinWithoutAppliedMagneticField]
  · norm_num [HasNonzeroSpinEnergyExchange,
      rotatingSpinWithoutAppliedMagneticField]

noncomputable def rotatingBathWithWrongAngularConjugate :
    RotationalPolarizationReadout :=
  { rotatingSpinWithoutAppliedMagneticField with
    angularMomentumConjugateValue := 0 }

theorem rotating_angular_momentum_bath_does_not_supply_the_printed_conjugate_formula :
    RotationalPolarizationReadout.HasAngularMomentumBathDomain
        rotatingBathWithWrongAngularConjugate ∧
      rotatingBathWithWrongAngularConjugate.angularVelocityValue = 1 ∧
        ¬RotationalPolarizationReadout.HasPrintedAngularMomentumConjugate
          rotatingBathWithWrongAngularConjugate := by
  norm_num [RotationalPolarizationReadout.HasAngularMomentumBathDomain,
    RotationalPolarizationReadout.HasPrintedAngularMomentumConjugate,
    rotatingBathWithWrongAngularConjugate,
    rotatingSpinWithoutAppliedMagneticField]

noncomputable def distinctNormalizedArraysWithIdenticalDensity :
    DensityArrayReadout where
  firstArrayWeightValue := 1 / 2
  secondArrayWeightValue := 1 / 2
  firstStateFirstAmplitudeValue := 1
  firstStateSecondAmplitudeValue := 0
  secondStateFirstAmplitudeValue := 0
  secondStateSecondAmplitudeValue := 1
  firstAlternativeWeightValue := 1 / 2
  secondAlternativeWeightValue := 1 / 2
  firstAlternativeFirstAmplitudeValue := 3 / 5
  firstAlternativeSecondAmplitudeValue := 4 / 5
  secondAlternativeFirstAmplitudeValue := -(4 / 5 : Real)
  secondAlternativeSecondAmplitudeValue := 3 / 5
  firstDensityDiagonalValue := 1 / 2
  secondDensityDiagonalValue := 1 / 2
  densityOffDiagonalValue := 0

theorem distinct_normalized_arrays_realize_the_same_printed_density_matrix :
    DensityArrayReadout.RetainsEquationsSevenTwoThroughSevenNine
        distinctNormalizedArraysWithIdenticalDensity ∧
      distinctNormalizedArraysWithIdenticalDensity.firstDensityDiagonalValue =
          (1 : Real) / 2 ∧
        DensityArrayReadout.firstAlternativeFirstAmplitudeValue
            distinctNormalizedArraysWithIdenticalDensity = (3 : Real) / 5 ∧
          distinctNormalizedArraysWithIdenticalDensity.densityOffDiagonalValue =
            0 := by
  norm_num [DensityArrayReadout.RetainsEquationsSevenTwoThroughSevenNine,
    DensityArrayReadout.HasNormalizedPrimaryArray,
    DensityArrayReadout.HasPrintedPrimaryDensityEntries,
    DensityArrayReadout.HasNormalizedAlternativeArray,
    DensityArrayReadout.HasSameDensityFromDistinctAlternativeArray,
    distinctNormalizedArraysWithIdenticalDensity]
  rfl

def ArraysHaveIdenticalFirstPureState
    (readout : DensityArrayReadout) : Prop :=
  readout.firstStateFirstAmplitudeValue =
    readout.firstAlternativeFirstAmplitudeValue

theorem the_density_matrix_does_not_determine_its_pure_state_array :
    DensityArrayReadout.RetainsEquationsSevenTwoThroughSevenNine
        distinctNormalizedArraysWithIdenticalDensity ∧
      ¬ArraysHaveIdenticalFirstPureState
        distinctNormalizedArraysWithIdenticalDensity := by
  have source :=
    distinct_normalized_arrays_realize_the_same_printed_density_matrix.1
  exact ⟨source, source.2.2.2.1⟩

noncomputable def normalizedArrayWithWrongDensityDiagonal :
    DensityArrayReadout :=
  { distinctNormalizedArraysWithIdenticalDensity with
    firstDensityDiagonalValue := 1 }

theorem normalized_pure_states_do_not_supply_the_printed_density_matrix :
    DensityArrayReadout.HasNormalizedPrimaryArray
        normalizedArrayWithWrongDensityDiagonal ∧
      normalizedArrayWithWrongDensityDiagonal.firstDensityDiagonalValue = 1 ∧
        ¬DensityArrayReadout.HasPrintedPrimaryDensityEntries
          normalizedArrayWithWrongDensityDiagonal := by
  norm_num [DensityArrayReadout.HasNormalizedPrimaryArray,
    DensityArrayReadout.HasPrintedPrimaryDensityEntries,
    normalizedArrayWithWrongDensityDiagonal,
    distinctNormalizedArraysWithIdenticalDensity]

structure CoherenceComparisonReadout where
  firstDiagonalValue : Real
  secondDiagonalValue : Real
  coherentOffDiagonalValue : Real
  incoherentOffDiagonalValue : Real
  firstObservableEigenvalue : Real
  secondObservableEigenvalue : Real
  coherentExpectationValue : Real
  incoherentExpectationValue : Real

def HasIdenticalDiagonalObservablePredictions
    (readout : CoherenceComparisonReadout) : Prop :=
  0 ≤ readout.firstDiagonalValue ∧
    0 ≤ readout.secondDiagonalValue ∧
      readout.firstDiagonalValue + readout.secondDiagonalValue = 1 ∧
        readout.coherentOffDiagonalValue ^ 2 ≤
            readout.firstDiagonalValue * readout.secondDiagonalValue ∧
          readout.coherentExpectationValue =
              readout.firstDiagonalValue * readout.firstObservableEigenvalue +
                readout.secondDiagonalValue * readout.secondObservableEigenvalue ∧
            readout.incoherentExpectationValue =
              readout.firstDiagonalValue * readout.firstObservableEigenvalue +
                readout.secondDiagonalValue * readout.secondObservableEigenvalue

def HasIdenticalDensityCoherences
    (readout : CoherenceComparisonReadout) : Prop :=
  readout.coherentOffDiagonalValue = readout.incoherentOffDiagonalValue

noncomputable def sameDiagonalPredictionsWithDifferentCoherences :
    CoherenceComparisonReadout where
  firstDiagonalValue := 1 / 2
  secondDiagonalValue := 1 / 2
  coherentOffDiagonalValue := 1 / 4
  incoherentOffDiagonalValue := 0
  firstObservableEigenvalue := 0
  secondObservableEigenvalue := 2
  coherentExpectationValue := 1
  incoherentExpectationValue := 1

theorem diagonal_observable_predictions_do_not_determine_quantum_coherence :
    HasIdenticalDiagonalObservablePredictions
        sameDiagonalPredictionsWithDifferentCoherences ∧
      sameDiagonalPredictionsWithDifferentCoherences.coherentOffDiagonalValue =
          (1 : Real) / 4 ∧
        ¬HasIdenticalDensityCoherences
          sameDiagonalPredictionsWithDifferentCoherences := by
  norm_num [HasIdenticalDiagonalObservablePredictions,
    HasIdenticalDensityCoherences,
    sameDiagonalPredictionsWithDifferentCoherences]

noncomputable def correlatedJointStateAndProductReplacement :
    CorrelationRemovalReadout where
  jointFirstFirstProbabilityValue := 1 / 2
  jointFirstSecondProbabilityValue := 0
  jointSecondFirstProbabilityValue := 0
  jointSecondSecondProbabilityValue := 1 / 2
  firstSubsystemFirstProbabilityValue := 1 / 2
  firstSubsystemSecondProbabilityValue := 1 / 2
  secondSubsystemFirstProbabilityValue := 1 / 2
  secondSubsystemSecondProbabilityValue := 1 / 2
  productFirstFirstProbabilityValue := 1 / 4
  productFirstSecondProbabilityValue := 1 / 4
  productSecondFirstProbabilityValue := 1 / 4
  productSecondSecondProbabilityValue := 1 / 4
  firstSubsystemFirstObservableValue := 0
  firstSubsystemSecondObservableValue := 1
  secondSubsystemFirstObservableValue := 0
  secondSubsystemSecondObservableValue := 1
  originalAdditiveMeanValue := 1
  productAdditiveMeanValue := 1
  originalCorrelationValue := 1 / 4
  productCorrelationValue := 0
  originalJointEntropyValue := Real.log 2
  firstSubsystemEntropyValue := Real.log 2
  secondSubsystemEntropyValue := Real.log 2
  productJointEntropyValue := 2 * Real.log 2
  exactInitialEntropyValue := Real.log 2
  exactFinalEntropyValue := Real.log 2

theorem correlated_joint_state_realizes_original_partial_trace_and_product_formulas :
    CorrelationRemovalReadout.RetainsEquationsElevenThreeThroughElevenFive
        correlatedJointStateAndProductReplacement ∧
      correlatedJointStateAndProductReplacement.originalCorrelationValue =
          (1 : Real) / 4 ∧
        correlatedJointStateAndProductReplacement.productCorrelationValue =
          0 := by
  have logarithmPositive : 0 < Real.log (2 : Real) :=
    Real.log_pos (by norm_num)
  have halfLog : Real.log ((1 : Real) / 2) = -Real.log (2 : Real) := by
    rw [show (1 : Real) / 2 = (2 : Real)⁻¹ by norm_num, Real.log_inv]
  norm_num [CorrelationRemovalReadout.RetainsEquationsElevenThreeThroughElevenFive,
    CorrelationRemovalReadout.HasNormalizedJointDistribution,
    CorrelationRemovalReadout.HasPrintedPartialTraceMarginals,
    CorrelationRemovalReadout.HasPrintedProductOfMarginals,
    CorrelationRemovalReadout.HasPrintedAdditiveMeanPreservation,
    CorrelationRemovalReadout.HasPrintedCorrelationAccounting,
    CorrelationRemovalReadout.HasPrintedEntropyAccounting,
    correlatedJointStateAndProductReplacement,
    shannonEntropyTermValue, halfLog, logarithmPositive.le]
  constructor
  · ring
  constructor
  · ring
  · linarith

def HasUnchangedJointCorrelation
    (readout : CorrelationRemovalReadout) : Prop :=
  readout.originalCorrelationValue = readout.productCorrelationValue

theorem preserving_subsystem_predictions_does_not_preserve_joint_correlations :
    CorrelationRemovalReadout.HasPrintedPartialTraceMarginals
        correlatedJointStateAndProductReplacement ∧
      CorrelationRemovalReadout.HasPrintedAdditiveMeanPreservation
        correlatedJointStateAndProductReplacement ∧
        ¬HasUnchangedJointCorrelation
          correlatedJointStateAndProductReplacement := by
  have source :=
    correlated_joint_state_realizes_original_partial_trace_and_product_formulas.1
  refine ⟨source.2.1, source.2.2.2.1, ?_⟩
  norm_num [HasUnchangedJointCorrelation,
    correlatedJointStateAndProductReplacement]

def HasNoCoarseGrainedEntropyIncrease
    (readout : CorrelationRemovalReadout) : Prop :=
  readout.productJointEntropyValue ≤ readout.originalJointEntropyValue

theorem exact_unitary_entropy_conservation_does_not_prevent_coarse_grained_entropy_growth :
    correlatedJointStateAndProductReplacement.exactInitialEntropyValue =
        correlatedJointStateAndProductReplacement.exactFinalEntropyValue ∧
      correlatedJointStateAndProductReplacement.originalJointEntropyValue <
          correlatedJointStateAndProductReplacement.productJointEntropyValue ∧
        ¬HasNoCoarseGrainedEntropyIncrease
          correlatedJointStateAndProductReplacement := by
  have logarithmPositive : 0 < Real.log (2 : Real) :=
    Real.log_pos (by norm_num)
  norm_num [HasNoCoarseGrainedEntropyIncrease,
    correlatedJointStateAndProductReplacement]
  linarith

structure MaximumEntropyFormulaReadout where
  firstProbabilityValue : Real
  secondProbabilityValue : Real
  firstConstraintValue : Real
  secondConstraintValue : Real
  expectedConstraintValue : Real
  entropyScaleValue : Real
  entropyFunctionalValue : Real
  maximumEntropySelectionResidualValue : Real

namespace MaximumEntropyFormulaReadout

def HasNamedMaximumEntropySelection
    (readout : MaximumEntropyFormulaReadout) : Prop :=
  readout.maximumEntropySelectionResidualValue = 0

def RetainsEquationsTwoOneTwoAndThree
    (readout : MaximumEntropyFormulaReadout) : Prop :=
  readout.expectedConstraintValue =
      readout.firstProbabilityValue * readout.firstConstraintValue +
        readout.secondProbabilityValue * readout.secondConstraintValue ∧
    readout.firstProbabilityValue + readout.secondProbabilityValue = 1 ∧
      0 < readout.entropyScaleValue ∧
        readout.entropyFunctionalValue =
          -readout.entropyScaleValue *
            (shannonEntropyTermValue readout.firstProbabilityValue +
              shannonEntropyTermValue readout.secondProbabilityValue)

end MaximumEntropyFormulaReadout

def namedMaximumEntropyWithoutEquationsTwoOneTwoAndThree :
    MaximumEntropyFormulaReadout where
  firstProbabilityValue := 1
  secondProbabilityValue := 1
  firstConstraintValue := 0
  secondConstraintValue := 1
  expectedConstraintValue := 0
  entropyScaleValue := 1
  entropyFunctionalValue := 0
  maximumEntropySelectionResidualValue := 0

theorem named_maximum_entropy_does_not_supply_equations_two_one_two_and_three :
    MaximumEntropyFormulaReadout.HasNamedMaximumEntropySelection
        namedMaximumEntropyWithoutEquationsTwoOneTwoAndThree ∧
      namedMaximumEntropyWithoutEquationsTwoOneTwoAndThree.firstProbabilityValue +
          namedMaximumEntropyWithoutEquationsTwoOneTwoAndThree.secondProbabilityValue =
        2 ∧
        ¬MaximumEntropyFormulaReadout.RetainsEquationsTwoOneTwoAndThree
          namedMaximumEntropyWithoutEquationsTwoOneTwoAndThree := by
  norm_num [MaximumEntropyFormulaReadout.HasNamedMaximumEntropySelection,
    MaximumEntropyFormulaReadout.RetainsEquationsTwoOneTwoAndThree,
    namedMaximumEntropyWithoutEquationsTwoOneTwoAndThree]

structure CanonicalWeightReadout where
  probabilityValue : Real
  normalizationMultiplierValue : Real
  energyMultiplierValue : Real
  energyValue : Real
  canonicalSelectionResidualValue : Real

namespace CanonicalWeightReadout

def HasNamedCanonicalExponentialSelection
    (readout : CanonicalWeightReadout) : Prop :=
  readout.canonicalSelectionResidualValue = 0

def RetainsEquationTwoFourWeight
    (readout : CanonicalWeightReadout) : Prop :=
  readout.probabilityValue =
    equationTwoFourCanonicalWeightValue
      readout.normalizationMultiplierValue readout.energyMultiplierValue
        readout.energyValue

end CanonicalWeightReadout

def namedCanonicalExponentialWithoutEquationTwoFour :
    CanonicalWeightReadout where
  probabilityValue := 0
  normalizationMultiplierValue := 0
  energyMultiplierValue := 0
  energyValue := 0
  canonicalSelectionResidualValue := 0

theorem named_canonical_exponential_does_not_supply_equation_two_four_weight :
    CanonicalWeightReadout.HasNamedCanonicalExponentialSelection
        namedCanonicalExponentialWithoutEquationTwoFour ∧
      ¬CanonicalWeightReadout.RetainsEquationTwoFourWeight
        namedCanonicalExponentialWithoutEquationTwoFour := by
  norm_num [CanonicalWeightReadout.HasNamedCanonicalExponentialSelection,
    CanonicalWeightReadout.RetainsEquationTwoFourWeight,
    namedCanonicalExponentialWithoutEquationTwoFour,
    equationTwoFourCanonicalWeightValue]

noncomputable def testArrayWeight (_mixingAmplitude : Real) : Real :=
  1 / 2

noncomputable def testMeasurementProbability
    (mixingAmplitude : Real) : Real :=
  1 / 2 + mixingAmplitude ^ 2 / 4

def testEigenstate (mixingAmplitude : Real) : Prop :=
  mixingAmplitude = 0

theorem test_probability_equality_iff_eigenstate
    (mixingAmplitude : Real) :
    testArrayWeight mixingAmplitude =
        testMeasurementProbability mixingAmplitude ↔
      testEigenstate mixingAmplitude := by
  constructor
  · intro equality
    dsimp [testArrayWeight, testMeasurementProbability] at equality
    dsimp [testEigenstate]
    nlinarith [sq_nonneg mixingAmplitude]
  · intro eigenstate
    change mixingAmplitude = 0 at eigenstate
    subst mixingAmplitude
    norm_num [testArrayWeight, testMeasurementProbability]

theorem non_eigenstate_array_weight_need_not_equal_measurement_probability :
    ¬testEigenstate 1 ∧
      0 < testArrayWeight 1 ∧
        testArrayWeight 1 < 1 ∧
          0 < testMeasurementProbability 1 ∧
            testMeasurementProbability 1 < 1 ∧
              testArrayWeight 1 ≠
                testMeasurementProbability 1 := by
  norm_num [testEigenstate, testArrayWeight, testMeasurementProbability]

structure ProbabilityRoleReadout where
  assignmentProbabilityValue : Real
  normalizationResidualValue : Real
  informationConstraintResidualValue : Real
  physicalTrialCount : Nat
  observedEventCount : Nat
  objectiveChanceValue : Real

namespace ProbabilityRoleReadout

def HasEpistemicAssignment
    (readout : ProbabilityRoleReadout) : Prop :=
  0 ≤ readout.assignmentProbabilityValue ∧
    readout.assignmentProbabilityValue ≤ 1 ∧
      readout.normalizationResidualValue = 0 ∧
        readout.informationConstraintResidualValue = 0

def HasObjectiveChanceEvidence
    (readout : ProbabilityRoleReadout) : Prop :=
  0 < readout.physicalTrialCount ∧
    readout.observedEventCount ≤ readout.physicalTrialCount ∧
      readout.objectiveChanceValue = readout.assignmentProbabilityValue

end ProbabilityRoleReadout

noncomputable def epistemicAssignmentWithoutPhysicalTrials :
    ProbabilityRoleReadout where
  assignmentProbabilityValue := 1 / 2
  normalizationResidualValue := 0
  informationConstraintResidualValue := 0
  physicalTrialCount := 0
  observedEventCount := 0
  objectiveChanceValue := 0

theorem maximum_entropy_epistemic_probability_does_not_establish_objective_chance :
    ProbabilityRoleReadout.HasEpistemicAssignment
        epistemicAssignmentWithoutPhysicalTrials ∧
      epistemicAssignmentWithoutPhysicalTrials.assignmentProbabilityValue =
          (1 : Real) / 2 ∧
        epistemicAssignmentWithoutPhysicalTrials.physicalTrialCount = 0 ∧
          ¬ProbabilityRoleReadout.HasObjectiveChanceEvidence
            epistemicAssignmentWithoutPhysicalTrials := by
  norm_num [ProbabilityRoleReadout.HasEpistemicAssignment,
    ProbabilityRoleReadout.HasObjectiveChanceEvidence,
    epistemicAssignmentWithoutPhysicalTrials]

structure EntropyComparisonReadout where
  selectedMacrostateIndex : Nat
  entropyUnitScaleValue : Real
  thermodynamicEntropyValue : Real
  informationEntropyValue : Real

def unequalEntropyReadout : EntropyComparisonReadout where
  selectedMacrostateIndex := 0
  entropyUnitScaleValue := 1
  thermodynamicEntropyValue := 2
  informationEntropyValue := 1

theorem numerically_typed_entropy_notions_need_not_agree :
    0 < unequalEntropyReadout.entropyUnitScaleValue ∧
      unequalEntropyReadout.thermodynamicEntropyValue ≠
        unequalEntropyReadout.informationEntropyValue := by
  norm_num [unequalEntropyReadout]

structure MacroscopicPredictionReadout where
  firstProbabilityValue : Real
  secondProbabilityValue : Real
  firstObservableValue : Real
  secondObservableValue : Real
  predictedMeanValue : Real
  varianceValue : Real
  maximumEntropySelectionResidualValue : Real

namespace MacroscopicPredictionReadout

def HasMaximumEntropySelection
    (readout : MacroscopicPredictionReadout) : Prop :=
  0 < readout.firstProbabilityValue ∧
    0 < readout.secondProbabilityValue ∧
      readout.firstProbabilityValue + readout.secondProbabilityValue = 1 ∧
        readout.maximumEntropySelectionResidualValue = 0

def RetainsMeanAndVariance
    (readout : MacroscopicPredictionReadout) : Prop :=
  readout.predictedMeanValue =
      readout.firstProbabilityValue * readout.firstObservableValue +
        readout.secondProbabilityValue * readout.secondObservableValue ∧
    readout.varianceValue =
      readout.firstProbabilityValue *
          (readout.firstObservableValue - readout.predictedMeanValue) ^ 2 +
        readout.secondProbabilityValue *
          (readout.secondObservableValue - readout.predictedMeanValue) ^ 2

def HasMacroscopicUniformity
    (readout : MacroscopicPredictionReadout) : Prop :=
  readout.firstObservableValue = readout.secondObservableValue

def HasSharpEmpiricalPrediction
    (readout : MacroscopicPredictionReadout) : Prop :=
  readout.varianceValue = 0

end MacroscopicPredictionReadout

noncomputable def broadMaximumEntropyPrediction :
    MacroscopicPredictionReadout where
  firstProbabilityValue := 1 / 2
  secondProbabilityValue := 1 / 2
  firstObservableValue := 0
  secondObservableValue := 1
  predictedMeanValue := 1 / 2
  varianceValue := 1 / 4
  maximumEntropySelectionResidualValue := 0

theorem maximum_entropy_alone_does_not_supply_macroscopic_uniformity_or_sharp_prediction :
    MacroscopicPredictionReadout.HasMaximumEntropySelection
        broadMaximumEntropyPrediction ∧
      MacroscopicPredictionReadout.RetainsMeanAndVariance
          broadMaximumEntropyPrediction ∧
        broadMaximumEntropyPrediction.varianceValue = (1 : Real) / 4 ∧
          ¬MacroscopicPredictionReadout.HasMacroscopicUniformity
              broadMaximumEntropyPrediction ∧
            ¬MacroscopicPredictionReadout.HasSharpEmpiricalPrediction
              broadMaximumEntropyPrediction := by
  norm_num [MacroscopicPredictionReadout.HasMaximumEntropySelection,
    MacroscopicPredictionReadout.RetainsMeanAndVariance,
    MacroscopicPredictionReadout.HasMacroscopicUniformity,
    MacroscopicPredictionReadout.HasSharpEmpiricalPrediction,
    broadMaximumEntropyPrediction]

structure EquilibriumDynamicsReadout where
  firstProbabilityValue : Real
  secondProbabilityValue : Real
  firstEnergyValue : Real
  secondEnergyValue : Real
  inverseTemperatureValue : Real
  initialTimeValue : Real
  finalTimeValue : Real
  dynamicalResponseResidualValue : Real

namespace EquilibriumDynamicsReadout

def HasCanonicalEquilibriumInference
    (readout : EquilibriumDynamicsReadout) : Prop :=
  0 < readout.firstProbabilityValue ∧
    0 < readout.secondProbabilityValue ∧
      readout.firstProbabilityValue + readout.secondProbabilityValue = 1 ∧
        readout.secondProbabilityValue / readout.firstProbabilityValue =
          Real.exp
            (-readout.inverseTemperatureValue *
              (readout.secondEnergyValue - readout.firstEnergyValue))

def HasTimeDependentDynamics
    (readout : EquilibriumDynamicsReadout) : Prop :=
  readout.initialTimeValue < readout.finalTimeValue ∧
    readout.dynamicalResponseResidualValue = 0

end EquilibriumDynamicsReadout

noncomputable def equilibriumWithoutResponseDynamics :
    EquilibriumDynamicsReadout where
  firstProbabilityValue := 1 / 2
  secondProbabilityValue := 1 / 2
  firstEnergyValue := 0
  secondEnergyValue := 1
  inverseTemperatureValue := 0
  initialTimeValue := 0
  finalTimeValue := 1
  dynamicalResponseResidualValue := 1

theorem equilibrium_inference_does_not_supply_time_dependent_dynamics :
    EquilibriumDynamicsReadout.HasCanonicalEquilibriumInference
        equilibriumWithoutResponseDynamics ∧
      equilibriumWithoutResponseDynamics.dynamicalResponseResidualValue = 1 ∧
        ¬EquilibriumDynamicsReadout.HasTimeDependentDynamics
          equilibriumWithoutResponseDynamics := by
  norm_num [EquilibriumDynamicsReadout.HasCanonicalEquilibriumInference,
    EquilibriumDynamicsReadout.HasTimeDependentDynamics,
    equilibriumWithoutResponseDynamics]

structure TwoLevelUnitaryReadout where
  initialFirstPopulationValue : Real
  initialSecondPopulationValue : Real
  finalFirstPopulationValue : Real
  finalSecondPopulationValue : Real

namespace TwoLevelUnitaryReadout

def HasNormalizedPopulations
    (readout : TwoLevelUnitaryReadout) : Prop :=
  0 ≤ readout.initialFirstPopulationValue ∧
    0 ≤ readout.initialSecondPopulationValue ∧
      readout.initialFirstPopulationValue +
          readout.initialSecondPopulationValue = 1 ∧
        0 ≤ readout.finalFirstPopulationValue ∧
          0 ≤ readout.finalSecondPopulationValue ∧
            readout.finalFirstPopulationValue +
              readout.finalSecondPopulationValue = 1

def IsUnitaryPopulationExchange
    (readout : TwoLevelUnitaryReadout) : Prop :=
  readout.finalFirstPopulationValue =
      readout.initialSecondPopulationValue ∧
    readout.finalSecondPopulationValue =
      readout.initialFirstPopulationValue

noncomputable def initialFineEntropyValue
    (readout : TwoLevelUnitaryReadout) : Real :=
  -(shannonEntropyTermValue readout.initialFirstPopulationValue +
    shannonEntropyTermValue readout.initialSecondPopulationValue)

noncomputable def finalFineEntropyValue
    (readout : TwoLevelUnitaryReadout) : Real :=
  -(shannonEntropyTermValue readout.finalFirstPopulationValue +
    shannonEntropyTermValue readout.finalSecondPopulationValue)

end TwoLevelUnitaryReadout

def exchangedPurePopulation : TwoLevelUnitaryReadout where
  initialFirstPopulationValue := 1
  initialSecondPopulationValue := 0
  finalFirstPopulationValue := 0
  finalSecondPopulationValue := 1

theorem unitary_exchange_can_preserve_fine_grained_entropy :
    TwoLevelUnitaryReadout.HasNormalizedPopulations exchangedPurePopulation ∧
      TwoLevelUnitaryReadout.IsUnitaryPopulationExchange
          exchangedPurePopulation ∧
        exchangedPurePopulation.initialFineEntropyValue =
          exchangedPurePopulation.finalFineEntropyValue := by
  norm_num [TwoLevelUnitaryReadout.HasNormalizedPopulations,
    TwoLevelUnitaryReadout.IsUnitaryPopulationExchange,
    TwoLevelUnitaryReadout.initialFineEntropyValue,
    TwoLevelUnitaryReadout.finalFineEntropyValue,
    exchangedPurePopulation, shannonEntropyTermValue]

inductive TestTime where
  | initial
  | middle
  | final
deriving DecidableEq

noncomputable def boundedEntropy : TestTime -> Real
  | .initial => 1
  | .middle => 2
  | .final => 3 / 2

theorem entropy_can_stay_above_its_initial_value_without_being_monotone :
    (∀ time, boundedEntropy .initial ≤ boundedEntropy time) ∧
      boundedEntropy .final < boundedEntropy .middle := by
  constructor
  · intro time
    cases time <;> norm_num [boundedEntropy]
  · norm_num [boundedEntropy]

inductive TestHistory where
  | uncorrelated
  | correlated
deriving DecidableEq

noncomputable def historyRateValue : TestHistory -> Real
  | .uncorrelated => 0
  | .correlated => 1 / 4

noncomputable def temporallyAmbiguous :
    TemporalPredictionContext TestHistory Nat Real Real Nat where
  densityAt := fun _ _ => 1 / 2
  rateAt := fun history _ => historyRateValue history
  compatibleWith := fun _ perturbation => perturbation = 0 ∨ perturbation = 1
  sameTemporalPredictions := fun left right =>
    historyRateValue left = historyRateValue right

theorem same_density_and_perturbation_knowledge_need_not_fix_temporal_predictions :
    temporallyAmbiguous.InformationGameWitness ((1 : Real) / 2) 0 := by
  refine ⟨.uncorrelated, .correlated, rfl, rfl, ?_, ?_⟩
  · intro perturbation
    rfl
  · norm_num [temporallyAmbiguous, historyRateValue]

theorem identical_instantaneous_density_need_not_fix_the_rate :
    temporallyAmbiguous.HistoryDependenceWitness := by
  exact ⟨.uncorrelated, .correlated, 0, rfl, by
    norm_num [temporallyAmbiguous, historyRateValue]⟩

structure CompositionReadout where
  initialTimeValue : Real
  intermediateTimeValue : Real
  finalTimeValue : Real
  correlationTimeValue : Real
  coarseStepValue : Real
  firstPropagatorValue : Real
  secondPropagatorValue : Real
  directPropagatorValue : Real
  compositionToleranceValue : Real

namespace CompositionReadout

def HasApproximateComposition
    (readout : CompositionReadout) : Prop :=
  readout.initialTimeValue < readout.intermediateTimeValue ∧
    readout.intermediateTimeValue < readout.finalTimeValue ∧
      0 < readout.correlationTimeValue ∧
        readout.correlationTimeValue < readout.coarseStepValue ∧
          0 < readout.compositionToleranceValue ∧
            |readout.directPropagatorValue -
                readout.secondPropagatorValue *
                  readout.firstPropagatorValue| ≤
              readout.compositionToleranceValue

def HasExactGroupLaw (readout : CompositionReadout) : Prop :=
  readout.directPropagatorValue =
    readout.secondPropagatorValue * readout.firstPropagatorValue

end CompositionReadout

noncomputable def shortMemoryComposition : CompositionReadout where
  initialTimeValue := 0
  intermediateTimeValue := 1
  finalTimeValue := 2
  correlationTimeValue := 1 / 10
  coarseStepValue := 1
  firstPropagatorValue := 1 / 2
  secondPropagatorValue := 1 / 2
  directPropagatorValue := 3 / 10
  compositionToleranceValue := 1 / 20

theorem approximate_composition_does_not_establish_an_exact_group_law :
    CompositionReadout.HasApproximateComposition shortMemoryComposition ∧
      |shortMemoryComposition.directPropagatorValue -
          shortMemoryComposition.secondPropagatorValue *
            shortMemoryComposition.firstPropagatorValue| =
        (1 : Real) / 20 ∧
        ¬CompositionReadout.HasExactGroupLaw shortMemoryComposition := by
  norm_num [CompositionReadout.HasApproximateComposition,
    CompositionReadout.HasExactGroupLaw, shortMemoryComposition]

structure TwoLevelRateReadout where
  upwardRateValue : Real
  downwardRateValue : Real
  inverseTemperatureValue : Real
  energyGapValue : Real
  equilibriumPopulationRatioValue : Real

namespace TwoLevelRateReadout

def HasSymmetricSemiclassicalRates
    (readout : TwoLevelRateReadout) : Prop :=
  0 < readout.upwardRateValue ∧
    readout.upwardRateValue = readout.downwardRateValue

def HasFiniteTemperatureDetailedBalance
    (readout : TwoLevelRateReadout) : Prop :=
  0 < readout.inverseTemperatureValue ∧
    0 < readout.energyGapValue ∧
      readout.equilibriumPopulationRatioValue =
          Real.exp
            (-readout.inverseTemperatureValue * readout.energyGapValue) ∧
        readout.equilibriumPopulationRatioValue =
          readout.upwardRateValue / readout.downwardRateValue

end TwoLevelRateReadout

def symmetricRatesAtNonzeroGap : TwoLevelRateReadout where
  upwardRateValue := 1
  downwardRateValue := 1
  inverseTemperatureValue := 1
  energyGapValue := 1
  equilibriumPopulationRatioValue := 1

theorem symmetric_semiclassical_rates_do_not_establish_finite_temperature_equilibrium :
    TwoLevelRateReadout.HasSymmetricSemiclassicalRates
        symmetricRatesAtNonzeroGap ∧
      symmetricRatesAtNonzeroGap.energyGapValue = 1 ∧
        ¬TwoLevelRateReadout.HasFiniteTemperatureDetailedBalance
          symmetricRatesAtNonzeroGap := by
  refine ⟨by
    norm_num [TwoLevelRateReadout.HasSymmetricSemiclassicalRates,
      symmetricRatesAtNonzeroGap], rfl, ?_⟩
  intro detailedBalance
  have exponentialEquality : Real.exp (-1 : Real) = 1 := by
    simpa [TwoLevelRateReadout.HasFiniteTemperatureDetailedBalance,
      symmetricRatesAtNonzeroGap] using detailedBalance.2.2.1.symm
  have exponentZero := (Real.exp_eq_one_iff (-1 : Real)).mp exponentialEquality
  norm_num at exponentZero

structure ReducedReliabilityReadout where
  subsystemCount : Nat
  subsystemMeanValue : Real
  globalMeanValue : Real
  subsystemVarianceValue : Real
  uncorrelatedGlobalVarianceValue : Real
  correlatedGlobalVarianceValue : Real
  reliabilityThresholdValue : Real

namespace ReducedReliabilityReadout

def HasReducedMeanRecovery
    (readout : ReducedReliabilityReadout) : Prop :=
  0 < readout.subsystemCount ∧
    readout.globalMeanValue =
      readout.subsystemCount * readout.subsystemMeanValue

def RetainsCorrelationAlternatives
    (readout : ReducedReliabilityReadout) : Prop :=
  0 < readout.subsystemVarianceValue ∧
    readout.uncorrelatedGlobalVarianceValue =
        readout.subsystemCount * readout.subsystemVarianceValue ∧
      readout.correlatedGlobalVarianceValue =
        readout.subsystemCount ^ 2 * readout.subsystemVarianceValue

def CanAssessReliabilityFromReducedState
    (readout : ReducedReliabilityReadout) : Prop :=
  (readout.uncorrelatedGlobalVarianceValue ≤
      readout.reliabilityThresholdValue) ↔
    (readout.correlatedGlobalVarianceValue ≤
      readout.reliabilityThresholdValue)

end ReducedReliabilityReadout

def reducedMeanWithAmbiguousCorrelations : ReducedReliabilityReadout where
  subsystemCount := 4
  subsystemMeanValue := 1
  globalMeanValue := 4
  subsystemVarianceValue := 1
  uncorrelatedGlobalVarianceValue := 4
  correlatedGlobalVarianceValue := 16
  reliabilityThresholdValue := 8

theorem reduced_mean_recovery_does_not_supply_prediction_reliability :
    ReducedReliabilityReadout.HasReducedMeanRecovery
        reducedMeanWithAmbiguousCorrelations ∧
      ReducedReliabilityReadout.RetainsCorrelationAlternatives
          reducedMeanWithAmbiguousCorrelations ∧
        reducedMeanWithAmbiguousCorrelations.uncorrelatedGlobalVarianceValue =
            4 ∧
          reducedMeanWithAmbiguousCorrelations.correlatedGlobalVarianceValue =
              16 ∧
            ¬ReducedReliabilityReadout.CanAssessReliabilityFromReducedState
              reducedMeanWithAmbiguousCorrelations := by
  norm_num [ReducedReliabilityReadout.HasReducedMeanRecovery,
    ReducedReliabilityReadout.RetainsCorrelationAlternatives,
    ReducedReliabilityReadout.CanAssessReliabilityFromReducedState,
    reducedMeanWithAmbiguousCorrelations]

structure QuantumBathScopeReadout where
  semiclassicalRateResidualValue : Real
  upwardRateValue : Real
  downwardRateValue : Real
  quantumBathTreatmentOrder : Nat
  quantumBathResidualValue : Real
  fullQuantumRegimeResidualValue : Real

namespace QuantumBathScopeReadout

def HasCompleteSemiclassicalCalculation
    (readout : QuantumBathScopeReadout) : Prop :=
  readout.semiclassicalRateResidualValue = 0 ∧
    0 < readout.upwardRateValue ∧
      readout.upwardRateValue = readout.downwardRateValue

def HasFullQuantumBathTreatment
    (readout : QuantumBathScopeReadout) : Prop :=
  0 < readout.quantumBathTreatmentOrder ∧
    readout.quantumBathResidualValue = 0 ∧
      readout.fullQuantumRegimeResidualValue = 0

end QuantumBathScopeReadout

def completedSemiclassicalWithoutQuantumBath : QuantumBathScopeReadout where
  semiclassicalRateResidualValue := 0
  upwardRateValue := 1
  downwardRateValue := 1
  quantumBathTreatmentOrder := 0
  quantumBathResidualValue := 1
  fullQuantumRegimeResidualValue := 1

theorem semiclassical_calculation_does_not_erase_deferred_quantum_bath_scope :
    QuantumBathScopeReadout.HasCompleteSemiclassicalCalculation
        completedSemiclassicalWithoutQuantumBath ∧
      completedSemiclassicalWithoutQuantumBath.quantumBathTreatmentOrder =
          0 ∧
        ¬QuantumBathScopeReadout.HasFullQuantumBathTreatment
          completedSemiclassicalWithoutQuantumBath := by
  norm_num [QuantumBathScopeReadout.HasCompleteSemiclassicalCalculation,
    QuantumBathScopeReadout.HasFullQuantumBathTreatment,
    completedSemiclassicalWithoutQuantumBath]

end Countermodels

end JaynesFramework

end PhysicsLogic.Papers.Jaynes1957
