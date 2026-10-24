import PhysicsLogic.Paradigm.ScaleAndRegime
import PhysicsLogic.Framework.OperationalErrorDisturbance
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Formal Logic of Ozawa 2003

This module parses Masanao Ozawa's *Universally valid reformulation of the
Heisenberg uncertainty principle on noise and disturbance in measurement*.
It keeps prepared-state dispersion, joint-measurement noise, and operational
measurement error/disturbance distinct; formalizes the general system-probe
measurement model; and exposes the exact hypotheses used for the universal
correlation-term and generalized error-disturbance inequalities.

The operator identities, norm estimates, quadrature input-output formulas,
and optical-device calculations remain explicit proposition-valued
calculation hypotheses. The experimental construction is retained as a
proposal, not as a completed observation.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.Ozawa2003

open PhysicsLogic.Paradigm.ScaleAndRegime
open PhysicsLogic.Framework

universe
  uDescription uSystem uState uPreparation uIntervention uProcedure
  uApparatus uObservable uRecord uRegime uError uDisturbance
  uDispersion uBound uCorrelation uOperator uMode uParameter

inductive OzawaTheory where
  | indirectQuantumMeasurementTheory

inductive OzawaWorld where
  | selectedSystemProbeExperiment

/--
Ozawa's source-specific operational-tradeoff derivation: system-probe rms
definitions, the noise/disturbance commutator identity and correlation term,
the generalized inequality, and separation of three uncertainty formulations.
-/
inductive OzawaOperationalTradeoffDerivation where
  | systemProbeRmsDefinitionsCommutatorCorrelationAndFormulationSeparation
deriving DecidableEq, Repr

structure OzawaTypes where
  Description : Type uDescription
  System : Type uSystem
  State : Type uState
  Preparation : Type uPreparation
  Intervention : Type uIntervention
  Procedure : Type uProcedure
  Apparatus : Type uApparatus
  Observable : Type uObservable
  Record : Type uRecord
  Regime : Type uRegime
  Error : Type uError
  Disturbance : Type uDisturbance
  Dispersion : Type uDispersion
  Bound : Type uBound
  Correlation : Type uCorrelation
  Operator : Type uOperator
  Mode : Type uMode
  Parameter : Type uParameter

/--
Paper-local scalar values in Ozawa's printed uncertainty relations.
`commutatorHalfBound` is the already-halved right-hand side
`|<psi|[A,B]|psi>| / 2`; `correlationMagnitude` is the absolute
correlation numerator before equation (14)'s explicit factor of one half.
Operator identities that supply these values remain explicit calculation
hypotheses.
-/
structure TradeoffFormulaReadout where
  error : Real
  disturbance : Real
  measuredDispersion : Real
  disturbedDispersion : Real
  commutatorHalfBound : Real
  correlationMagnitude : Real

namespace TradeoffFormulaReadout

/--
The displayed error, disturbance, dispersions, commutator half-bound, and
correlation magnitude are rms or absolute-value quantities.
-/
def RmsAndMagnitudeDomainAt (readout : TradeoffFormulaReadout) : Prop :=
  0 ≤ readout.error ∧
    0 ≤ readout.disturbance ∧
      0 ≤ readout.measuredDispersion ∧
        0 ≤ readout.disturbedDispersion ∧
          0 ≤ readout.commutatorHalfBound ∧
            0 ≤ readout.correlationMagnitude

/--
Original arXiv v1 p. 3, equation (14): the universally valid relation retains
the additional half-correlation term rather than replacing it by a named
tradeoff predicate.
-/
def EquationFourteenUniversalCorrelationTradeoffAt
    (readout : TradeoffFormulaReadout) : Prop :=
  readout.RmsAndMagnitudeDomainAt ∧
    readout.commutatorHalfBound ≤
      readout.error * readout.disturbance +
        readout.correlationMagnitude / 2

/--
Original arXiv v1 p. 3, equation (15): the generalized relation adds the two
error/dispersion cross terms to the error-disturbance product.
-/
def EquationFifteenGeneralizedTradeoffAt
    (readout : TradeoffFormulaReadout) : Prop :=
  readout.RmsAndMagnitudeDomainAt ∧
    readout.commutatorHalfBound ≤
      readout.error * readout.disturbance +
        readout.error * readout.disturbedDispersion +
          readout.measuredDispersion * readout.disturbance

/--
Original arXiv v1 p. 1, equation (2), recovered on p. 3 under independent
intervention: the product-only noise-disturbance relation.
-/
def EquationTwoProductOnlyTradeoffAt
    (readout : TradeoffFormulaReadout) : Prop :=
  readout.RmsAndMagnitudeDomainAt ∧
    readout.commutatorHalfBound ≤
      readout.error * readout.disturbance

namespace Countermodels

/--
A physically admissible rms readout with a strictly positive commutator
half-bound still need not satisfy any of the three printed lower bounds.
The magnitude domain and noncommuting-observable input are genuine partial
data, not a tradeoff label.
-/
def NamedTradeoffOutputsAt (readout : TradeoffFormulaReadout) : Prop :=
  readout.RmsAndMagnitudeDomainAt ∧
    0 < readout.commutatorHalfBound

/-- All names can be present while every displayed lower bound fails. -/
def zeroTradeoffOutputs : TradeoffFormulaReadout where
  error := 0
  disturbance := 0
  measuredDispersion := 0
  disturbedDispersion := 0
  commutatorHalfBound := 1
  correlationMagnitude := 0

theorem
    named_tradeoff_outputs_do_not_supply_equations_two_fourteen_and_fifteen :
    NamedTradeoffOutputsAt zeroTradeoffOutputs ∧
      ¬zeroTradeoffOutputs.EquationTwoProductOnlyTradeoffAt ∧
        ¬zeroTradeoffOutputs.EquationFourteenUniversalCorrelationTradeoffAt ∧
          ¬zeroTradeoffOutputs.EquationFifteenGeneralizedTradeoffAt := by
  norm_num [NamedTradeoffOutputsAt, zeroTradeoffOutputs,
    RmsAndMagnitudeDomainAt, EquationTwoProductOnlyTradeoffAt,
    EquationFourteenUniversalCorrelationTradeoffAt,
    EquationFifteenGeneralizedTradeoffAt]

end Countermodels

end TradeoffFormulaReadout

/-- Paper-local physical, mathematical, and apparatus vocabulary. -/
structure Framework (T : OzawaTypes) where
  selectedDescription : T.Description
  objectSystem : T.System
  probeSystem : T.System
  inputState : T.State
  probeState : T.State
  compositeInputState : T.State
  compositeOutputState : T.State
  selectedPreparation : T.Preparation
  selectedIntervention : T.Intervention
  selectedProcedure : T.Procedure
  selectedApparatus : T.Apparatus
  noiselessFollowupApparatus : T.Apparatus
  combinedJointApparatus : T.Apparatus
  selectedRecord : T.Record
  measuredObservable : T.Observable
  disturbedObservable : T.Observable
  probeMeter : T.Observable
  noiseOperator : T.Operator
  disturbanceOperator : T.Operator
  measurementError : T.Error
  jointFirstNoise : T.Error
  jointSecondNoise : T.Error
  baeMeasurementError : T.Error
  transducerMeasurementError : T.Error
  observableDisturbance : T.Disturbance
  baeMeasuredDisturbance : T.Disturbance
  baeConjugateDisturbance : T.Disturbance
  transducerMeasuredDisturbance : T.Disturbance
  transducerConjugateDisturbance : T.Disturbance
  measuredDispersion : T.Dispersion
  disturbedDispersion : T.Dispersion
  commutatorBound : T.Bound
  correlationTerm : T.Correlation
  quantumRegime : T.Regime
  independentInterventionRegime : T.Regime
  dependentInterventionRegime : T.Regime

  /-- Scalar carriers for equations (2), (14), and (15). -/
  errorValueAt : T.Error -> Real
  disturbanceValueAt : T.Disturbance -> Real
  dispersionValueAt : T.Dispersion -> Real
  boundValueAt : T.Bound -> Real
  correlationMagnitudeValueAt : T.Correlation -> Real

  signalMode : T.Mode
  probeMode : T.Mode
  signalPositionQuadrature : T.Observable
  signalConjugateQuadrature : T.Observable
  probePositionQuadrature : T.Observable
  probeConjugateQuadrature : T.Observable
  baeIntervention : T.Intervention
  conjugateBaeIntervention : T.Intervention
  transducerIntervention : T.Intervention
  baeApparatus : T.Apparatus
  transducerApparatus : T.Apparatus
  opticalGain : T.Parameter
  squeezeParameter : T.Parameter
  rotationParameter : T.Parameter

  validity : ValidityContext T.Description T.Regime
  prepares : T.Preparation -> T.System -> T.State -> T.Regime -> Prop
  performs :
    T.Procedure -> T.Apparatus -> T.Intervention -> T.System ->
      T.State -> T.State -> T.Record -> T.Regime -> Prop
  stateDispersionRelationAt :
    T.Dispersion -> T.Dispersion -> T.Bound -> T.State -> T.Regime -> Prop
  stateDispersionConcernsPreparationAt :
    T.State -> T.Observable -> T.Observable -> T.Regime -> Prop
  stateDispersionDirectlyConstrainsDeviceAccuracyAt :
    T.State -> T.Apparatus -> T.Regime -> Prop
  noiseDisturbanceProductLawProposedAt :
    T.Error -> T.Disturbance -> T.Bound -> T.Apparatus -> T.State ->
      T.Regime -> Prop
  jointMeasurementProductLawAt :
    T.Error -> T.Error -> T.Bound -> T.Apparatus -> T.State -> T.Regime -> Prop
  jointUnbiasednessAt :
    T.Apparatus -> T.Observable -> T.Observable -> T.Regime -> Prop
  sequentialApparatusCombinedAt :
    T.Apparatus -> T.Apparatus -> T.Apparatus -> T.Regime -> Prop
  followupMeasurementNoiselessAt :
    T.Apparatus -> T.Observable -> T.Regime -> Prop
  combinedFirstNoiseEqualsOriginalNoiseAt :
    T.Error -> T.Error -> T.Apparatus -> T.Apparatus -> T.Observable ->
      T.Regime -> Prop
  combinedSecondNoiseEqualsFirstDisturbanceAt :
    T.Error -> T.Disturbance -> T.Apparatus -> T.Apparatus -> T.Observable ->
      T.Regime -> Prop
  noiselessFirstMeasurementGuaranteesJointUnbiasednessAt :
    T.Apparatus -> T.Apparatus -> T.Regime -> Prop
  jointMeasurementReductionUniversallyValidAt :
    T.Apparatus -> T.Apparatus -> T.Regime -> Prop

  objectProbeInitiallyProductAt :
    T.System -> T.System -> T.State -> T.State -> T.State -> T.Regime -> Prop
  measuringInteractionUnitaryAt :
    T.Intervention -> T.System -> T.System -> T.Regime -> Prop
  probeMeterReadAfterInteractionAt :
    T.Observable -> T.Intervention -> T.Record -> T.Regime -> Prop
  outputDistributionGivenByBornRuleAt :
    T.Record -> T.Observable -> T.State -> T.Regime -> Prop
  errorDefinedAsRmsOutputDeviationAt :
    T.Error -> T.Observable -> T.Observable -> T.State -> T.Regime -> Prop
  zeroErrorIffPreciseMeasurementAt :
    T.Error -> T.Apparatus -> T.Observable -> T.Regime -> Prop
  disturbanceDefinedAsRmsObservableChangeAt :
    T.Disturbance -> T.Observable -> T.Intervention -> T.State ->
      T.Regime -> Prop
  zeroDisturbanceIffDistributionUnchangedAt :
    T.Disturbance -> T.Apparatus -> T.Observable -> T.Regime -> Prop

  outputMeterCommutesWithOutputObservableAt :
    T.Observable -> T.Observable -> T.Intervention -> T.Regime -> Prop
  noiseOperatorDefinedAt :
    T.Operator -> T.Observable -> T.Observable -> T.Intervention ->
      T.Regime -> Prop
  disturbanceOperatorDefinedAt :
    T.Operator -> T.Observable -> T.Intervention -> T.Regime -> Prop
  noiseDisturbanceCommutatorIdentityCalculatedAt :
    T.Operator -> T.Operator -> T.Observable -> T.Observable ->
      T.Intervention -> T.Regime -> Prop
  triangleInequalityAppliedToCommutatorIdentityAt :
    T.Operator -> T.Operator -> T.Correlation -> T.Bound -> T.Regime -> Prop
  stateDispersionAppliedToNoiseDisturbanceOperatorsAt :
    T.Operator -> T.Operator -> T.Error -> T.Disturbance -> T.Regime -> Prop
  universalCorrelationTradeoffCalculatedAt :
    T.Error -> T.Disturbance -> T.Correlation -> T.Bound -> T.Apparatus ->
      T.State -> T.Regime -> Prop

  inputDispersionsRepresentedAt :
    T.Dispersion -> T.Dispersion -> T.Observable -> T.Observable ->
      T.State -> T.Regime -> Prop
  crossTermBoundsCalculatedAt :
    T.Error -> T.Disturbance -> T.Dispersion -> T.Dispersion ->
      T.Correlation -> T.Regime -> Prop
  generalizedTradeoffCalculatedAt :
    T.Error -> T.Disturbance -> T.Dispersion -> T.Dispersion -> T.Bound ->
      T.Apparatus -> T.State -> T.Regime -> Prop
  generalizedTradeoffUniversalAt :
    T.Description -> T.Regime -> Prop

  independentInterventionAt :
    T.Intervention -> T.Observable -> T.Observable -> T.Regime -> Prop
  correlationTermVanishesAt :
    T.Correlation -> T.Intervention -> T.Regime -> Prop
  productOnlyTradeoffCalculatedAt :
    T.Error -> T.Disturbance -> T.Bound -> T.Apparatus -> T.State ->
      T.Regime -> Prop
  independentInterventionProductLawUniversalAt :
    T.Description -> T.Regime -> Prop

  baeInputOutputRelationsCalculatedAt :
    T.Intervention -> T.Apparatus -> T.Mode -> T.Mode -> T.Parameter ->
      T.Regime -> Prop
  baeProbeMeterSelectedAt :
    T.Observable -> T.Parameter -> T.Apparatus -> T.Intervention -> T.Regime ->
      Prop
  probeModePreparedInVacuumAt :
    T.System -> T.Mode -> T.State -> T.Regime -> Prop
  baeIndependentInterventionAt :
    T.Intervention -> T.Observable -> T.Observable -> T.Regime -> Prop
  baeMeasuredObservableUndisturbedAt :
    T.Disturbance -> T.Observable -> T.Apparatus -> T.Intervention ->
      T.Regime -> Prop
  baeNoiseDisturbanceCalculatedAt :
    T.Error -> T.Disturbance -> T.Observable -> T.Observable -> T.Apparatus ->
      T.Intervention -> T.State -> T.Regime -> Prop
  minimumProductBoundAttainedAt :
    T.Error -> T.Disturbance -> T.Bound -> T.Apparatus -> T.Regime -> Prop

  transducerInputOutputRelationsCalculatedAt :
    T.Intervention -> T.Apparatus -> T.Mode -> T.Mode -> T.Regime -> Prop
  transducerProbeMeterSelectedAt :
    T.Observable -> T.Apparatus -> T.Intervention -> T.Regime -> Prop
  probeQuadratureNearlySharpAt :
    T.System -> T.Observable -> T.State -> T.Regime -> Prop
  transducerDependentInterventionAt :
    T.Intervention -> T.Observable -> T.Observable -> T.Regime -> Prop
  transducerErrorZeroAt :
    T.Error -> T.Observable -> T.Apparatus -> T.Intervention -> T.Regime -> Prop
  transducerMeasuredObservableNearlyUndisturbedAt :
    T.Disturbance -> T.Observable -> T.Apparatus -> T.Intervention ->
      T.Regime -> Prop
  conjugateErrorDisturbanceProductZeroAt :
    T.Error -> T.Disturbance -> T.Observable -> T.Observable ->
      T.Apparatus -> T.Intervention -> T.Regime -> Prop
  productOnlyBoundViolatedAt :
    T.Error -> T.Disturbance -> T.Bound -> T.Apparatus -> T.Intervention ->
      T.Regime -> Prop
  generalizedTradeoffRetainedAt :
    T.Error -> T.Disturbance -> T.Dispersion -> T.Dispersion -> T.Bound ->
      T.Apparatus -> T.Intervention -> T.Regime -> Prop
  linearInteractionGuaranteesProductOnlyLawAt :
    T.Intervention -> T.Regime -> Prop

  fiveStepOpticalSequenceSpecifiedAt :
    T.Intervention -> T.Mode -> T.Mode -> T.Regime -> Prop
  opticalParameterConstraintSelectedAt :
    T.Parameter -> T.Parameter -> T.Regime -> Prop
  baeFactorsCalculatedAt :
    T.Intervention -> T.Intervention -> T.Parameter -> T.Parameter ->
      T.Regime -> Prop
  opticalCompositionRealizesTransducerAt :
    T.Intervention -> T.Intervention -> T.Intervention -> T.Regime -> Prop
  homodyneReadoutImplementsSelectedMeasurementAt :
    T.Apparatus -> T.Intervention -> T.Observable -> T.Regime -> Prop
  experimentalImplementationProposedAt :
    T.Apparatus -> T.Intervention -> T.Regime -> Prop
  experimentalConfirmationCompletedAt :
    T.Apparatus -> T.Intervention -> T.Regime -> Prop

  theoryUsesSharedOperationalErrorDisturbanceModelAt :
    OzawaTheory ->
      OperationalErrorDisturbanceModel
        T.Description T.System T.State T.Preparation T.Intervention T.Procedure
          T.Apparatus T.Observable T.Record T.Error T.Disturbance T.Bound
            T.Regime -> Prop
  sharedOperationalErrorDisturbanceModelRepresentsWorldAt :
    OperationalErrorDisturbanceModel
        T.Description T.System T.State T.Preparation T.Intervention T.Procedure
          T.Apparatus T.Observable T.Record T.Error T.Disturbance T.Bound
            T.Regime ->
      OzawaWorld -> Prop
  theoryAcceptsSharedOperationalErrorDisturbanceClaimAt :
    OzawaTheory ->
      OperationalErrorDisturbanceModel
        T.Description T.System T.State T.Preparation T.Intervention T.Procedure
          T.Apparatus T.Observable T.Record T.Error T.Disturbance T.Bound
            T.Regime ->
      OperationalErrorDisturbanceClaim -> Prop
  worldRealizesSharedOperationalErrorDisturbanceClaimAt :
    OzawaWorld ->
      OperationalErrorDisturbanceModel
        T.Description T.System T.State T.Preparation T.Intervention T.Procedure
          T.Apparatus T.Observable T.Record T.Error T.Disturbance T.Bound
            T.Regime ->
      OperationalErrorDisturbanceClaim -> Prop

namespace Framework

variable {T : OzawaTypes}

def validityContext (framework : Framework T) :
    ValidityContext T.Description T.Regime :=
  framework.validity

/--
The selected scalar values appearing in Ozawa's three central
noise-disturbance relations.  The error and disturbance are operational
quantities, while the two dispersions remain input-state quantities.
-/
def selectedTradeoffFormulaReadout
    (framework : Framework T) : TradeoffFormulaReadout where
  error := framework.errorValueAt framework.measurementError
  disturbance :=
    framework.disturbanceValueAt framework.observableDisturbance
  measuredDispersion :=
    framework.dispersionValueAt framework.measuredDispersion
  disturbedDispersion :=
    framework.dispersionValueAt framework.disturbedDispersion
  commutatorHalfBound :=
    framework.boundValueAt framework.commutatorBound
  correlationMagnitude :=
    framework.correlationMagnitudeValueAt framework.correlationTerm

/-- Ozawa's equation (14) at the selected apparatus and input state. -/
def EquationFourteenUniversalCorrelationTradeoffFormulaAt
    (framework : Framework T) : Prop :=
  framework.selectedTradeoffFormulaReadout
    |>.EquationFourteenUniversalCorrelationTradeoffAt

/-- Ozawa's equation (15) at the selected apparatus and input state. -/
def EquationFifteenGeneralizedTradeoffFormulaAt
    (framework : Framework T) : Prop :=
  framework.selectedTradeoffFormulaReadout
    |>.EquationFifteenGeneralizedTradeoffAt

/-- Ozawa's equation (2), recovered for the selected independent route. -/
def EquationTwoProductOnlyTradeoffFormulaAt
    (framework : Framework T) : Prop :=
  framework.selectedTradeoffFormulaReadout
    |>.EquationTwoProductOnlyTradeoffAt

def UncertaintyFormulationSetup (framework : Framework T) : Prop :=
  framework.stateDispersionRelationAt
      framework.measuredDispersion framework.disturbedDispersion
        framework.commutatorBound framework.inputState
          framework.quantumRegime ∧
    framework.stateDispersionConcernsPreparationAt
        framework.inputState framework.measuredObservable
          framework.disturbedObservable framework.quantumRegime ∧
      framework.noiseDisturbanceProductLawProposedAt
          framework.measurementError framework.observableDisturbance
            framework.commutatorBound framework.selectedApparatus
              framework.inputState framework.quantumRegime ∧
        (framework.jointUnbiasednessAt
            framework.combinedJointApparatus framework.measuredObservable
              framework.disturbedObservable framework.quantumRegime ->
          framework.jointMeasurementProductLawAt
            framework.jointFirstNoise framework.jointSecondNoise
              framework.commutatorBound framework.combinedJointApparatus
                framework.inputState framework.quantumRegime)

def SequentialJointMeasurementAssessment (framework : Framework T) : Prop :=
  framework.UncertaintyFormulationSetup ->
    framework.sequentialApparatusCombinedAt
        framework.selectedApparatus framework.noiselessFollowupApparatus
          framework.combinedJointApparatus framework.quantumRegime ∧
      framework.followupMeasurementNoiselessAt
          framework.noiselessFollowupApparatus framework.disturbedObservable
            framework.quantumRegime ∧
        framework.combinedFirstNoiseEqualsOriginalNoiseAt
            framework.jointFirstNoise framework.measurementError
              framework.selectedApparatus framework.combinedJointApparatus
                framework.measuredObservable framework.quantumRegime ∧
          framework.combinedSecondNoiseEqualsFirstDisturbanceAt
              framework.jointSecondNoise framework.observableDisturbance
                framework.selectedApparatus framework.combinedJointApparatus
                  framework.disturbedObservable framework.quantumRegime ∧
            (framework.jointMeasurementProductLawAt
                framework.jointFirstNoise framework.jointSecondNoise
                  framework.commutatorBound framework.combinedJointApparatus
                    framework.inputState framework.quantumRegime ->
            framework.productOnlyTradeoffCalculatedAt
              framework.measurementError framework.observableDisturbance
                framework.commutatorBound framework.selectedApparatus
                  framework.inputState framework.quantumRegime) ∧
            ¬framework.noiselessFirstMeasurementGuaranteesJointUnbiasednessAt
                framework.selectedApparatus framework.combinedJointApparatus
                  framework.quantumRegime ∧
              ¬framework.jointMeasurementReductionUniversallyValidAt
                framework.selectedApparatus framework.combinedJointApparatus
                  framework.quantumRegime ∧
                ¬framework.stateDispersionDirectlyConstrainsDeviceAccuracyAt
                  framework.inputState framework.selectedApparatus
                    framework.quantumRegime

def EstablishedUncertaintyFormulationDistinction
    (framework : Framework T) : Prop :=
  framework.UncertaintyFormulationSetup ∧
    framework.SequentialJointMeasurementAssessment ∧
      framework.sequentialApparatusCombinedAt
          framework.selectedApparatus framework.noiselessFollowupApparatus
            framework.combinedJointApparatus framework.quantumRegime ∧
        framework.followupMeasurementNoiselessAt
            framework.noiselessFollowupApparatus framework.disturbedObservable
              framework.quantumRegime ∧
          framework.combinedFirstNoiseEqualsOriginalNoiseAt
              framework.jointFirstNoise framework.measurementError
                framework.selectedApparatus framework.combinedJointApparatus
                  framework.measuredObservable framework.quantumRegime ∧
            framework.combinedSecondNoiseEqualsFirstDisturbanceAt
                framework.jointSecondNoise framework.observableDisturbance
                  framework.selectedApparatus framework.combinedJointApparatus
                    framework.disturbedObservable framework.quantumRegime ∧
              (framework.jointUnbiasednessAt
                  framework.combinedJointApparatus framework.measuredObservable
                    framework.disturbedObservable framework.quantumRegime ->
              framework.productOnlyTradeoffCalculatedAt
                framework.measurementError framework.observableDisturbance
                  framework.commutatorBound framework.selectedApparatus
                    framework.inputState framework.quantumRegime) ∧
              ¬framework.noiselessFirstMeasurementGuaranteesJointUnbiasednessAt
                  framework.selectedApparatus framework.combinedJointApparatus
                    framework.quantumRegime ∧
                ¬framework.jointMeasurementReductionUniversallyValidAt
                  framework.selectedApparatus framework.combinedJointApparatus
                    framework.quantumRegime ∧
                  ¬framework.stateDispersionDirectlyConstrainsDeviceAccuracyAt
                    framework.inputState framework.selectedApparatus
                      framework.quantumRegime

theorem sequential_joint_measurement_analysis_separates_three_formulations
    (framework : Framework T)
    (setup : framework.UncertaintyFormulationSetup)
    (assessment : framework.SequentialJointMeasurementAssessment) :
    framework.EstablishedUncertaintyFormulationDistinction := by
  rcases assessment setup with
    ⟨combined, noiseless, firstNoiseEquality, secondNoiseEquality, transfer,
      notGuaranteed, notUniversal, notDeviceAccuracy⟩
  have conditionalProduct :
      framework.jointUnbiasednessAt
          framework.combinedJointApparatus framework.measuredObservable
            framework.disturbedObservable framework.quantumRegime ->
        framework.productOnlyTradeoffCalculatedAt
          framework.measurementError framework.observableDisturbance
            framework.commutatorBound framework.selectedApparatus
              framework.inputState framework.quantumRegime := by
    intro unbiased
    exact transfer (setup.2.2.2 unbiased)
  exact
    ⟨setup, assessment, combined, noiseless, firstNoiseEquality,
      secondNoiseEquality, conditionalProduct, notGuaranteed, notUniversal,
      notDeviceAccuracy⟩

def GeneralMeasurementModelSetup (framework : Framework T) : Prop :=
  framework.validity.validAt
      framework.selectedDescription framework.quantumRegime ∧
    framework.prepares
        framework.selectedPreparation framework.objectSystem
          framework.inputState framework.quantumRegime ∧
      framework.performs
          framework.selectedProcedure framework.selectedApparatus
            framework.selectedIntervention framework.objectSystem
              framework.compositeInputState framework.compositeOutputState
                framework.selectedRecord framework.quantumRegime ∧
        framework.objectProbeInitiallyProductAt
            framework.objectSystem framework.probeSystem framework.inputState
              framework.probeState framework.compositeInputState
                framework.quantumRegime ∧
          framework.measuringInteractionUnitaryAt
              framework.selectedIntervention framework.objectSystem
                framework.probeSystem framework.quantumRegime ∧
            framework.probeMeterReadAfterInteractionAt
                framework.probeMeter framework.selectedIntervention
                  framework.selectedRecord framework.quantumRegime ∧
              framework.outputDistributionGivenByBornRuleAt
                framework.selectedRecord framework.probeMeter
                  framework.compositeInputState framework.quantumRegime

def OperationalDefinitionsCalculation (framework : Framework T) : Prop :=
  framework.GeneralMeasurementModelSetup ->
    framework.errorDefinedAsRmsOutputDeviationAt
        framework.measurementError framework.probeMeter
          framework.measuredObservable framework.compositeInputState
            framework.quantumRegime ∧
      framework.zeroErrorIffPreciseMeasurementAt
          framework.measurementError framework.selectedApparatus
            framework.measuredObservable framework.quantumRegime ∧
        framework.disturbanceDefinedAsRmsObservableChangeAt
            framework.observableDisturbance framework.disturbedObservable
              framework.selectedIntervention framework.compositeInputState
                framework.quantumRegime ∧
          framework.zeroDisturbanceIffDistributionUnchangedAt
            framework.observableDisturbance framework.selectedApparatus
              framework.disturbedObservable framework.quantumRegime

def EstablishedOperationalDefinitions (framework : Framework T) : Prop :=
  framework.GeneralMeasurementModelSetup ∧
    framework.OperationalDefinitionsCalculation ∧
      framework.errorDefinedAsRmsOutputDeviationAt
          framework.measurementError framework.probeMeter
            framework.measuredObservable framework.compositeInputState
              framework.quantumRegime ∧
        framework.zeroErrorIffPreciseMeasurementAt
            framework.measurementError framework.selectedApparatus
              framework.measuredObservable framework.quantumRegime ∧
          framework.disturbanceDefinedAsRmsObservableChangeAt
              framework.observableDisturbance framework.disturbedObservable
                framework.selectedIntervention framework.compositeInputState
                  framework.quantumRegime ∧
            framework.zeroDisturbanceIffDistributionUnchangedAt
              framework.observableDisturbance framework.selectedApparatus
                framework.disturbedObservable framework.quantumRegime

theorem system_probe_model_establishes_operational_definitions
    (framework : Framework T)
    (setup : framework.GeneralMeasurementModelSetup)
    (calculation : framework.OperationalDefinitionsCalculation) :
    framework.EstablishedOperationalDefinitions := by
  rcases calculation setup with
    ⟨errorDefinition, preciseEquivalence, disturbanceDefinition,
      nondisturbanceEquivalence⟩
  exact
    ⟨setup, calculation, errorDefinition, preciseEquivalence,
      disturbanceDefinition, nondisturbanceEquivalence⟩

def UniversalCorrelationTradeoffLocalSetup
    (framework : Framework T) : Prop :=
  framework.outputMeterCommutesWithOutputObservableAt
      framework.probeMeter framework.disturbedObservable
        framework.selectedIntervention framework.quantumRegime ∧
    framework.noiseOperatorDefinedAt
        framework.noiseOperator framework.probeMeter
          framework.measuredObservable framework.selectedIntervention
            framework.quantumRegime ∧
      framework.disturbanceOperatorDefinedAt
          framework.disturbanceOperator framework.disturbedObservable
            framework.selectedIntervention framework.quantumRegime

def UniversalCorrelationTradeoffSetup (framework : Framework T) : Prop :=
  framework.EstablishedOperationalDefinitions ∧
    framework.UniversalCorrelationTradeoffLocalSetup

theorem operational_definitions_and_universal_local_setup_yield_universal_setup
    (framework : Framework T)
    (definitions : framework.EstablishedOperationalDefinitions)
    (localSetup : framework.UniversalCorrelationTradeoffLocalSetup) :
    framework.UniversalCorrelationTradeoffSetup :=
  ⟨definitions, localSetup⟩

def UniversalCorrelationTradeoffCalculation
    (framework : Framework T) : Prop :=
  framework.UniversalCorrelationTradeoffSetup ->
    framework.noiseDisturbanceCommutatorIdentityCalculatedAt
        framework.noiseOperator framework.disturbanceOperator
          framework.measuredObservable framework.disturbedObservable
            framework.selectedIntervention framework.quantumRegime ∧
      framework.triangleInequalityAppliedToCommutatorIdentityAt
          framework.noiseOperator framework.disturbanceOperator
            framework.correlationTerm framework.commutatorBound
              framework.quantumRegime ∧
        framework.stateDispersionAppliedToNoiseDisturbanceOperatorsAt
            framework.noiseOperator framework.disturbanceOperator
              framework.measurementError framework.observableDisturbance
                framework.quantumRegime ∧
          framework.universalCorrelationTradeoffCalculatedAt
            framework.measurementError framework.observableDisturbance
              framework.correlationTerm framework.commutatorBound
                framework.selectedApparatus framework.inputState
                  framework.quantumRegime ∧
            framework.EquationFourteenUniversalCorrelationTradeoffFormulaAt

def EstablishedUniversalCorrelationTradeoff
    (framework : Framework T) : Prop :=
  framework.UniversalCorrelationTradeoffSetup ∧
    framework.UniversalCorrelationTradeoffCalculation ∧
      framework.noiseDisturbanceCommutatorIdentityCalculatedAt
          framework.noiseOperator framework.disturbanceOperator
            framework.measuredObservable framework.disturbedObservable
              framework.selectedIntervention framework.quantumRegime ∧
        framework.triangleInequalityAppliedToCommutatorIdentityAt
            framework.noiseOperator framework.disturbanceOperator
              framework.correlationTerm framework.commutatorBound
                framework.quantumRegime ∧
          framework.stateDispersionAppliedToNoiseDisturbanceOperatorsAt
              framework.noiseOperator framework.disturbanceOperator
                framework.measurementError framework.observableDisturbance
                  framework.quantumRegime ∧
            framework.universalCorrelationTradeoffCalculatedAt
              framework.measurementError framework.observableDisturbance
                framework.correlationTerm framework.commutatorBound
                  framework.selectedApparatus framework.inputState
                    framework.quantumRegime ∧
              framework.EquationFourteenUniversalCorrelationTradeoffFormulaAt

theorem commutator_identity_establishes_universal_correlation_tradeoff
    (framework : Framework T)
    (setup : framework.UniversalCorrelationTradeoffSetup)
    (calculation : framework.UniversalCorrelationTradeoffCalculation) :
    framework.EstablishedUniversalCorrelationTradeoff := by
  rcases calculation setup with
    ⟨identity, triangle, dispersion, tradeoff, formula⟩
  exact
    ⟨setup, calculation, identity, triangle, dispersion, tradeoff, formula⟩

/--
The operator calculation retains the value-level content of equation (14);
the named universal-tradeoff output alone is not used as a substitute.
-/
theorem universal_correlation_tradeoff_calculation_retains_equation_fourteen
    (framework : Framework T)
    (setup : framework.UniversalCorrelationTradeoffSetup)
    (calculation : framework.UniversalCorrelationTradeoffCalculation) :
    framework.EquationFourteenUniversalCorrelationTradeoffFormulaAt := by
  rcases calculation setup with
    ⟨_identity, _triangle, _dispersion, _tradeoff, formula⟩
  exact formula

def GeneralizedTradeoffLocalSetup (framework : Framework T) : Prop :=
  framework.inputDispersionsRepresentedAt
    framework.measuredDispersion framework.disturbedDispersion
      framework.measuredObservable framework.disturbedObservable
        framework.inputState framework.quantumRegime

def GeneralizedTradeoffSetup (framework : Framework T) : Prop :=
  framework.EstablishedUniversalCorrelationTradeoff ∧
    framework.GeneralizedTradeoffLocalSetup

theorem universal_tradeoff_and_generalized_local_setup_yield_generalized_setup
    (framework : Framework T)
    (universal : framework.EstablishedUniversalCorrelationTradeoff)
    (localSetup : framework.GeneralizedTradeoffLocalSetup) :
    framework.GeneralizedTradeoffSetup :=
  ⟨universal, localSetup⟩

def GeneralizedTradeoffCalculation (framework : Framework T) : Prop :=
  framework.GeneralizedTradeoffSetup ->
    framework.crossTermBoundsCalculatedAt
        framework.measurementError framework.observableDisturbance
          framework.measuredDispersion framework.disturbedDispersion
            framework.correlationTerm framework.quantumRegime ∧
      framework.generalizedTradeoffCalculatedAt
          framework.measurementError framework.observableDisturbance
            framework.measuredDispersion framework.disturbedDispersion
              framework.commutatorBound framework.selectedApparatus
                framework.inputState framework.quantumRegime ∧
        framework.generalizedTradeoffUniversalAt
          framework.selectedDescription framework.quantumRegime ∧
          framework.EquationFifteenGeneralizedTradeoffFormulaAt

def EstablishedGeneralizedTradeoff (framework : Framework T) : Prop :=
  framework.GeneralizedTradeoffSetup ∧
    framework.GeneralizedTradeoffCalculation ∧
      framework.crossTermBoundsCalculatedAt
          framework.measurementError framework.observableDisturbance
            framework.measuredDispersion framework.disturbedDispersion
              framework.correlationTerm framework.quantumRegime ∧
        framework.generalizedTradeoffCalculatedAt
            framework.measurementError framework.observableDisturbance
              framework.measuredDispersion framework.disturbedDispersion
                framework.commutatorBound framework.selectedApparatus
                  framework.inputState framework.quantumRegime ∧
          framework.generalizedTradeoffUniversalAt
            framework.selectedDescription framework.quantumRegime ∧
            framework.EquationFifteenGeneralizedTradeoffFormulaAt

theorem cross_term_bounds_establish_generalized_tradeoff
    (framework : Framework T)
    (setup : framework.GeneralizedTradeoffSetup)
    (calculation : framework.GeneralizedTradeoffCalculation) :
    framework.EstablishedGeneralizedTradeoff := by
  rcases calculation setup with
    ⟨crossTerms, generalized, universal, formula⟩
  exact
    ⟨setup, calculation, crossTerms, generalized, universal, formula⟩

/--
The cross-term calculation retains equation (15) as a scalar inequality.
-/
theorem generalized_tradeoff_calculation_retains_equation_fifteen
    (framework : Framework T)
    (setup : framework.GeneralizedTradeoffSetup)
    (calculation : framework.GeneralizedTradeoffCalculation) :
    framework.EquationFifteenGeneralizedTradeoffFormulaAt := by
  rcases calculation setup with
    ⟨_crossTerms, _generalized, _universal, formula⟩
  exact formula

def IndependentInterventionLocalSetup (framework : Framework T) : Prop :=
  framework.validity.validAt
      framework.selectedDescription framework.independentInterventionRegime ∧
    framework.independentInterventionAt
      framework.selectedIntervention framework.measuredObservable
        framework.disturbedObservable framework.independentInterventionRegime

def IndependentInterventionSetup (framework : Framework T) : Prop :=
  framework.EstablishedUniversalCorrelationTradeoff ∧
    framework.IndependentInterventionLocalSetup

theorem universal_tradeoff_and_independent_local_setup_yield_independent_setup
    (framework : Framework T)
    (universal : framework.EstablishedUniversalCorrelationTradeoff)
    (localSetup : framework.IndependentInterventionLocalSetup) :
    framework.IndependentInterventionSetup :=
  ⟨universal, localSetup⟩

def IndependentInterventionCalculation (framework : Framework T) : Prop :=
  framework.IndependentInterventionSetup ->
    framework.correlationTermVanishesAt
        framework.correlationTerm framework.selectedIntervention
          framework.independentInterventionRegime ∧
      framework.productOnlyTradeoffCalculatedAt
        framework.measurementError framework.observableDisturbance
          framework.commutatorBound framework.selectedApparatus
            framework.inputState framework.independentInterventionRegime ∧
        framework.independentInterventionProductLawUniversalAt
          framework.selectedDescription framework.independentInterventionRegime ∧
          framework.EquationTwoProductOnlyTradeoffFormulaAt

def EstablishedIndependentInterventionProductLaw
    (framework : Framework T) : Prop :=
  framework.IndependentInterventionSetup ∧
    framework.IndependentInterventionCalculation ∧
      framework.correlationTermVanishesAt
          framework.correlationTerm framework.selectedIntervention
            framework.independentInterventionRegime ∧
        framework.productOnlyTradeoffCalculatedAt
          framework.measurementError framework.observableDisturbance
            framework.commutatorBound framework.selectedApparatus
              framework.inputState framework.independentInterventionRegime ∧
          framework.independentInterventionProductLawUniversalAt
            framework.selectedDescription
              framework.independentInterventionRegime ∧
            framework.EquationTwoProductOnlyTradeoffFormulaAt

theorem independent_intervention_recovers_product_only_law
    (framework : Framework T)
    (setup : framework.IndependentInterventionSetup)
    (calculation : framework.IndependentInterventionCalculation) :
    framework.EstablishedIndependentInterventionProductLaw := by
  rcases calculation setup with
    ⟨correlation, product, universal, formula⟩
  exact
    ⟨setup, calculation, correlation, product, universal, formula⟩

/--
Independent intervention retains the recovered product-only equation (2).
-/
theorem independent_intervention_calculation_retains_equation_two
    (framework : Framework T)
    (setup : framework.IndependentInterventionSetup)
    (calculation : framework.IndependentInterventionCalculation) :
    framework.EquationTwoProductOnlyTradeoffFormulaAt := by
  rcases calculation setup with
    ⟨_correlation, _product, _universal, formula⟩
  exact formula

def BAEAmplifierLocalSetup (framework : Framework T) : Prop :=
  framework.baeInputOutputRelationsCalculatedAt
      framework.baeIntervention framework.baeApparatus framework.signalMode
        framework.probeMode framework.opticalGain
          framework.independentInterventionRegime ∧
    framework.baeProbeMeterSelectedAt
        framework.probePositionQuadrature framework.opticalGain
          framework.baeApparatus framework.baeIntervention
            framework.independentInterventionRegime ∧
      framework.probeModePreparedInVacuumAt
          framework.probeSystem framework.probeMode framework.probeState
            framework.independentInterventionRegime ∧
        framework.baeIndependentInterventionAt
          framework.baeIntervention framework.signalPositionQuadrature
            framework.signalConjugateQuadrature
              framework.independentInterventionRegime

def BAEAmplifierSetup (framework : Framework T) : Prop :=
  framework.EstablishedIndependentInterventionProductLaw ∧
    framework.BAEAmplifierLocalSetup

theorem independent_product_law_and_bae_local_setup_yield_bae_setup
    (framework : Framework T)
    (independent :
      framework.EstablishedIndependentInterventionProductLaw)
    (localSetup : framework.BAEAmplifierLocalSetup) :
    framework.BAEAmplifierSetup :=
  ⟨independent, localSetup⟩

def BAEAmplifierCalculation (framework : Framework T) : Prop :=
  framework.BAEAmplifierSetup ->
    framework.baeMeasuredObservableUndisturbedAt
        framework.baeMeasuredDisturbance framework.signalPositionQuadrature
          framework.baeApparatus framework.baeIntervention
            framework.independentInterventionRegime ∧
      framework.baeNoiseDisturbanceCalculatedAt
          framework.baeMeasurementError framework.baeConjugateDisturbance
            framework.signalPositionQuadrature
              framework.signalConjugateQuadrature framework.baeApparatus
                framework.baeIntervention framework.inputState
                  framework.independentInterventionRegime ∧
        framework.minimumProductBoundAttainedAt
          framework.baeMeasurementError framework.baeConjugateDisturbance
            framework.commutatorBound framework.baeApparatus
              framework.independentInterventionRegime

def EstablishedBAEProductBenchmark (framework : Framework T) : Prop :=
  framework.BAEAmplifierSetup ∧
    framework.BAEAmplifierCalculation ∧
      framework.baeMeasuredObservableUndisturbedAt
          framework.baeMeasuredDisturbance framework.signalPositionQuadrature
            framework.baeApparatus framework.baeIntervention
              framework.independentInterventionRegime ∧
        framework.baeNoiseDisturbanceCalculatedAt
            framework.baeMeasurementError framework.baeConjugateDisturbance
              framework.signalPositionQuadrature
                framework.signalConjugateQuadrature framework.baeApparatus
                  framework.baeIntervention framework.inputState
                    framework.independentInterventionRegime ∧
          framework.minimumProductBoundAttainedAt
            framework.baeMeasurementError framework.baeConjugateDisturbance
              framework.commutatorBound framework.baeApparatus
                framework.independentInterventionRegime

theorem bae_amplifier_attains_independent_intervention_product_bound
    (framework : Framework T)
    (setup : framework.BAEAmplifierSetup)
    (calculation : framework.BAEAmplifierCalculation) :
    framework.EstablishedBAEProductBenchmark := by
  rcases calculation setup with ⟨undisturbed, noiseDisturbance, product⟩
  exact ⟨setup, calculation, undisturbed, noiseDisturbance, product⟩

def NoiselessTransducerLocalSetup (framework : Framework T) : Prop :=
  framework.validity.validAt
      framework.selectedDescription framework.dependentInterventionRegime ∧
    framework.transducerInputOutputRelationsCalculatedAt
        framework.transducerIntervention framework.transducerApparatus
          framework.signalMode framework.probeMode
            framework.dependentInterventionRegime ∧
      framework.transducerProbeMeterSelectedAt
          framework.probePositionQuadrature framework.transducerApparatus
            framework.transducerIntervention
              framework.dependentInterventionRegime ∧
        framework.probeQuadratureNearlySharpAt
            framework.probeSystem framework.probePositionQuadrature
              framework.probeState framework.dependentInterventionRegime ∧
          framework.transducerDependentInterventionAt
              framework.transducerIntervention
                framework.signalPositionQuadrature
                  framework.signalConjugateQuadrature
                    framework.dependentInterventionRegime

def NoiselessTransducerSetup (framework : Framework T) : Prop :=
  framework.EstablishedGeneralizedTradeoff ∧
    framework.NoiselessTransducerLocalSetup

theorem generalized_tradeoff_and_transducer_local_setup_yield_transducer_setup
    (framework : Framework T)
    (generalized : framework.EstablishedGeneralizedTradeoff)
    (localSetup : framework.NoiselessTransducerLocalSetup) :
    framework.NoiselessTransducerSetup :=
  ⟨generalized, localSetup⟩

def NoiselessTransducerCalculation (framework : Framework T) : Prop :=
  framework.NoiselessTransducerSetup ->
    framework.transducerErrorZeroAt
        framework.transducerMeasurementError
          framework.signalPositionQuadrature framework.transducerApparatus
            framework.transducerIntervention
              framework.dependentInterventionRegime ∧
      framework.transducerMeasuredObservableNearlyUndisturbedAt
          framework.transducerMeasuredDisturbance
            framework.signalPositionQuadrature framework.transducerApparatus
              framework.transducerIntervention
              framework.dependentInterventionRegime ∧
        framework.conjugateErrorDisturbanceProductZeroAt
            framework.transducerMeasurementError
              framework.transducerConjugateDisturbance
              framework.signalPositionQuadrature
                framework.signalConjugateQuadrature
                  framework.transducerApparatus framework.transducerIntervention
                    framework.dependentInterventionRegime ∧
          framework.productOnlyBoundViolatedAt
              framework.transducerMeasurementError
                framework.transducerConjugateDisturbance
                  framework.commutatorBound framework.transducerApparatus
                    framework.transducerIntervention
                  framework.dependentInterventionRegime ∧
            framework.generalizedTradeoffRetainedAt
                framework.transducerMeasurementError
                  framework.transducerConjugateDisturbance
                  framework.measuredDispersion framework.disturbedDispersion
                    framework.commutatorBound framework.transducerApparatus
                      framework.transducerIntervention
                      framework.dependentInterventionRegime ∧
              ¬framework.linearInteractionGuaranteesProductOnlyLawAt
                framework.transducerIntervention
                  framework.dependentInterventionRegime

def EstablishedDependentInterventionViolation
    (framework : Framework T) : Prop :=
  framework.NoiselessTransducerSetup ∧
    framework.NoiselessTransducerCalculation ∧
      framework.transducerErrorZeroAt
          framework.transducerMeasurementError
            framework.signalPositionQuadrature framework.transducerApparatus
              framework.transducerIntervention
              framework.dependentInterventionRegime ∧
        framework.transducerMeasuredObservableNearlyUndisturbedAt
            framework.transducerMeasuredDisturbance
              framework.signalPositionQuadrature framework.transducerApparatus
                framework.transducerIntervention
                framework.dependentInterventionRegime ∧
          framework.conjugateErrorDisturbanceProductZeroAt
              framework.transducerMeasurementError
                framework.transducerConjugateDisturbance
                framework.signalPositionQuadrature
                  framework.signalConjugateQuadrature
                    framework.transducerApparatus
                      framework.transducerIntervention
                      framework.dependentInterventionRegime ∧
            framework.productOnlyBoundViolatedAt
                framework.transducerMeasurementError
                  framework.transducerConjugateDisturbance
                    framework.commutatorBound framework.transducerApparatus
                      framework.transducerIntervention
                    framework.dependentInterventionRegime ∧
              framework.generalizedTradeoffRetainedAt
                  framework.transducerMeasurementError
                    framework.transducerConjugateDisturbance
                    framework.measuredDispersion framework.disturbedDispersion
                      framework.commutatorBound framework.transducerApparatus
                        framework.transducerIntervention
                          framework.dependentInterventionRegime ∧
                ¬framework.linearInteractionGuaranteesProductOnlyLawAt
                  framework.transducerIntervention
                    framework.dependentInterventionRegime

theorem dependent_transducer_violates_product_law_not_generalized_tradeoff
    (framework : Framework T)
    (setup : framework.NoiselessTransducerSetup)
    (calculation : framework.NoiselessTransducerCalculation) :
    framework.EstablishedDependentInterventionViolation := by
  rcases calculation setup with
    ⟨zeroError, nearlyUndisturbed, zeroProduct, violation, generalized,
      notLinearity⟩
  exact
    ⟨setup, calculation, zeroError, nearlyUndisturbed, zeroProduct,
      violation, generalized, notLinearity⟩

def OpticalImplementationLocalSetup (framework : Framework T) : Prop :=
  framework.fiveStepOpticalSequenceSpecifiedAt
      framework.transducerIntervention framework.signalMode
        framework.probeMode framework.dependentInterventionRegime ∧
    framework.opticalParameterConstraintSelectedAt
        framework.squeezeParameter framework.rotationParameter
          framework.dependentInterventionRegime

def OpticalImplementationSetup (framework : Framework T) : Prop :=
  framework.EstablishedDependentInterventionViolation ∧
    framework.OpticalImplementationLocalSetup

theorem dependent_violation_and_optical_local_setup_yield_optical_setup
    (framework : Framework T)
    (violation : framework.EstablishedDependentInterventionViolation)
    (localSetup : framework.OpticalImplementationLocalSetup) :
    framework.OpticalImplementationSetup :=
  ⟨violation, localSetup⟩

def OpticalImplementationCalculation (framework : Framework T) : Prop :=
  framework.OpticalImplementationSetup ->
    framework.baeFactorsCalculatedAt
        framework.baeIntervention framework.conjugateBaeIntervention
          framework.squeezeParameter framework.rotationParameter
            framework.dependentInterventionRegime ∧
      framework.opticalCompositionRealizesTransducerAt
          framework.baeIntervention framework.conjugateBaeIntervention
            framework.transducerIntervention
              framework.dependentInterventionRegime ∧
        framework.homodyneReadoutImplementsSelectedMeasurementAt
            framework.transducerApparatus framework.transducerIntervention
              framework.probePositionQuadrature
                framework.dependentInterventionRegime ∧
          framework.experimentalImplementationProposedAt
              framework.transducerApparatus framework.transducerIntervention
                framework.dependentInterventionRegime ∧
            ¬framework.experimentalConfirmationCompletedAt
              framework.transducerApparatus framework.transducerIntervention
                framework.dependentInterventionRegime

def EstablishedOpticalImplementationProposal
    (framework : Framework T) : Prop :=
  framework.OpticalImplementationSetup ∧
    framework.OpticalImplementationCalculation ∧
      framework.baeFactorsCalculatedAt
          framework.baeIntervention framework.conjugateBaeIntervention
            framework.squeezeParameter framework.rotationParameter
              framework.dependentInterventionRegime ∧
        framework.opticalCompositionRealizesTransducerAt
            framework.baeIntervention framework.conjugateBaeIntervention
              framework.transducerIntervention
                framework.dependentInterventionRegime ∧
          framework.homodyneReadoutImplementsSelectedMeasurementAt
              framework.transducerApparatus framework.transducerIntervention
                framework.probePositionQuadrature
                  framework.dependentInterventionRegime ∧
            framework.experimentalImplementationProposedAt
                framework.transducerApparatus framework.transducerIntervention
                  framework.dependentInterventionRegime ∧
              ¬framework.experimentalConfirmationCompletedAt
                framework.transducerApparatus framework.transducerIntervention
                  framework.dependentInterventionRegime

theorem optical_sequence_establishes_implementation_proposal
    (framework : Framework T)
    (setup : framework.OpticalImplementationSetup)
    (calculation : framework.OpticalImplementationCalculation) :
    framework.EstablishedOpticalImplementationProposal := by
  rcases calculation setup with
    ⟨factors, composition, readout, proposal, notConfirmed⟩
  exact
    ⟨setup, calculation, factors, composition, readout, proposal,
      notConfirmed⟩

def CompleteScopedResult (framework : Framework T) : Prop :=
  framework.EstablishedUncertaintyFormulationDistinction ∧
    framework.EstablishedOperationalDefinitions ∧
      framework.EstablishedUniversalCorrelationTradeoff ∧
        framework.EstablishedIndependentInterventionProductLaw ∧
          framework.EstablishedGeneralizedTradeoff ∧
            framework.EstablishedBAEProductBenchmark ∧
              framework.EstablishedDependentInterventionViolation ∧
                framework.EstablishedOpticalImplementationProposal

theorem complete_paper_logic
    (framework : Framework T)
    (formulations : framework.EstablishedUncertaintyFormulationDistinction)
    (definitions : framework.EstablishedOperationalDefinitions)
    (universal : framework.EstablishedUniversalCorrelationTradeoff)
    (independent : framework.EstablishedIndependentInterventionProductLaw)
    (generalized : framework.EstablishedGeneralizedTradeoff)
    (bae : framework.EstablishedBAEProductBenchmark)
    (violation : framework.EstablishedDependentInterventionViolation)
    (implementation : framework.EstablishedOpticalImplementationProposal) :
    framework.CompleteScopedResult :=
  ⟨formulations, definitions, universal, independent, generalized, bae,
    violation, implementation⟩

/-! ## Shared operational error-disturbance adapter -/

def toOperationalErrorDisturbanceContext
    (framework : Framework T) :
    OperationalErrorDisturbanceContext
      T.Description T.System T.State T.Preparation T.Intervention T.Procedure
        T.Apparatus T.Observable T.Record T.Error T.Disturbance T.Bound
          T.Regime where
  selectedDescription := framework.selectedDescription
  selectedSystem := framework.objectSystem
  selectedPreparedState := framework.inputState
  selectedInteractionInputState := framework.compositeInputState
  selectedPostState := framework.compositeOutputState
  selectedPreparation := framework.selectedPreparation
  selectedIntervention := framework.selectedIntervention
  selectedProcedure := framework.selectedProcedure
  selectedApparatus := framework.selectedApparatus
  selectedMeasuredObservable := framework.measuredObservable
  selectedDisturbedObservable := framework.disturbedObservable
  selectedRecord := framework.selectedRecord
  selectedError := framework.measurementError
  selectedDisturbance := framework.observableDisturbance
  selectedBound := framework.commutatorBound
  selectedRegime := framework.quantumRegime
  validity := framework.validityContext
  preparesAt := framework.prepares
  preparationSuppliesInteractionInputAt :=
    fun preparation system preparedState interactionInputState regime =>
      preparation = framework.selectedPreparation ∧
        system = framework.objectSystem ∧
          preparedState = framework.inputState ∧
            interactionInputState = framework.compositeInputState ∧
              regime = framework.quantumRegime ∧
                framework.prepares
                  framework.selectedPreparation framework.objectSystem
                    framework.inputState framework.quantumRegime ∧
                  framework.objectProbeInitiallyProductAt
                    framework.objectSystem framework.probeSystem
                      framework.inputState framework.probeState
                        framework.compositeInputState framework.quantumRegime
  performsAt := framework.performs
  measuredObservableSelectedAt := fun observable system regime =>
    observable = framework.measuredObservable ∧
      system = framework.objectSystem ∧
        regime = framework.quantumRegime ∧
          framework.validity.validAt
            framework.selectedDescription framework.quantumRegime
  disturbedObservableSelectedAt := fun observable system regime =>
    observable = framework.disturbedObservable ∧
      system = framework.objectSystem ∧
        regime = framework.quantumRegime ∧
          framework.validity.validAt
            framework.selectedDescription framework.quantumRegime
  errorRepresentsOutputDeviationAt :=
    fun error observable procedure apparatus state regime =>
      error = framework.measurementError ∧
        observable = framework.measuredObservable ∧
          procedure = framework.selectedProcedure ∧
            apparatus = framework.selectedApparatus ∧
              state = framework.compositeInputState ∧
                regime = framework.quantumRegime ∧
                  framework.errorDefinedAsRmsOutputDeviationAt
                    framework.measurementError framework.probeMeter
                      framework.measuredObservable framework.compositeInputState
                        framework.quantumRegime
  disturbanceRepresentsObservableChangeAt :=
    fun disturbance observable intervention state regime =>
      disturbance = framework.observableDisturbance ∧
        observable = framework.disturbedObservable ∧
          intervention = framework.selectedIntervention ∧
            state = framework.compositeInputState ∧
              regime = framework.quantumRegime ∧
                framework.disturbanceDefinedAsRmsObservableChangeAt
                  framework.observableDisturbance framework.disturbedObservable
                    framework.selectedIntervention framework.compositeInputState
                      framework.quantumRegime
  operationalTradeoffCalculatedAt :=
    fun error disturbance bound procedure apparatus system state regime =>
      error = framework.measurementError ∧
        disturbance = framework.observableDisturbance ∧
          bound = framework.commutatorBound ∧
            procedure = framework.selectedProcedure ∧
              apparatus = framework.selectedApparatus ∧
                system = framework.objectSystem ∧
                  state = framework.compositeInputState ∧
                    regime = framework.quantumRegime ∧
                      (framework.universalCorrelationTradeoffCalculatedAt
                          framework.measurementError
                            framework.observableDisturbance
                              framework.correlationTerm
                                framework.commutatorBound
                                  framework.selectedApparatus
                                    framework.inputState
                                      framework.quantumRegime ∧
                        framework.EquationFourteenUniversalCorrelationTradeoffFormulaAt)
  operationalScopeRetainedAt :=
    fun procedure apparatus system regime =>
      procedure = framework.selectedProcedure ∧
        apparatus = framework.selectedApparatus ∧
          system = framework.objectSystem ∧
            regime = framework.quantumRegime ∧
              framework.generalizedTradeoffUniversalAt
                  framework.selectedDescription framework.quantumRegime ∧
                ¬framework.jointMeasurementReductionUniversallyValidAt
                  framework.selectedApparatus framework.combinedJointApparatus
                    framework.quantumRegime
  identifiedWithPreparedStateDispersionAt :=
    fun error disturbance state regime =>
      error = framework.measurementError ∧
        disturbance = framework.observableDisturbance ∧
          state = framework.inputState ∧
            regime = framework.quantumRegime ∧
              framework.stateDispersionDirectlyConstrainsDeviceAccuracyAt
                framework.inputState framework.selectedApparatus
                  framework.quantumRegime

def sharedOperationalErrorDisturbanceModel
    (framework : Framework T) :
    OperationalErrorDisturbanceModel
      T.Description T.System T.State T.Preparation T.Intervention T.Procedure
        T.Apparatus T.Observable T.Record T.Error T.Disturbance T.Bound
          T.Regime :=
  framework.toOperationalErrorDisturbanceContext.selectedModel

theorem operational_error_disturbance_model_retains_paper_semantics
    (framework : Framework T) :
    framework.toOperationalErrorDisturbanceContext
      |>.SelectedOperationalErrorDisturbanceSemanticsAt
        framework.sharedOperationalErrorDisturbanceModel :=
  rfl

/--
Ozawa's prepared object state enters the measurement interaction only through
the explicitly selected object-probe product input.  The shared route must
retain this embedding rather than treating the prepared and composite states
as unrelated labels.
-/
theorem product_preparation_supplies_composite_measurement_input
    (framework : Framework T)
    (setup : framework.GeneralMeasurementModelSetup) :
    framework.toOperationalErrorDisturbanceContext
      |>.preparationSuppliesInteractionInputAt
        framework.selectedPreparation framework.objectSystem
          framework.inputState framework.compositeInputState
            framework.quantumRegime := by
  rcases setup with
    ⟨_valid, prepared, _performed, productInput, _unitary, _meterRead,
      _bornRule⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, prepared, productInput⟩

def toOperationalErrorDisturbanceInterpretation
    (framework : Framework T) :
    OperationalErrorDisturbanceInterpretation
      OzawaTheory OzawaWorld T.Description T.System T.State T.Preparation
        T.Intervention T.Procedure T.Apparatus T.Observable T.Record T.Error
          T.Disturbance T.Bound T.Regime where
  theoryUsesOperationalErrorDisturbanceModel := fun theory model =>
    framework.theoryUsesSharedOperationalErrorDisturbanceModelAt theory model
  operationalErrorDisturbanceModelRepresentsWorld := fun model world =>
    framework.sharedOperationalErrorDisturbanceModelRepresentsWorldAt
      model world
  theoryClaim := fun theory model claim =>
    framework.theoryAcceptsSharedOperationalErrorDisturbanceClaimAt
      theory model claim
  physicalClaim := fun world model claim =>
    framework.worldRealizesSharedOperationalErrorDisturbanceClaimAt
      world model claim

/--
The exact paper-local inputs that constitute Ozawa's source derivation. The
proposition contains the general system-probe setup, rms definitions,
commutator/correlation calculation, generalized bound, and formulation
separation, but no shared established-result wrapper.
-/
def OzawaOperationalTradeoffDerivationObtains
    (framework : Framework T) : OzawaOperationalTradeoffDerivation -> Prop
  | .systemProbeRmsDefinitionsCommutatorCorrelationAndFormulationSeparation =>
      framework.GeneralMeasurementModelSetup ∧
        framework.OperationalDefinitionsCalculation ∧
          framework.UniversalCorrelationTradeoffLocalSetup ∧
            framework.UniversalCorrelationTradeoffCalculation ∧
              framework.GeneralizedTradeoffLocalSetup ∧
                framework.GeneralizedTradeoffCalculation ∧
                  framework.UncertaintyFormulationSetup ∧
                    framework.SequentialJointMeasurementAssessment

theorem universal_measurement_results_make_shared_operational_route_applicable
    (framework : Framework T)
    (definitions : framework.EstablishedOperationalDefinitions)
    (universal : framework.EstablishedUniversalCorrelationTradeoff)
    (generalized : framework.EstablishedGeneralizedTradeoff)
    (formulations : framework.EstablishedUncertaintyFormulationDistinction) :
    framework.toOperationalErrorDisturbanceContext
      |>.OperationalErrorDisturbanceRouteApplicableAt
        framework.sharedOperationalErrorDisturbanceModel := by
  have inputBridge :=
    framework.product_preparation_supplies_composite_measurement_input
      definitions.1
  rcases definitions with
    ⟨measurementSetup, definitionsCalculation, errorDefinition,
      zeroErrorIffPrecise, disturbanceDefinition,
      zeroDisturbanceIffUnchanged⟩
  rcases measurementSetup with
    ⟨valid, prepared, performed, productInput, unitary, meterRead, bornRule⟩
  rcases universal with
    ⟨universalSetup, universalCalculation, commutatorIdentity, triangle,
      operatorDispersion, universalTradeoff, universalFormula⟩
  rcases generalized with
    ⟨generalizedSetup, generalizedCalculation, crossTerms,
      generalizedTradeoff, universalScope, _generalizedFormula⟩
  rcases formulations with
    ⟨formulationSetup, sequentialAssessment, combined, noiselessFollowup,
      firstNoiseEquality, secondNoiseEquality, conditionalProduct,
      notGuaranteed, notReduction, notDeviceAccuracy⟩
  apply framework.toOperationalErrorDisturbanceContext
    |>.setup_calculation_and_scope_make_route_applicable
  · exact framework.operational_error_disturbance_model_retains_paper_semantics
  · exact
      ⟨valid, prepared, inputBridge, performed,
        ⟨rfl, rfl, rfl, valid⟩,
        ⟨rfl, rfl, rfl, valid⟩⟩
  · intro _
    exact
      ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, errorDefinition⟩,
          ⟨rfl, rfl, rfl, rfl, rfl, disturbanceDefinition⟩⟩,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          ⟨universalTradeoff, universalFormula⟩⟩⟩
  · intro _
    refine
      ⟨⟨rfl, rfl, rfl, rfl, universalScope, notReduction⟩, ?_⟩
    intro identified
    exact notDeviceAccuracy identified.2.2.2.2

/--
Ozawa's source-ordered system-probe and operator inputs make the shared route
applicable without accepting a shared established or nonvacuous endpoint.
-/
theorem system_probe_source_inputs_make_shared_operational_route_applicable
    (framework : Framework T)
    (measurementSetup : framework.GeneralMeasurementModelSetup)
    (definitionsCalculation : framework.OperationalDefinitionsCalculation)
    (universalLocalSetup : framework.UniversalCorrelationTradeoffLocalSetup)
    (universalCalculation : framework.UniversalCorrelationTradeoffCalculation)
    (generalizedLocalSetup : framework.GeneralizedTradeoffLocalSetup)
    (generalizedCalculation : framework.GeneralizedTradeoffCalculation)
    (formulationSetup : framework.UncertaintyFormulationSetup)
    (sequentialAssessment : framework.SequentialJointMeasurementAssessment) :
    framework.toOperationalErrorDisturbanceContext
      |>.OperationalErrorDisturbanceRouteApplicableAt
        framework.sharedOperationalErrorDisturbanceModel := by
  have definitions :=
    framework.system_probe_model_establishes_operational_definitions
      measurementSetup definitionsCalculation
  have universal :=
    framework.commutator_identity_establishes_universal_correlation_tradeoff
      ⟨definitions, universalLocalSetup⟩ universalCalculation
  have generalized :=
    framework.cross_term_bounds_establish_generalized_tradeoff
      ⟨universal, generalizedLocalSetup⟩ generalizedCalculation
  have formulations :=
    framework.sequential_joint_measurement_analysis_separates_three_formulations
      formulationSetup sequentialAssessment
  exact
    framework.universal_measurement_results_make_shared_operational_route_applicable
      definitions universal generalized formulations

/--
The object-probe input bridge, rms error/disturbance definitions, universal
tradeoff, and explicit separation from preparation dispersion directly realize
the shared structural explanation.

Primary-source anchors: original arXiv v1 pp. 1-3, especially equations
(7)-(8) and (14)-(15).
-/
theorem universal_measurement_route_realizes_structural_operational_tradeoff_explanation
    (framework : Framework T)
    (definitions : framework.EstablishedOperationalDefinitions)
    (universal : framework.EstablishedUniversalCorrelationTradeoff)
    (generalized : framework.EstablishedGeneralizedTradeoff)
    (formulations : framework.EstablishedUncertaintyFormulationDistinction) :
    framework.toOperationalErrorDisturbanceContext
      |>.RouteStructuralOperationalTradeoffExplanationAt
        framework.sharedOperationalErrorDisturbanceModel :=
  framework.toOperationalErrorDisturbanceContext
    |>.applicable_route_realizes_structural_operational_tradeoff_explanation
      (framework
        |>.universal_measurement_results_make_shared_operational_route_applicable
          definitions universal generalized formulations)

/--
The raw source stages realize the ordinary structural explanation without
using any packaged Ozawa result as a theorem premise.
-/
theorem system_probe_source_inputs_realize_structural_operational_tradeoff_explanation
    (framework : Framework T)
    (measurementSetup : framework.GeneralMeasurementModelSetup)
    (definitionsCalculation : framework.OperationalDefinitionsCalculation)
    (universalLocalSetup : framework.UniversalCorrelationTradeoffLocalSetup)
    (universalCalculation : framework.UniversalCorrelationTradeoffCalculation)
    (generalizedLocalSetup : framework.GeneralizedTradeoffLocalSetup)
    (generalizedCalculation : framework.GeneralizedTradeoffCalculation)
    (formulationSetup : framework.UncertaintyFormulationSetup)
    (sequentialAssessment : framework.SequentialJointMeasurementAssessment) :
    framework.toOperationalErrorDisturbanceContext
      |>.RouteStructuralOperationalTradeoffExplanationAt
        framework.sharedOperationalErrorDisturbanceModel :=
  framework.toOperationalErrorDisturbanceContext
    |>.applicable_route_realizes_structural_operational_tradeoff_explanation
      (framework.system_probe_source_inputs_make_shared_operational_route_applicable
        measurementSetup definitionsCalculation universalLocalSetup
          universalCalculation generalizedLocalSetup generalizedCalculation
            formulationSetup sequentialAssessment)

/--
Ozawa's system-probe rms and commutator/correlation route realizes a
source-sensitive explanation without identifying it with Heisenberg's
corrected gamma-microscope derivation.

Primary-source anchors: original arXiv v1 pp. 1-3, especially equations
(7)-(8), (11)-(12), and (14)-(15).
-/
theorem
    system_probe_source_inputs_realize_source_structural_operational_tradeoff_explanation
    (framework : Framework T)
    (measurementSetup : framework.GeneralMeasurementModelSetup)
    (definitionsCalculation : framework.OperationalDefinitionsCalculation)
    (universalLocalSetup : framework.UniversalCorrelationTradeoffLocalSetup)
    (universalCalculation : framework.UniversalCorrelationTradeoffCalculation)
    (generalizedLocalSetup : framework.GeneralizedTradeoffLocalSetup)
    (generalizedCalculation : framework.GeneralizedTradeoffCalculation)
    (formulationSetup : framework.UncertaintyFormulationSetup)
    (sequentialAssessment : framework.SequentialJointMeasurementAssessment) :
    framework.toOperationalErrorDisturbanceContext
      |>.SourceStructuralOperationalTradeoffExplanationAt
        framework.sharedOperationalErrorDisturbanceModel
          .systemProbeRmsDefinitionsCommutatorCorrelationAndFormulationSeparation
            framework.OzawaOperationalTradeoffDerivationObtains := by
  have route :=
    framework.system_probe_source_inputs_make_shared_operational_route_applicable
      measurementSetup definitionsCalculation universalLocalSetup
        universalCalculation generalizedLocalSetup generalizedCalculation
          formulationSetup sequentialAssessment
  exact
    framework.toOperationalErrorDisturbanceContext
      |>.source_derivation_and_applicable_route_realize_structural_operational_tradeoff_explanation
        .systemProbeRmsDefinitionsCommutatorCorrelationAndFormulationSeparation
          framework.OzawaOperationalTradeoffDerivationObtains
            ⟨measurementSetup, definitionsCalculation, universalLocalSetup,
              universalCalculation, generalizedLocalSetup,
              generalizedCalculation, formulationSetup,
              sequentialAssessment⟩ route

theorem universal_measurement_results_realize_shared_operational_tradeoff
    (framework : Framework T)
    (definitions : framework.EstablishedOperationalDefinitions)
    (universal : framework.EstablishedUniversalCorrelationTradeoff)
    (generalized : framework.EstablishedGeneralizedTradeoff)
    (formulations : framework.EstablishedUncertaintyFormulationDistinction) :
    framework.toOperationalErrorDisturbanceContext
      |>.EstablishedOperationalErrorDisturbanceAt
        framework.sharedOperationalErrorDisturbanceModel :=
  framework.toOperationalErrorDisturbanceContext
    |>.applicable_route_establishes_operational_error_disturbance
      (framework
        |>.universal_measurement_results_make_shared_operational_route_applicable
          definitions universal generalized formulations)

/--
Ozawa's original arXiv v1 pp. 1-3 separate Robertson preparation dispersion
from device accuracy, define rms output-deviation error and observable-change
disturbance in equations (7)-(8), and derive the universal and generalized
tradeoffs in equations (14)-(15).  Thus the selected system-probe experiment
realizes every physical relation in the shared apparatus-level proposition.
-/
theorem universal_measurement_results_realize_nonvacuous_shared_operational_route
    (framework : Framework T)
    (definitions : framework.EstablishedOperationalDefinitions)
    (universal : framework.EstablishedUniversalCorrelationTradeoff)
    (generalized : framework.EstablishedGeneralizedTradeoff)
    (formulations : framework.EstablishedUncertaintyFormulationDistinction) :
    framework.sharedOperationalErrorDisturbanceModel
      |>.NonvacuousOperationalErrorDisturbanceAt :=
  framework.toOperationalErrorDisturbanceContext
    |>.established_result_exhibits_nonvacuous_operational_route
      (framework
        |>.universal_measurement_results_realize_shared_operational_tradeoff
          definitions universal generalized formulations)

theorem operational_model_inputs_establish_theory_model_grounding
    (framework : Framework T)
    (setup : framework.GeneralMeasurementModelSetup)
    (theoryUse :
      framework.theoryUsesSharedOperationalErrorDisturbanceModelAt
        .indirectQuantumMeasurementTheory
          framework.sharedOperationalErrorDisturbanceModel)
    (worldRepresentation :
      framework.sharedOperationalErrorDisturbanceModelRepresentsWorldAt
        framework.sharedOperationalErrorDisturbanceModel
          .selectedSystemProbeExperiment)
    (theoryTransfer :
      ∀ claim,
        (framework.toOperationalErrorDisturbanceContext
          |>.SharedClaimHoldsAt
            framework.sharedOperationalErrorDisturbanceModel claim) ->
          framework.theoryAcceptsSharedOperationalErrorDisturbanceClaimAt
            .indirectQuantumMeasurementTheory
              framework.sharedOperationalErrorDisturbanceModel claim)
    (worldTransfer :
      ∀ claim,
        (framework.toOperationalErrorDisturbanceContext
          |>.SharedClaimHoldsAt
            framework.sharedOperationalErrorDisturbanceModel claim) ->
          framework.worldRealizesSharedOperationalErrorDisturbanceClaimAt
            .selectedSystemProbeExperiment
              framework.sharedOperationalErrorDisturbanceModel claim) :
    framework.toOperationalErrorDisturbanceContext
      |>.TheoryModelGroundingAt
        framework.toOperationalErrorDisturbanceInterpretation
          .indirectQuantumMeasurementTheory .selectedSystemProbeExperiment
            framework.sharedOperationalErrorDisturbanceModel := by
  have inputBridge :=
    framework.product_preparation_supplies_composite_measurement_input setup
  rcases setup with
    ⟨valid, prepared, performed, _productInput, _unitary, _meterRead,
      _bornRule⟩
  apply framework.toOperationalErrorDisturbanceContext
    |>.theory_model_inputs_establish_grounding
      framework.toOperationalErrorDisturbanceInterpretation
  · exact framework.operational_error_disturbance_model_retains_paper_semantics
  · exact
      ⟨valid, prepared, inputBridge, performed,
        ⟨rfl, rfl, rfl, valid⟩,
        ⟨rfl, rfl, rfl, valid⟩⟩
  · exact theoryUse
  · exact worldRepresentation
  · exact theoryTransfer
  · exact worldTransfer

theorem paper_routes_establish_grounded_operational_error_disturbance
    (framework : Framework T)
    (definitions : framework.EstablishedOperationalDefinitions)
    (universal : framework.EstablishedUniversalCorrelationTradeoff)
    (generalized : framework.EstablishedGeneralizedTradeoff)
    (formulations : framework.EstablishedUncertaintyFormulationDistinction)
    (theoryUse :
      framework.theoryUsesSharedOperationalErrorDisturbanceModelAt
        .indirectQuantumMeasurementTheory
          framework.sharedOperationalErrorDisturbanceModel)
    (worldRepresentation :
      framework.sharedOperationalErrorDisturbanceModelRepresentsWorldAt
        framework.sharedOperationalErrorDisturbanceModel
          .selectedSystemProbeExperiment)
    (theoryTransfer :
      ∀ claim,
        (framework.toOperationalErrorDisturbanceContext
          |>.SharedClaimHoldsAt
            framework.sharedOperationalErrorDisturbanceModel claim) ->
          framework.theoryAcceptsSharedOperationalErrorDisturbanceClaimAt
            .indirectQuantumMeasurementTheory
              framework.sharedOperationalErrorDisturbanceModel claim)
    (worldTransfer :
      ∀ claim,
        (framework.toOperationalErrorDisturbanceContext
          |>.SharedClaimHoldsAt
            framework.sharedOperationalErrorDisturbanceModel claim) ->
          framework.worldRealizesSharedOperationalErrorDisturbanceClaimAt
            .selectedSystemProbeExperiment
              framework.sharedOperationalErrorDisturbanceModel claim) :
    framework.toOperationalErrorDisturbanceContext
      |>.TheoryModelGroundedOperationalErrorDisturbanceAt
        framework.toOperationalErrorDisturbanceInterpretation
          .indirectQuantumMeasurementTheory .selectedSystemProbeExperiment
            framework.sharedOperationalErrorDisturbanceModel := by
  apply framework.toOperationalErrorDisturbanceContext
    |>.established_result_and_grounding_establish_grounded_result
      framework.toOperationalErrorDisturbanceInterpretation
  · exact framework
      |>.universal_measurement_results_realize_shared_operational_tradeoff
        definitions universal generalized formulations
  · exact framework.operational_model_inputs_establish_theory_model_grounding
      definitions.1 theoryUse worldRepresentation theoryTransfer worldTransfer

theorem grounded_operational_route_transfers_every_shared_claim
    (framework : Framework T)
    (grounded :
      framework.toOperationalErrorDisturbanceContext
        |>.TheoryModelGroundedOperationalErrorDisturbanceAt
          framework.toOperationalErrorDisturbanceInterpretation
            .indirectQuantumMeasurementTheory .selectedSystemProbeExperiment
              framework.sharedOperationalErrorDisturbanceModel) :
    ∀ claim,
      (framework.toOperationalErrorDisturbanceContext
        |>.toTheoryModelContext
          framework.toOperationalErrorDisturbanceInterpretation).theoryEntails
            (OperationalErrorDisturbanceContext.measurementTheoryAt
              OzawaTheory.indirectQuantumMeasurementTheory
                framework.sharedOperationalErrorDisturbanceModel)
            claim () ∧
        (framework.toOperationalErrorDisturbanceContext
          |>.toTheoryModelContext
            framework.toOperationalErrorDisturbanceInterpretation).trueIn
              (OperationalErrorDisturbanceContext.measurementWorldAt
                OzawaWorld.selectedSystemProbeExperiment
                  framework.sharedOperationalErrorDisturbanceModel)
              claim () :=
  framework.toOperationalErrorDisturbanceContext
    |>.grounded_result_transfers_all_claims_to_theory_and_world
      framework.toOperationalErrorDisturbanceInterpretation grounded

namespace Countermodels

structure PreparationDeviceReadout where
  measuredDispersionValue : Real
  disturbedDispersionValue : Real
  deviceErrorValue : Real
  deviceDisturbanceValue : Real
  commutatorHalfBoundValue : Real

def PreparationDeviceReadout.PreparedStateDispersionRelation
    (readout : PreparationDeviceReadout) : Prop :=
  0 ≤ readout.measuredDispersionValue ∧
    0 ≤ readout.disturbedDispersionValue ∧
      0 < readout.commutatorHalfBoundValue ∧
        readout.commutatorHalfBoundValue ≤
          readout.measuredDispersionValue * readout.disturbedDispersionValue

def PreparationDeviceReadout.DeviceProductTradeoff
    (readout : PreparationDeviceReadout) : Prop :=
  0 ≤ readout.deviceErrorValue ∧
    0 ≤ readout.deviceDisturbanceValue ∧
      readout.commutatorHalfBoundValue ≤
        readout.deviceErrorValue * readout.deviceDisturbanceValue

def preparedDispersionWithoutDeviceTradeoff : PreparationDeviceReadout where
  measuredDispersionValue := 1
  disturbedDispersionValue := 1
  deviceErrorValue := 0
  deviceDisturbanceValue := 0
  commutatorHalfBoundValue := 1

theorem prepared_state_dispersion_does_not_supply_device_error_tradeoff :
    preparedDispersionWithoutDeviceTradeoff.PreparedStateDispersionRelation ∧
      ¬preparedDispersionWithoutDeviceTradeoff.DeviceProductTradeoff := by
  norm_num [PreparationDeviceReadout.PreparedStateDispersionRelation,
    PreparationDeviceReadout.DeviceProductTradeoff,
    preparedDispersionWithoutDeviceTradeoff]

structure SequentialMeasurementReadout where
  followupNoiseValue : Real
  measuredOutputBiasValue : Real
  disturbedOutputBiasValue : Real

def SequentialMeasurementReadout.NoiselessFollowup
    (readout : SequentialMeasurementReadout) : Prop :=
  readout.followupNoiseValue = 0

def SequentialMeasurementReadout.JointlyUnbiased
    (readout : SequentialMeasurementReadout) : Prop :=
  readout.measuredOutputBiasValue = 0 ∧
    readout.disturbedOutputBiasValue = 0

def noiselessButBiasedJointMeasurement : SequentialMeasurementReadout where
  followupNoiseValue := 0
  measuredOutputBiasValue := 1
  disturbedOutputBiasValue := 0

theorem noiseless_followup_does_not_force_joint_unbiasedness :
    noiselessButBiasedJointMeasurement.NoiselessFollowup ∧
      ¬noiselessButBiasedJointMeasurement.JointlyUnbiased := by
  norm_num [SequentialMeasurementReadout.NoiselessFollowup,
    SequentialMeasurementReadout.JointlyUnbiased,
    noiselessButBiasedJointMeasurement]

def generalizedButNotProductTradeoff : TradeoffFormulaReadout where
  error := 0
  disturbance := 1
  measuredDispersion := 1
  disturbedDispersion := 0
  commutatorHalfBound := 1
  correlationMagnitude := 2

theorem product_only_violation_does_not_refute_generalized_tradeoff :
    ¬generalizedButNotProductTradeoff.EquationTwoProductOnlyTradeoffAt ∧
      generalizedButNotProductTradeoff.EquationFourteenUniversalCorrelationTradeoffAt ∧
        generalizedButNotProductTradeoff.EquationFifteenGeneralizedTradeoffAt := by
  norm_num [TradeoffFormulaReadout.RmsAndMagnitudeDomainAt,
    TradeoffFormulaReadout.EquationTwoProductOnlyTradeoffAt,
    TradeoffFormulaReadout.EquationFourteenUniversalCorrelationTradeoffAt,
    TradeoffFormulaReadout.EquationFifteenGeneralizedTradeoffAt,
    generalizedButNotProductTradeoff]

structure LinearInterventionReadout where
  linearityResidualValue : Real
  objectNoiseCouplingValue : Real
  objectDisturbanceCouplingValue : Real

def LinearInterventionReadout.LinearInteraction
    (readout : LinearInterventionReadout) : Prop :=
  readout.linearityResidualValue = 0

def LinearInterventionReadout.IndependentIntervention
    (readout : LinearInterventionReadout) : Prop :=
  readout.objectNoiseCouplingValue = 0 ∧
    readout.objectDisturbanceCouplingValue = 0

def linearButObjectDependentIntervention : LinearInterventionReadout where
  linearityResidualValue := 0
  objectNoiseCouplingValue := 0
  objectDisturbanceCouplingValue := 1

theorem linear_interaction_does_not_force_independent_intervention :
    linearButObjectDependentIntervention.LinearInteraction ∧
      ¬linearButObjectDependentIntervention.IndependentIntervention := by
  norm_num [LinearInterventionReadout.LinearInteraction,
    LinearInterventionReadout.IndependentIntervention,
    linearButObjectDependentIntervention]

structure OpticalImplementationReadout where
  requiredProcessCount : Nat
  specifiedProcessCount : Nat
  homodyneReadoutResidualValue : Real
  completedExperimentalTrialCount : Nat

def OpticalImplementationReadout.ImplementationProposed
    (readout : OpticalImplementationReadout) : Prop :=
  0 < readout.requiredProcessCount ∧
    readout.specifiedProcessCount = readout.requiredProcessCount ∧
      readout.homodyneReadoutResidualValue = 0

def OpticalImplementationReadout.ExperimentallyConfirmed
    (readout : OpticalImplementationReadout) : Prop :=
  0 < readout.completedExperimentalTrialCount

def fiveStepProposalWithoutConfirmation : OpticalImplementationReadout where
  requiredProcessCount := 5
  specifiedProcessCount := 5
  homodyneReadoutResidualValue := 0
  completedExperimentalTrialCount := 0

theorem implementation_proposal_does_not_supply_experimental_confirmation :
    fiveStepProposalWithoutConfirmation.ImplementationProposed ∧
      ¬fiveStepProposalWithoutConfirmation.ExperimentallyConfirmed := by
  norm_num [OpticalImplementationReadout.ImplementationProposed,
    OpticalImplementationReadout.ExperimentallyConfirmed,
    fiveStepProposalWithoutConfirmation]

end Countermodels

end Framework

end PhysicsLogic.Papers.Ozawa2003
