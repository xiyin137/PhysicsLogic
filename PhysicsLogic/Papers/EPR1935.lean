import PhysicsLogic.Framework.RemoteCorrelationPrediction
import PhysicsLogic.Paradigm.QuantumCompletenessDispute
import PhysicsLogic.Paradigm.QuantumNonseparability
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-!
# Formal Logic of Einstein-Podolsky-Rosen 1935

This module parses *Can Quantum-Mechanical Description of Physical Reality Be
Considered Complete?* The paper's equations (7)-(18) are retained as a
value-level conditional-wavefunction package: two basis expansions of one
joint state, the momentum and position branches, their selected eigenvalue
shifts, and the noncommutator. Their series, continuum-integral, and
distributional evaluations remain explicit proposition-valued calculation
hypotheses. The distributional position branch is additionally characterized
by its action on test functions: the Dirac delta evaluates at its center, the
conditional state carries the printed factor of Planck's constant, and the
joint continuum state has a nonzero distributional pairing. The ideal state
is not square-normalizable, and the paper supplies no finite-resolution
regularization. Lean checks the route from separated correlated systems,
certainty, and non-disturbance through the stated reality criterion to
procedure-relative reality attributions, through the paper's assertion that
both alternatives concern one remote reality, and finally through the
completeness requirement to incompleteness of the wave-function description.

The opening assessment keeps empirical correctness as agreement between
theoretical conclusions and experience, requires correctness and completeness
for satisfactory theoretical concepts, and records that the paper selects the
completeness question. This paper-local correctness relation is not identified
with a generic converse of completeness.

The paper's criterion is represented as sufficient, not necessary. The final
claim that a more complete theory is possible remains an author expectation,
not a constructed theory. Descriptive completeness is nonvacuous: its
universal representation clause is applied only together with an admissible
reality element, concretely supplied by the paper's separated-system route.
The independent p. 778 alternative is not imported as a conclusion: the
single-system calculation supplies only joint nonrepresentation, and Lean
uses completeness to derive the disjunction.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.EPR1935

open PhysicsLogic.Framework
open PhysicsLogic.Philosophy.DescriptiveCompleteness
open PhysicsLogic.Paradigm.QuantumCompletenessDispute
open PhysicsLogic.Paradigm.QuantumNonseparability

universe
  uDescription uSystem uQuantity uProcedure uState uValue uRegime

structure EPRTypes where
  Description : Type uDescription
  System : Type uSystem
  Quantity : Type uQuantity
  Procedure : Type uProcedure
  State : Type uState
  Value : Type uValue
  Regime : Type uRegime

inductive RemoteQuantityChoice where
  | first
  | second
deriving DecidableEq, Repr

/-- Typed token for EPR's two-quantity remote-prediction derivation. -/
inductive EPRRemoteCorrelationDerivation where
  | conditionalStatesPositionMomentumAndSeparation
deriving DecidableEq, Repr

/--
Value-level readout of the displayed pp. 779-780 wave-function chain.  The
series and continuum-integral operators are imported mathematical operations:
this layer retains which functions occur in EPR's equations, without proving
their analytic evaluation.
-/
structure ConditionalWavefunctionFormulaReadout (State : Type uState) where
  momentumConditionalState : State
  positionConditionalState : State
  selectedMomentumParameter : Real
  selectedPositionParameter : Real
  positionOffsetValue : Real
  planckConstantValue : Real
  jointWavefunctionValueAt : Real -> Real -> Complex
  firstBasisValueAt : Nat -> Real -> Complex
  firstCoefficientValueAt : Nat -> Real -> Complex
  secondBasisValueAt : Nat -> Real -> Complex
  secondCoefficientValueAt : Nat -> Real -> Complex
  seriesValue : (Nat -> Complex) -> Complex
  continuumIntegralValue : (Real -> Complex) -> Complex
  momentumBasisValueAt : Real -> Real -> Complex
  momentumConditionalValueAt : Real -> Real -> Complex
  momentumEigenvalueValueAt : Real -> Real
  positionBasisValueAt : Real -> Real -> Complex
  positionConditionalValueAt : Real -> Real -> Complex
  positionEigenvalueValueAt : Real -> Real
  diracDeltaValueAt : Real -> Complex
  commutatorValue : Complex
  diracDeltaDistributionActionAt : Real -> (Real -> Complex) -> Complex
  positionBasisDistributionActionAt : Real -> (Real -> Complex) -> Complex
  positionConditionalDistributionActionAt :
    Real -> (Real -> Complex) -> Complex
  jointContinuumDistributionActionAt :
    (Real -> Real -> Complex) -> Complex
  selectedJointDistributionTestFunction : Real -> Real -> Complex
  distributionalContinuumStateUsed : Bool
  idealContinuumStateSquareNormalizable : Bool
  finiteResolutionRegularizationSupplied : Bool

namespace ConditionalWavefunctionFormulaReadout

variable {State : Type uState}

noncomputable def phaseScale
    (readout : ConditionalWavefunctionFormulaReadout State) : Complex :=
  (((2 * Real.pi : Real) : Complex) * Complex.I) /
    (readout.planckConstantValue : Complex)

def FormulaDomainAt
    (readout : ConditionalWavefunctionFormulaReadout State) : Prop :=
  0 < readout.planckConstantValue

def EquationSevenFirstBasisExpansionAt
    (readout : ConditionalWavefunctionFormulaReadout State) : Prop :=
  forall x1 x2,
    readout.jointWavefunctionValueAt x1 x2 =
      readout.seriesValue (fun n =>
        readout.firstCoefficientValueAt (n + 1) x2 *
          readout.firstBasisValueAt (n + 1) x1)

def EquationEightSecondBasisExpansionAt
    (readout : ConditionalWavefunctionFormulaReadout State) : Prop :=
  forall x1 x2,
    readout.jointWavefunctionValueAt x1 x2 =
      readout.seriesValue (fun n =>
        readout.secondCoefficientValueAt (n + 1) x2 *
          readout.secondBasisValueAt (n + 1) x1)

def EquationNineCorrelatedContinuumStateAt
    (readout : ConditionalWavefunctionFormulaReadout State) : Prop :=
  forall x1 x2,
    readout.jointWavefunctionValueAt x1 x2 =
      readout.continuumIntegralValue (fun p =>
        Complex.exp
          (readout.phaseScale *
            (((x1 - x2 + readout.positionOffsetValue) * p : Real) :
              Complex)))

def EquationTenMomentumBasisAt
    (readout : ConditionalWavefunctionFormulaReadout State) : Prop :=
  forall p x1,
    readout.momentumBasisValueAt p x1 =
      Complex.exp
        (readout.phaseScale * (((p * x1 : Real) : Complex)))

def EquationElevenMomentumExpansionAt
    (readout : ConditionalWavefunctionFormulaReadout State) : Prop :=
  forall x1 x2,
    readout.jointWavefunctionValueAt x1 x2 =
      readout.continuumIntegralValue (fun p =>
        readout.momentumConditionalValueAt p x2 *
          readout.momentumBasisValueAt p x1)

def EquationTwelveRemoteMomentumWavefunctionAt
    (readout : ConditionalWavefunctionFormulaReadout State) : Prop :=
  forall p x2,
    readout.momentumConditionalValueAt p x2 =
      Complex.exp
        (-(readout.phaseScale *
          ((((x2 - readout.positionOffsetValue) * p : Real) : Complex))))

def EquationThirteenRemoteMomentumEigenvalueAt
    (readout : ConditionalWavefunctionFormulaReadout State) : Prop :=
  forall p, readout.momentumEigenvalueValueAt p = -p

def EquationFourteenPositionBasisAt
    (readout : ConditionalWavefunctionFormulaReadout State) : Prop :=
  forall x x1,
    readout.positionBasisValueAt x x1 =
      readout.diracDeltaValueAt (x1 - x)

def EquationFifteenPositionExpansionAt
    (readout : ConditionalWavefunctionFormulaReadout State) : Prop :=
  forall x1 x2,
    readout.jointWavefunctionValueAt x1 x2 =
      readout.continuumIntegralValue (fun x =>
        readout.positionConditionalValueAt x x2 *
          readout.positionBasisValueAt x x1)

def EquationSixteenRemotePositionWavefunctionAt
    (readout : ConditionalWavefunctionFormulaReadout State) : Prop :=
  forall x x2,
    readout.positionConditionalValueAt x x2 =
      (readout.planckConstantValue : Complex) *
        readout.diracDeltaValueAt
          (x - x2 + readout.positionOffsetValue)

def EquationSeventeenRemotePositionEigenvalueAt
    (readout : ConditionalWavefunctionFormulaReadout State) : Prop :=
  forall x,
    readout.positionEigenvalueValueAt x =
      x + readout.positionOffsetValue

def EquationEighteenNoncommutatorAt
    (readout : ConditionalWavefunctionFormulaReadout State) : Prop :=
  readout.commutatorValue =
    (readout.planckConstantValue : Complex) /
      (((2 * Real.pi : Real) : Complex) * Complex.I)

/-- The delta in equations (14) and (16) is a distribution, not a value. -/
def DiracDeltaSiftingAt
    (readout : ConditionalWavefunctionFormulaReadout State) : Prop :=
  forall center testFunction,
    readout.diracDeltaDistributionActionAt center testFunction =
      testFunction center

def PositionBasisDistributionActionAt
    (readout : ConditionalWavefunctionFormulaReadout State) : Prop :=
  forall position testFunction,
    readout.positionBasisDistributionActionAt position testFunction =
      readout.diracDeltaDistributionActionAt position testFunction

def PositionConditionalDistributionActionAt
    (readout : ConditionalWavefunctionFormulaReadout State) : Prop :=
  forall position testFunction,
    readout.positionConditionalDistributionActionAt position testFunction =
      (readout.planckConstantValue : Complex) *
        readout.diracDeltaDistributionActionAt
          (position + readout.positionOffsetValue) testFunction

def JointContinuumDistributionActionAt
    (readout : ConditionalWavefunctionFormulaReadout State) : Prop :=
  forall testFunction,
    readout.jointContinuumDistributionActionAt testFunction =
      (readout.planckConstantValue : Complex) *
        readout.continuumIntegralValue (fun remotePosition =>
          testFunction
            (remotePosition - readout.positionOffsetValue) remotePosition)

def JointContinuumDistributionNontrivialAt
    (readout : ConditionalWavefunctionFormulaReadout State) : Prop :=
  readout.jointContinuumDistributionActionAt
    readout.selectedJointDistributionTestFunction ≠ 0

def DistributionalIdealizationScopeAt
    (readout : ConditionalWavefunctionFormulaReadout State) : Prop :=
  readout.distributionalContinuumStateUsed = true /\
    readout.idealContinuumStateSquareNormalizable = false /\
      readout.finiteResolutionRegularizationSupplied = false

def DistributionalContinuumSemanticsAt
    (readout : ConditionalWavefunctionFormulaReadout State) : Prop :=
  readout.DiracDeltaSiftingAt /\
    readout.PositionBasisDistributionActionAt /\
      readout.PositionConditionalDistributionActionAt /\
        readout.JointContinuumDistributionActionAt /\
          readout.JointContinuumDistributionNontrivialAt /\
            readout.DistributionalIdealizationScopeAt

theorem delta_sifting_has_nonzero_unit_test_response
    (readout : ConditionalWavefunctionFormulaReadout State)
    (sifting : readout.DiracDeltaSiftingAt) (center : Real) :
    readout.diracDeltaDistributionActionAt center (fun _ => 1) = 1 :=
  sifting center (fun _ => 1)

theorem position_conditional_distribution_has_nonzero_unit_test_response
    (readout : ConditionalWavefunctionFormulaReadout State)
    (domain : readout.FormulaDomainAt)
    (sifting : readout.DiracDeltaSiftingAt)
    (conditional : readout.PositionConditionalDistributionActionAt)
    (position : Real) :
    readout.positionConditionalDistributionActionAt position
        (fun _ => 1) = (readout.planckConstantValue : Complex) /\
      readout.positionConditionalDistributionActionAt position
        (fun _ => 1) ≠ 0 := by
  have response := conditional position (fun _ => 1)
  rw [sifting (position + readout.positionOffsetValue) (fun _ => 1)] at response
  simp at response
  refine ⟨response, ?_⟩
  rw [response]
  exact_mod_cast ne_of_gt domain

theorem nontrivial_joint_distribution_requires_nonzero_continuum_evaluation
    (readout : ConditionalWavefunctionFormulaReadout State)
    (action : readout.JointContinuumDistributionActionAt)
    (nontrivial : readout.JointContinuumDistributionNontrivialAt) :
    readout.continuumIntegralValue (fun remotePosition =>
      readout.selectedJointDistributionTestFunction
        (remotePosition - readout.positionOffsetValue) remotePosition) ≠ 0 := by
  intro vanishing
  apply nontrivial
  rw [action readout.selectedJointDistributionTestFunction, vanishing]
  simp

def EquationsSevenAndEightAlternativeExpansionAt
    (readout : ConditionalWavefunctionFormulaReadout State) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationSevenFirstBasisExpansionAt /\
      readout.EquationEightSecondBasisExpansionAt

def EquationsNineThroughEighteenPositionMomentumAt
    (readout : ConditionalWavefunctionFormulaReadout State) : Prop :=
  readout.EquationNineCorrelatedContinuumStateAt /\
    readout.EquationTenMomentumBasisAt /\
      readout.EquationElevenMomentumExpansionAt /\
        readout.EquationTwelveRemoteMomentumWavefunctionAt /\
          readout.EquationThirteenRemoteMomentumEigenvalueAt /\
            readout.EquationFourteenPositionBasisAt /\
              readout.EquationFifteenPositionExpansionAt /\
                readout.EquationSixteenRemotePositionWavefunctionAt /\
                  readout.EquationSeventeenRemotePositionEigenvalueAt /\
                    readout.EquationEighteenNoncommutatorAt

def PrintedWavefunctionEquationsAt
    (readout : ConditionalWavefunctionFormulaReadout State) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationSevenFirstBasisExpansionAt /\
      readout.EquationEightSecondBasisExpansionAt /\
        readout.EquationNineCorrelatedContinuumStateAt /\
          readout.EquationTenMomentumBasisAt /\
            readout.EquationElevenMomentumExpansionAt /\
              readout.EquationTwelveRemoteMomentumWavefunctionAt /\
                readout.EquationThirteenRemoteMomentumEigenvalueAt /\
                  readout.EquationFourteenPositionBasisAt /\
                    readout.EquationFifteenPositionExpansionAt /\
                      readout.EquationSixteenRemotePositionWavefunctionAt /\
                        readout.EquationSeventeenRemotePositionEigenvalueAt /\
                          readout.EquationEighteenNoncommutatorAt

def SourceFormulaAt
    (readout : ConditionalWavefunctionFormulaReadout State) : Prop :=
  readout.FormulaDomainAt /\
    readout.EquationSevenFirstBasisExpansionAt /\
      readout.EquationEightSecondBasisExpansionAt /\
        readout.EquationNineCorrelatedContinuumStateAt /\
          readout.EquationTenMomentumBasisAt /\
            readout.EquationElevenMomentumExpansionAt /\
              readout.EquationTwelveRemoteMomentumWavefunctionAt /\
                readout.EquationThirteenRemoteMomentumEigenvalueAt /\
                  readout.EquationFourteenPositionBasisAt /\
                    readout.EquationFifteenPositionExpansionAt /\
                      readout.EquationSixteenRemotePositionWavefunctionAt /\
                        readout.EquationSeventeenRemotePositionEigenvalueAt /\
                          readout.EquationEighteenNoncommutatorAt /\
                            readout.DistributionalContinuumSemanticsAt

end ConditionalWavefunctionFormulaReadout

structure CompletenessFramework (T : EPRTypes) where
  wavefunctionDescription : T.Description

  combinedSystem : T.System
  firstSystem : T.System
  secondSystem : T.System
  combinedState : T.State
  singleSystemState : T.State
  firstConditionalRemoteState : T.State
  secondConditionalRemoteState : T.State
  conditionalWavefunctionFormulaReadout :
    ConditionalWavefunctionFormulaReadout T.State

  firstMeasuredQuantity : T.Quantity
  secondMeasuredQuantity : T.Quantity
  firstRemoteQuantity : T.Quantity
  secondRemoteQuantity : T.Quantity
  firstProcedure : T.Procedure
  secondProcedure : T.Procedure
  firstRemoteValue : T.Value
  secondRemoteValue : T.Value
  selectedRegime : T.Regime

  theoryConclusionsAgreeWithExperienceAt :
    T.Description → T.Regime → Prop
  conceptsSatisfactoryAt : T.Description → T.Regime → Prop
  completenessQuestionSelectedForStudyAt :
    T.Description → T.Regime → Prop

  physicallyAdmissible : T.Quantity → T.Regime → Prop
  representedBy :
    T.Description → T.Quantity → T.Regime → Prop
  predictableWithCertainty :
    T.Procedure → T.Quantity → T.System → T.Regime → Prop
  leavesRemoteSystemUndisturbed :
    T.Procedure → T.Quantity → T.System → T.Regime → Prop
  realityAttributedUnderProcedure :
    T.Procedure → T.Quantity → T.System → T.Regime → Prop

  systemsInteractedDuringPreparation :
    T.System → T.System → T.Regime → Prop
  systemsNoLongerInteract :
    T.System → T.System → T.Regime → Prop
  combinedStateCalculable :
    T.State → T.System → T.System → T.Regime → Prop
  procedureAvailable :
    T.Procedure → T.System → T.Regime → Prop
  procedureMeasuresQuantityOn :
    T.Procedure → T.Quantity → T.System → Prop
  conditionalStateAssignedTo :
    T.Procedure → T.State → T.System → T.Regime → Prop
  conditionalStateHasWavefunctionAt :
    T.State → (Real → Complex) → Prop
  stateIsEigenstateWithValue :
    T.State → T.Quantity → T.Value → Prop
  realValueRepresentsAt : T.Value → Real → Prop
  conditionalStatesDescribeSameRemoteReality :
    T.State → T.State → T.System → T.Regime → Prop

  quantitiesNoncommute : T.Quantity → T.Quantity → Prop
  quantityPredictableInState :
    T.Quantity → T.State → T.Regime → Prop
  directMeasurementDisturbsState :
    T.Quantity → T.State → T.Regime → Prop
  simultaneousMeasurementOrPredictionPossible :
    T.Quantity → T.Quantity → T.Regime → Prop

  realityDependsOnDistantProcedureChoice :
    T.System → T.Procedure → T.Procedure → T.Regime → Prop
  completeAlternativeTheorySupplied : T.Regime → Prop
  completeAlternativeTheoryExpected : T.Regime → Prop

namespace CompletenessFramework

variable {T : EPRTypes}

def remoteQuantity
    (framework : CompletenessFramework T) :
    RemoteQuantityChoice → T.Quantity
  | .first => framework.firstRemoteQuantity
  | .second => framework.secondRemoteQuantity

def remoteProcedure
    (framework : CompletenessFramework T) :
    RemoteQuantityChoice → T.Procedure
  | .first => framework.firstProcedure
  | .second => framework.secondProcedure

def remoteValue
    (framework : CompletenessFramework T) :
    RemoteQuantityChoice → T.Value
  | .first => framework.firstRemoteValue
  | .second => framework.secondRemoteValue

def remoteConditionalState
    (framework : CompletenessFramework T) :
    RemoteQuantityChoice → T.State
  | .first => framework.firstConditionalRemoteState
  | .second => framework.secondConditionalRemoteState

def measuredQuantity
    (framework : CompletenessFramework T) :
    RemoteQuantityChoice → T.Quantity
  | .first => framework.firstMeasuredQuantity
  | .second => framework.secondMeasuredQuantity

/--
The displayed wave-function readout is owned by the two conditional states and
selected remote values used later in the reality argument.  The state and
value bridges are physical interpretation premises, not deductions from the
imported Fourier calculations.
-/
def ConditionalWavefunctionFormulaReadoutRepresentsSelectedPhysicsAt
    (framework : CompletenessFramework T) : Prop :=
  let readout := framework.conditionalWavefunctionFormulaReadout
  readout.momentumConditionalState =
      framework.firstConditionalRemoteState /\
    readout.positionConditionalState =
        framework.secondConditionalRemoteState /\
      framework.conditionalStateHasWavefunctionAt
          readout.momentumConditionalState
          (readout.momentumConditionalValueAt
            readout.selectedMomentumParameter) /\
        framework.conditionalStateHasWavefunctionAt
            readout.positionConditionalState
            (readout.positionConditionalValueAt
              readout.selectedPositionParameter) /\
          framework.realValueRepresentsAt framework.firstRemoteValue
              (readout.momentumEigenvalueValueAt
                readout.selectedMomentumParameter) /\
            framework.realValueRepresentsAt framework.secondRemoteValue
              (readout.positionEigenvalueValueAt
                readout.selectedPositionParameter)

def EquationsSevenThroughEighteenFormulaPackageAt
    (framework : CompletenessFramework T) : Prop :=
  framework.conditionalWavefunctionFormulaReadout.SourceFormulaAt /\
    framework.ConditionalWavefunctionFormulaReadoutRepresentsSelectedPhysicsAt

def AlternativeConditionalWavefunctionFormulaPackageAt
    (framework : CompletenessFramework T) : Prop :=
  framework.conditionalWavefunctionFormulaReadout
    |>.EquationsSevenAndEightAlternativeExpansionAt

def PositionMomentumWavefunctionFormulaPackageAt
    (framework : CompletenessFramework T) : Prop :=
  (framework.conditionalWavefunctionFormulaReadout
      |>.EquationsNineThroughEighteenPositionMomentumAt) /\
    (framework.conditionalWavefunctionFormulaReadout
        |>.DistributionalContinuumSemanticsAt) /\
      framework.ConditionalWavefunctionFormulaReadoutRepresentsSelectedPhysicsAt

/--
EPR's paper-local correctness question: the selected theory's conclusions
agree with experience to the degree accepted in the stated regime.
-/
def EmpiricallyCorrectAt
    (framework : CompletenessFramework T)
    (description : T.Description) (regime : T.Regime) : Prop :=
  framework.theoryConclusionsAgreeWithExperienceAt description regime

def EmpiricalCorrectnessCriterion
    (framework : CompletenessFramework T) : Prop :=
  ∀ description regime,
    framework.EmpiricallyCorrectAt description regime ↔
      framework.theoryConclusionsAgreeWithExperienceAt description regime

theorem empirical_correctness_is_agreement_between_conclusions_and_experience
    (framework : CompletenessFramework T) :
    framework.EmpiricalCorrectnessCriterion := by
  intro description regime
  rfl

def realityContext
    (framework : CompletenessFramework T) :
    RealityCriterionContext
      RemoteQuantityChoice T.Procedure T.Regime where
  predictableWithCertainty := fun procedure choice regime =>
    framework.predictableWithCertainty
      procedure (framework.remoteQuantity choice)
        framework.secondSystem regime
  leavesUndisturbed := fun procedure choice regime =>
    framework.leavesRemoteSystemUndisturbed
      procedure (framework.remoteQuantity choice)
        framework.secondSystem regime
  physicallyAdmissible := fun choice regime =>
    framework.physicallyAdmissible
      (framework.remoteQuantity choice) regime

def alternativeRealityContext
    (framework : CompletenessFramework T) :
    AlternativeProcedureRealityContext
      RemoteQuantityChoice T.Procedure T.System T.Regime where
  predictableWithCertainty := fun procedure choice system regime =>
    framework.predictableWithCertainty
      procedure (framework.remoteQuantity choice) system regime
  leavesSituationUndisturbed := fun procedure choice system regime =>
    framework.leavesRemoteSystemUndisturbed
      procedure (framework.remoteQuantity choice) system regime
  attributedAsRealUnder := fun procedure choice system regime =>
    framework.realityAttributedUnderProcedure
      procedure (framework.remoteQuantity choice) system regime
  physicallyAdmissibleIn := fun choice _ regime =>
    framework.physicallyAdmissible
      (framework.remoteQuantity choice) regime

def ProcedureRelativeRealityCriterion
    (framework : CompletenessFramework T) : Prop :=
  framework.alternativeRealityContext
    |>.SufficientProcedureRelativeRealityCriterion

def CommonRemoteRealityBridge
    (framework : CompletenessFramework T) : Prop :=
  framework.alternativeRealityContext.CommonRealityAcrossAt
    framework.firstProcedure framework.secondProcedure
      framework.secondSystem framework.selectedRegime

def SameRemoteRealityTransferPrinciple
    (framework : CompletenessFramework T) : Prop :=
  framework.conditionalStatesDescribeSameRemoteReality
      framework.firstConditionalRemoteState
        framework.secondConditionalRemoteState
        framework.secondSystem framework.selectedRegime →
    framework.CommonRemoteRealityBridge

def completenessContext
    (framework : CompletenessFramework T) :
    CompletenessContext
      T.Description RemoteQuantityChoice T.Regime where
  physicallyAdmissible := fun choice regime =>
    framework.physicallyAdmissible
      (framework.remoteQuantity choice) regime
  representedBy := fun description choice regime =>
    framework.representedBy
      description (framework.remoteQuantity choice) regime

def SatisfactionRequiresCorrectnessAndCompleteness
    (framework : CompletenessFramework T) : Prop :=
  ∀ description regime,
    framework.conceptsSatisfactoryAt description regime →
      framework.EmpiricallyCorrectAt description regime ∧
        framework.completenessContext.CompleteAt description regime

def CompletenessQuestionSelectedForStudy
    (framework : CompletenessFramework T) : Prop :=
  framework.completenessQuestionSelectedForStudyAt
    framework.wavefunctionDescription framework.selectedRegime

theorem satisfactory_concepts_require_correctness_and_completeness
    (framework : CompletenessFramework T)
    (requirement :
      framework.SatisfactionRequiresCorrectnessAndCompleteness)
    (description : T.Description) (regime : T.Regime)
    (satisfactory : framework.conceptsSatisfactoryAt description regime) :
    framework.EmpiricallyCorrectAt description regime ∧
      framework.completenessContext.CompleteAt description regime :=
  requirement description regime satisfactory

def CompletenessCondition
    (framework : CompletenessFramework T) : Prop :=
  ∀ description,
    framework.completenessContext.CompleteAt
        description framework.selectedRegime ↔
      (∃ choice,
          framework.physicallyAdmissible
            (framework.remoteQuantity choice)
              framework.selectedRegime) ∧
        ∀ choice,
          framework.physicallyAdmissible
              (framework.remoteQuantity choice)
                framework.selectedRegime →
            framework.representedBy
              description (framework.remoteQuantity choice)
                framework.selectedRegime

theorem completeness_condition_requires_reality_element_and_represents_every_one
    (framework : CompletenessFramework T) :
    framework.CompletenessCondition := by
  intro description
  rfl

def SingleSystemQuantumCalculation
    (framework : CompletenessFramework T) : Prop :=
  framework.stateIsEigenstateWithValue
      framework.singleSystemState framework.firstRemoteQuantity
        framework.firstRemoteValue ∧
    framework.quantityPredictableInState
      framework.firstRemoteQuantity framework.singleSystemState
        framework.selectedRegime ∧
    framework.quantitiesNoncommute
      framework.firstRemoteQuantity framework.secondRemoteQuantity ∧
    ¬framework.quantityPredictableInState
      framework.secondRemoteQuantity framework.singleSystemState
        framework.selectedRegime ∧
    framework.directMeasurementDisturbsState
      framework.secondRemoteQuantity framework.singleSystemState
        framework.selectedRegime

/--
The mathematical obstruction used twice by the paper: the selected
wave-function description cannot jointly represent both members of the
noncommuting position-momentum pair.
-/
def JointWavefunctionRepresentationObstruction
    (framework : CompletenessFramework T) : Prop :=
  ¬(framework.completenessContext.representedBy
      framework.wavefunctionDescription .first
        framework.selectedRegime ∧
    framework.completenessContext.representedBy
      framework.wavefunctionDescription .second
        framework.selectedRegime)

/--
The imported single-system calculation supplies the joint-representation
obstruction. Lean derives the paper's disjunction from that obstruction and
the substantive completeness definition below; the disjunction is not itself
assumed as a calculation result.
-/
def SingleSystemRepresentationObstructionCalculation
    (framework : CompletenessFramework T) : Prop :=
  framework.SingleSystemQuantumCalculation →
    framework.JointWavefunctionRepresentationObstruction

theorem noncommuting_single_system_example_yields_papers_alternative
    (framework : CompletenessFramework T)
    (calculation : framework.SingleSystemQuantumCalculation)
    (obstructionCalculation :
      framework.SingleSystemRepresentationObstructionCalculation) :
    ¬framework.completenessContext.CompleteAt
        framework.wavefunctionDescription framework.selectedRegime ∨
      ¬(framework.physicallyAdmissible
          framework.firstRemoteQuantity framework.selectedRegime ∧
        framework.physicallyAdmissible
          framework.secondRemoteQuantity framework.selectedRegime) := by
  by_cases complete :
      framework.completenessContext.CompleteAt
        framework.wavefunctionDescription framework.selectedRegime
  · right
    intro bothAdmissible
    have representedFirst :=
      complete.2 .first bothAdmissible.1
    have representedSecond :=
      complete.2 .second bothAdmissible.2
    exact (obstructionCalculation calculation)
      ⟨representedFirst, representedSecond⟩
  · exact Or.inl complete

def SeparatedSystemsSetup
    (framework : CompletenessFramework T) : Prop :=
  framework.systemsInteractedDuringPreparation
      framework.firstSystem framework.secondSystem
        framework.selectedRegime ∧
    framework.systemsNoLongerInteract
      framework.firstSystem framework.secondSystem
        framework.selectedRegime ∧
    framework.combinedStateCalculable
      framework.combinedState framework.firstSystem
        framework.secondSystem framework.selectedRegime ∧
    framework.procedureAvailable
      framework.firstProcedure framework.firstSystem
        framework.selectedRegime ∧
    framework.procedureAvailable
      framework.secondProcedure framework.firstSystem
        framework.selectedRegime ∧
      framework.firstSystem ≠ framework.secondSystem

/-- EPR's systems I and II are different members of the prepared pair. -/
theorem separated_systems_setup_uses_distinct_systems
    (framework : CompletenessFramework T)
    (setup : framework.SeparatedSystemsSetup) :
    framework.firstSystem ≠ framework.secondSystem :=
  setup.2.2.2.2.2

/-- A product-state factorization of the actual selected joint wave function. -/
def JointWavefunctionFactorizesAt
    (framework : CompletenessFramework T) : Prop :=
  ∃ firstWavefunction secondWavefunction : Real → Complex,
    ∀ firstPosition secondPosition,
      framework.conditionalWavefunctionFormulaReadout.jointWavefunctionValueAt
          firstPosition secondPosition =
        firstWavefunction firstPosition * secondWavefunction secondPosition

/--
The mathematical nonfactorization of EPR's correlated continuum state is an
explicit paper-local calculation. Its distributional evaluation is neither
proved here nor inferred merely from the displayed formula's name.
-/
def CorrelatedContinuumNonfactorizationCalculation
    (framework : CompletenessFramework T) : Prop :=
  framework.conditionalWavefunctionFormulaReadout
      |>.EquationNineCorrelatedContinuumStateAt →
    ¬framework.JointWavefunctionFactorizesAt

/--
EPR's selected interacting-then-separated pair as an actual bipartite
composition. Separability means factorization of the displayed pure joint
wave function; neither Bell violation nor controllable signalling is built
into the paradigm adapter.
-/
def toCorrelatedPairQuantumNonseparabilityContext
    (framework : CompletenessFramework T) :
    QuantumNonseparabilityContext
      T.Description T.System T.State T.System T.Regime where
  validity := {
    validAt := fun description regime =>
      description = framework.wavefunctionDescription ∧
        regime = framework.selectedRegime ∧
          framework.combinedStateCalculable
            framework.combinedState framework.firstSystem
              framework.secondSystem regime
  }
  descriptionModelsCompositeAt := fun description composite regime =>
    description = framework.wavefunctionDescription ∧
      composite = framework.combinedSystem ∧
        framework.systemsInteractedDuringPreparation
          framework.firstSystem framework.secondSystem regime
  jointStateOfCompositeAt := fun state composite regime =>
    state = framework.combinedState ∧
      composite = framework.combinedSystem ∧
        framework.combinedStateCalculable
          state framework.firstSystem framework.secondSystem regime
  subsystemOfCompositeAt := fun subsystem composite regime =>
    composite = framework.combinedSystem ∧
      (subsystem = framework.firstSystem ∨
        subsystem = framework.secondSystem) ∧
        framework.systemsNoLongerInteract
          framework.firstSystem framework.secondSystem regime
  separableAt := fun state first second regime =>
    state = framework.combinedState ∧
      first = framework.firstSystem ∧
        second = framework.secondSystem ∧
          regime = framework.selectedRegime ∧
            framework.JointWavefunctionFactorizesAt
  classicallyCorrelatedAt := fun _ _ _ _ => False

/--
EPR's explicit correlated joint wave function realizes physical
nonseparability only after the separately supplied nonfactorization
calculation. Separation after interaction does not itself provide the proof.
-/
theorem correlated_joint_state_realizes_nonseparable_quantum_composition
    (framework : CompletenessFramework T)
    (setup : framework.SeparatedSystemsSetup)
    (correlated :
      framework.conditionalWavefunctionFormulaReadout
        |>.EquationNineCorrelatedContinuumStateAt)
    (nonfactorization : framework.CorrelatedContinuumNonfactorizationCalculation) :
    framework.toCorrelatedPairQuantumNonseparabilityContext
      |>.NonseparableCompositeAt
        framework.wavefunctionDescription framework.combinedSystem
          framework.combinedState framework.firstSystem framework.secondSystem
            framework.selectedRegime := by
  rcases setup with
    ⟨interacted, separated, calculable, _firstProcedure, _secondProcedure,
      distinct⟩
  constructor
  · exact
      ⟨⟨rfl, rfl, calculable⟩,
        ⟨rfl, rfl, interacted⟩,
        ⟨rfl, rfl, calculable⟩,
        distinct,
        ⟨rfl, Or.inl rfl, separated⟩,
        ⟨rfl, Or.inr rfl, separated⟩⟩
  · rintro ⟨_state, _first, _second, _regime, factorized⟩
    exact nonfactorization correlated factorized

/-- The physically selected two-system sector is genuinely inhabited. -/
theorem correlated_joint_state_exhibits_inhabited_quantum_nonseparability
    (framework : CompletenessFramework T)
    (setup : framework.SeparatedSystemsSetup)
    (correlated :
      framework.conditionalWavefunctionFormulaReadout
        |>.EquationNineCorrelatedContinuumStateAt)
    (nonfactorization : framework.CorrelatedContinuumNonfactorizationCalculation) :
    framework.toCorrelatedPairQuantumNonseparabilityContext
      |>.AdmitsQuantumNonseparabilityAt
        framework.wavefunctionDescription framework.combinedSystem
          framework.firstSystem framework.secondSystem
            framework.selectedRegime :=
  framework.toCorrelatedPairQuantumNonseparabilityContext
    |>.nonseparable_state_exhibits_inhabited_quantum_composition
      (framework.correlated_joint_state_realizes_nonseparable_quantum_composition
        setup correlated nonfactorization)

def ConditionalStateCalculation
    (framework : CompletenessFramework T) : Prop :=
  framework.AlternativeConditionalWavefunctionFormulaPackageAt /\
    framework.procedureMeasuresQuantityOn
        framework.firstProcedure framework.firstMeasuredQuantity
          framework.firstSystem ∧
      framework.conditionalStateAssignedTo
        framework.firstProcedure framework.firstConditionalRemoteState
          framework.secondSystem framework.selectedRegime ∧
      framework.procedureMeasuresQuantityOn
        framework.secondProcedure framework.secondMeasuredQuantity
          framework.firstSystem ∧
      framework.conditionalStateAssignedTo
        framework.secondProcedure framework.secondConditionalRemoteState
          framework.secondSystem framework.selectedRegime ∧
      framework.conditionalStatesDescribeSameRemoteReality
        framework.firstConditionalRemoteState
          framework.secondConditionalRemoteState
          framework.secondSystem framework.selectedRegime

theorem conditional_states_and_same_reality_transfer_establish_common_remote_reality
    (framework : CompletenessFramework T)
    (conditional : framework.ConditionalStateCalculation)
    (sameRealityTransfer : framework.SameRemoteRealityTransferPrinciple) :
    framework.CommonRemoteRealityBridge :=
  sameRealityTransfer conditional.2.2.2.2.2

def ConcretePositionMomentumCalculation
    (framework : CompletenessFramework T) : Prop :=
  framework.PositionMomentumWavefunctionFormulaPackageAt /\
    framework.quantitiesNoncommute
        framework.firstRemoteQuantity framework.secondRemoteQuantity /\
      framework.stateIsEigenstateWithValue
        framework.firstConditionalRemoteState
          framework.firstRemoteQuantity framework.firstRemoteValue /\
        framework.stateIsEigenstateWithValue
          framework.secondConditionalRemoteState
            framework.secondRemoteQuantity framework.secondRemoteValue

theorem conditional_and_concrete_calculations_retain_equations_seven_through_eighteen
    (framework : CompletenessFramework T)
    (conditional : framework.ConditionalStateCalculation)
    (concrete : framework.ConcretePositionMomentumCalculation) :
    framework.EquationsSevenThroughEighteenFormulaPackageAt := by
  let sevenAndEight := conditional.1
  rcases sevenAndEight with ⟨domain, equationSeven, equationEight⟩
  rcases concrete.1 with ⟨nineThroughEighteen, distributional, ownership⟩
  rcases nineThroughEighteen with
    ⟨equationNine, equationTen, equationEleven, equationTwelve,
      equationThirteen, equationFourteen, equationFifteen,
      equationSixteen, equationSeventeen, equationEighteen⟩
  exact
    ⟨⟨domain, equationSeven, equationEight, equationNine, equationTen,
        equationEleven, equationTwelve, equationThirteen, equationFourteen,
        equationFifteen, equationSixteen, equationSeventeen,
        equationEighteen, distributional⟩,
      ownership⟩

theorem concrete_position_momentum_calculation_retains_distributional_semantics
    (framework : CompletenessFramework T)
    (concrete : framework.ConcretePositionMomentumCalculation) :
    framework.conditionalWavefunctionFormulaReadout
      |>.DistributionalContinuumSemanticsAt :=
  concrete.1.2.1

theorem concrete_position_momentum_calculation_retains_nonzero_ideal_state
    (framework : CompletenessFramework T)
    (concrete : framework.ConcretePositionMomentumCalculation) :
    (framework.conditionalWavefunctionFormulaReadout
        |>.JointContinuumDistributionNontrivialAt) /\
      (framework.conditionalWavefunctionFormulaReadout
          |>.DistributionalIdealizationScopeAt) := by
  exact ⟨concrete.1.2.1.2.2.2.2.1, concrete.1.2.1.2.2.2.2.2⟩

/-- Convert EPR's printed Planck constant to the shared reduced constant. -/
noncomputable def toSourceValuedDistributionalIdealizationReadout
    (framework : CompletenessFramework T) :
    RemoteCorrelationPredictionContext.Countermodels.PhysicalSourceRemoteCorrelationReadout :=
  let readout := framework.conditionalWavefunctionFormulaReadout
  { RemoteCorrelationPredictionContext.Countermodels.physicalEprDistributionalContinuumReadout with
    localPositionValue := readout.selectedPositionParameter
    remotePositionValue :=
      readout.selectedPositionParameter + readout.positionOffsetValue
    positionOffsetValue := readout.positionOffsetValue
    localMomentumValue := readout.selectedMomentumParameter
    remoteMomentumValue := -readout.selectedMomentumParameter
    reducedPlanckConstantValue :=
      readout.planckConstantValue / (2 * Real.pi)
    canonicalCommutatorMagnitudeValue :=
      readout.planckConstantValue / (2 * Real.pi)
    distributionalContinuumStateUsed := readout.distributionalContinuumStateUsed
    idealContinuumStateSquareNormalizable :=
      readout.idealContinuumStateSquareNormalizable
    finiteResolutionRegularizationSupplied :=
      readout.finiteResolutionRegularizationSupplied }

theorem concrete_position_momentum_calculation_realizes_shared_distributional_scope
    (framework : CompletenessFramework T)
    (conditional : framework.ConditionalStateCalculation)
    (concrete : framework.ConcretePositionMomentumCalculation) :
    RemoteCorrelationPredictionContext.Countermodels.PhysicalEPRDistributionalContinuumIdealizationAt
        framework.toSourceValuedDistributionalIdealizationReadout := by
  have positive := conditional.1.1
  have scope := concrete.1.2.1.2.2.2.2.2
  refine ⟨rfl, rfl, rfl, rfl, ?_, scope.1, scope.2.1, scope.2.2⟩
  exact div_pos positive (mul_pos (by norm_num) Real.pi_pos)

def RemoteCorrelationCalculationAt
    (framework : CompletenessFramework T)
    (choice : RemoteQuantityChoice) : Prop :=
  framework.procedureMeasuresQuantityOn
      (framework.remoteProcedure choice)
      (framework.measuredQuantity choice) framework.firstSystem ∧
    framework.conditionalStateAssignedTo
      (framework.remoteProcedure choice)
      (framework.remoteConditionalState choice)
      framework.secondSystem framework.selectedRegime ∧
    framework.stateIsEigenstateWithValue
      (framework.remoteConditionalState choice)
      (framework.remoteQuantity choice)
      (framework.remoteValue choice)

def RemoteCorrelationCalculation
    (framework : CompletenessFramework T) : Prop :=
  ∀ choice, framework.RemoteCorrelationCalculationAt choice

theorem conditional_states_and_concrete_pair_establish_remote_correlations
    (framework : CompletenessFramework T)
    (conditional : framework.ConditionalStateCalculation)
    (concrete : framework.ConcretePositionMomentumCalculation) :
    framework.RemoteCorrelationCalculation := by
  intro choice
  cases choice with
  | first =>
      exact ⟨conditional.2.1, conditional.2.2.1, concrete.2.2.1⟩
  | second =>
      exact
        ⟨conditional.2.2.2.1, conditional.2.2.2.2.1,
          concrete.2.2.2⟩

def RemotePredictionReadoutPrinciple
    (framework : CompletenessFramework T) : Prop :=
  framework.SeparatedSystemsSetup →
    framework.RemoteCorrelationCalculation →
      ∀ choice,
        framework.realityContext.predictableWithCertainty
          (framework.remoteProcedure choice) choice
            framework.selectedRegime

def SeparationNonDisturbancePrinciple
    (framework : CompletenessFramework T) : Prop :=
  framework.SeparatedSystemsSetup →
    ∀ choice,
      framework.realityContext.leavesUndisturbed
        (framework.remoteProcedure choice) choice
          framework.selectedRegime

def toRemoteCorrelationPredictionContext
    (framework : CompletenessFramework T) :
    RemoteCorrelationPredictionContext
      T.System T.System RemoteQuantityChoice T.Procedure T.Regime where
  observation :=
    RemotePredictionObservationContext.ofRealityCriterion
      framework.realityContext
  selectedExperiment := framework.combinedSystem
  selectedLocalSubsystem := framework.firstSystem
  selectedRemoteSubsystem := framework.secondSystem
  selectedRegime := framework.selectedRegime
  selectedQuantity := fun _ => True
  procedureFor := framework.remoteProcedure
  experimentPreparedAt := fun experiment regime =>
    experiment = framework.combinedSystem ∧
      framework.systemsInteractedDuringPreparation
          framework.firstSystem framework.secondSystem regime ∧
        framework.combinedStateCalculable
          framework.combinedState framework.firstSystem
            framework.secondSystem regime
  separatedAfterPreparationAt :=
    fun experiment localSubsystem remoteSubsystem regime =>
      experiment = framework.combinedSystem ∧
        localSubsystem = framework.firstSystem ∧
          remoteSubsystem = framework.secondSystem ∧
            framework.systemsNoLongerInteract
              framework.firstSystem framework.secondSystem regime
  procedureAvailableAt :=
    fun procedure localSubsystem experiment regime =>
    experiment = framework.combinedSystem ∧
      localSubsystem = framework.firstSystem ∧
        (procedure = framework.firstProcedure ∧
            framework.procedureAvailable
              framework.firstProcedure framework.firstSystem regime ∨
          procedure = framework.secondProcedure ∧
            framework.procedureAvailable
              framework.secondProcedure framework.firstSystem regime)
  remoteCorrelationCalculatedAt :=
    fun procedure localSubsystem choice remoteSubsystem experiment _ =>
      experiment = framework.combinedSystem ∧
        localSubsystem = framework.firstSystem ∧
          remoteSubsystem = framework.secondSystem ∧
            procedure = framework.remoteProcedure choice ∧
              framework.RemoteCorrelationCalculationAt choice

/-- EPR's exact proof-free shared model at the selected pair and regime. -/
def remoteCorrelationModel
    (framework : CompletenessFramework T) :
    RemoteCorrelationCalculationModel
      T.System T.System RemoteQuantityChoice T.Procedure T.Regime :=
  framework.toRemoteCorrelationPredictionContext.selectedModel

/--
The named EPR model retains every shared semantic component of the paper-local
context, not only the selected pair and regime.
-/
theorem remote_correlation_model_retains_paper_semantics
    (framework : CompletenessFramework T) :
    framework.toRemoteCorrelationPredictionContext
      |>.SelectedRemoteCorrelationSemanticsAt
        framework.remoteCorrelationModel :=
  rfl

/-- EPR's separate philosophical interpretation preserves both observations. -/
theorem epr_remote_observation_matches_reality_interpretation
    (framework : CompletenessFramework T) :
    (framework.remoteCorrelationModel.observation
      |>.MatchesRealityCriterion framework.realityContext) :=
  RemotePredictionObservationContext.of_reality_criterion_matches
    framework.realityContext

/-- EPR's sufficient reality criterion is an additional explicit premise;
certainty and nondisturbance alone do not establish physical admissibility. -/
theorem
    epr_reality_criterion_converts_established_remote_prediction_to_admissibility
    (framework : CompletenessFramework T)
    (established :
      framework.toRemoteCorrelationPredictionContext
        |>.EstablishedRemoteCorrelationPredictionAt
          framework.remoteCorrelationModel)
    (criterion : framework.realityContext.SufficientRealityCriterion)
    (choice : RemoteQuantityChoice) :
    framework.physicallyAdmissible
      (framework.remoteQuantity choice) framework.selectedRegime :=
  framework.toRemoteCorrelationPredictionContext
    |>.established_route_and_arrangement_independent_reality_criterion_make_quantity_admissible
      established framework.realityContext
      framework.epr_remote_observation_matches_reality_interpretation
      criterion trivial

/-!
Physical Review pp. 779-780: the source relation retains the prepared and
separated systems, conditional-state correlation calculation, remote readout
principle, and separation-based non-disturbance. It contains neither the
later reality criterion nor the completeness conclusion.
-/
def eprRemoteCorrelationDerivationObtains
    (framework : CompletenessFramework T) :
    EPRRemoteCorrelationDerivation -> Prop
  | .conditionalStatesPositionMomentumAndSeparation =>
      framework.SeparatedSystemsSetup ∧
        framework.RemoteCorrelationCalculation ∧
          framework.RemotePredictionReadoutPrinciple ∧
            framework.SeparationNonDisturbancePrinciple

/--
EPR's first remote quantity inhabits the exact prepared and separated setup
before the correlation calculation or either prediction bridge is used.
-/
theorem epr_setup_realizes_selected_remote_correlation_setup
    (framework : CompletenessFramework T)
    (setup : framework.SeparatedSystemsSetup) :
    framework.toRemoteCorrelationPredictionContext
      |>.SelectedRemoteCorrelationSetupAt
        framework.remoteCorrelationModel := by
  let context := framework.toRemoteCorrelationPredictionContext
  have sharedSetup : context.SetupAt framework.remoteCorrelationModel := by
    refine
      ⟨⟨rfl, setup.1, setup.2.2.1⟩, setup.2.2.2.2.2,
        ⟨rfl, rfl, rfl, setup.2.1⟩, ?_⟩
    intro choice _
    cases choice with
    | first =>
        exact ⟨rfl, rfl, Or.inl ⟨rfl, setup.2.2.2.1⟩⟩
    | second =>
        exact ⟨rfl, rfl, Or.inr ⟨rfl, setup.2.2.2.2.1⟩⟩
  exact
    ⟨framework.remote_correlation_model_retains_paper_semantics,
      sharedSetup, ⟨.first, trivial⟩⟩

theorem selected_remote_predictions_transfer_to_procedure_relative_reality
    (framework : CompletenessFramework T) :
    framework.toRemoteCorrelationPredictionContext
      |>.SelectedPredictionsTransferToAlternativeRealityAt
        framework.alternativeRealityContext framework.secondSystem := by
  intro choice _
  exact ⟨id, id⟩

/--
EPR's selected correlation calculation is distinct from the wave-function
description using it and from the prepared separated pair it represents. The
description may entail the remote predictions while remaining incomplete in
EPR's stronger representation sense.

Primary-source anchors: pp. 779-780 for the separated-system correlation
argument, certainty, non-disturbance, and the completeness conclusion.
-/
def toRemoteCorrelationPredictionInterpretation
    (framework : CompletenessFramework T) :
    RemoteCorrelationPredictionInterpretation
      T.Description T.System T.System T.System RemoteQuantityChoice T.Procedure
        T.Regime where
  theoryUsesRemoteCorrelationModel :=
    fun description model =>
      description = framework.wavefunctionDescription ∧
        model = framework.remoteCorrelationModel ∧
          framework.SeparatedSystemsSetup
  remoteCorrelationModelRepresentsWorld :=
    fun model world =>
      model = framework.remoteCorrelationModel ∧
        world = framework.combinedSystem ∧
          framework.SeparatedSystemsSetup
  theoryClaim :=
    fun description model claim =>
      description = framework.wavefunctionDescription ∧
        model = framework.remoteCorrelationModel ∧
          (framework.toRemoteCorrelationPredictionContext
            |>.ClaimHoldsAt model claim)
  physicalClaim :=
    fun world model claim =>
      world = framework.combinedSystem ∧
        model = framework.remoteCorrelationModel ∧
          (framework.toRemoteCorrelationPredictionContext
            |>.ClaimHoldsAt model claim)

theorem epr_inputs_make_shared_correlation_route_applicable
    (framework : CompletenessFramework T)
    (setup : framework.SeparatedSystemsSetup)
    (calculation : framework.RemoteCorrelationCalculation)
    (prediction : framework.RemotePredictionReadoutPrinciple)
    (nonDisturbance : framework.SeparationNonDisturbancePrinciple) :
    framework.toRemoteCorrelationPredictionContext
      |>.RemoteCorrelationRouteApplicableAt
        framework.remoteCorrelationModel := by
  let context := framework.toRemoteCorrelationPredictionContext
  have sharedCalculation :
      context.CorrelationCalculationAt
        framework.remoteCorrelationModel := by
    intro choice _
    exact ⟨rfl, rfl, rfl, rfl, calculation choice⟩
  have predictionBridge :
      context.PredictionReadoutBridgeAt
        framework.remoteCorrelationModel := by
    intro _ _ choice _
    exact prediction setup calculation choice
  have nonDisturbanceBridge :
      context.NonDisturbanceBridgeAt
        framework.remoteCorrelationModel := by
    intro _ choice _
    exact nonDisturbance setup choice
  exact context.setup_calculation_and_bridges_make_route_applicable
    (framework.epr_setup_realizes_selected_remote_correlation_setup setup)
    sharedCalculation predictionBridge nonDisturbanceBridge

/--
EPR pp. 779-780 directly realize the structural explanation of the selected
inhabited certainty-without-disturbance phenomenon. The result stops before
the paper's further reality and completeness inferences.
-/
theorem epr_remote_prediction_realizes_structural_correlation_explanation
    (framework : CompletenessFramework T)
    (setup : framework.SeparatedSystemsSetup)
    (calculation : framework.RemoteCorrelationCalculation)
    (prediction : framework.RemotePredictionReadoutPrinciple)
    (nonDisturbance : framework.SeparationNonDisturbancePrinciple) :
    framework.remoteCorrelationModel
      |>.DirectStructuralRemoteCorrelationPredictionExplanationAt :=
  framework.toRemoteCorrelationPredictionContext
    |>.applicable_route_realizes_structural_remote_correlation_explanation
      (framework.epr_inputs_make_shared_correlation_route_applicable
        setup calculation prediction nonDisturbance)

/-!
EPR's conditional-state and separation inputs realize the source-sensitive
remote-prediction explanation before the reality and completeness inferences.
-/
theorem
    conditional_state_inputs_realize_source_structural_remote_correlation_explanation
    (framework : CompletenessFramework T)
    (setup : framework.SeparatedSystemsSetup)
    (calculation : framework.RemoteCorrelationCalculation)
    (prediction : framework.RemotePredictionReadoutPrinciple)
    (nonDisturbance : framework.SeparationNonDisturbancePrinciple) :
    framework.remoteCorrelationModel
      |>.DirectSourceStructuralRemoteCorrelationPredictionExplanationAt
        .conditionalStatesPositionMomentumAndSeparation
          framework.eprRemoteCorrelationDerivationObtains :=
  framework.toRemoteCorrelationPredictionContext
    |>.source_derivation_and_applicable_route_realize_source_structural_remote_correlation_explanation
      .conditionalStatesPositionMomentumAndSeparation
        framework.eprRemoteCorrelationDerivationObtains
          ⟨setup, calculation, prediction, nonDisturbance⟩
          (framework.epr_inputs_make_shared_correlation_route_applicable
            setup calculation prediction nonDisturbance)

theorem epr_remote_prediction_realizes_shared_correlation_route
    (framework : CompletenessFramework T)
    (setup : framework.SeparatedSystemsSetup)
    (calculation : framework.RemoteCorrelationCalculation)
    (prediction : framework.RemotePredictionReadoutPrinciple)
    (nonDisturbance : framework.SeparationNonDisturbancePrinciple) :
    framework.toRemoteCorrelationPredictionContext
      |>.EstablishedRemoteCorrelationPredictionAt
        framework.remoteCorrelationModel :=
  framework.toRemoteCorrelationPredictionContext
    |>.applicable_route_establishes_remote_correlation_prediction
      (framework.epr_inputs_make_shared_correlation_route_applicable
        setup calculation prediction nonDisturbance)

/--
EPR's first remote quantity witnesses that the shared universal prediction
route is nonempty and realized, rather than merely true over an empty choice
sector.

Primary-source anchors: pp. 779-780 for the two alternative remote
measurements, certainty, and non-disturbance of system II.
-/
theorem epr_remote_prediction_exhibits_nonvacuous_shared_correlation
    (framework : CompletenessFramework T)
    (setup : framework.SeparatedSystemsSetup)
    (calculation : framework.RemoteCorrelationCalculation)
    (prediction : framework.RemotePredictionReadoutPrinciple)
    (nonDisturbance : framework.SeparationNonDisturbancePrinciple) :
    framework.remoteCorrelationModel
      |>.NonvacuousRemoteCorrelationPredictionAt :=
  framework.toRemoteCorrelationPredictionContext
    |>.established_prediction_exhibits_nonvacuous_remote_correlation_prediction
      (framework.epr_remote_prediction_realizes_shared_correlation_route
        setup calculation prediction nonDisturbance)

theorem epr_model_inputs_establish_theory_model_grounding
    (framework : CompletenessFramework T)
    (setup : framework.SeparatedSystemsSetup) :
    framework.toRemoteCorrelationPredictionContext
      |>.TheoryModelGroundingAt
        framework.toRemoteCorrelationPredictionInterpretation
        framework.wavefunctionDescription
        framework.combinedSystem
        framework.remoteCorrelationModel := by
  have theoryUse :
      framework.toRemoteCorrelationPredictionInterpretation
        |>.theoryUsesRemoteCorrelationModel
          framework.wavefunctionDescription
          framework.remoteCorrelationModel :=
    ⟨rfl, rfl, setup⟩
  have represents :
      framework.toRemoteCorrelationPredictionInterpretation
        |>.remoteCorrelationModelRepresentsWorld
          framework.remoteCorrelationModel framework.combinedSystem :=
    ⟨rfl, rfl, setup⟩
  apply
    framework.toRemoteCorrelationPredictionContext
      |>.theory_model_inputs_establish_grounding
        framework.toRemoteCorrelationPredictionInterpretation
  · exact
      framework.epr_setup_realizes_selected_remote_correlation_setup setup
  · exact theoryUse
  · exact represents
  · intro _claim modelConclusion
    exact ⟨rfl, rfl, modelConclusion⟩
  · intro _claim modelConclusion
    exact ⟨rfl, rfl, modelConclusion⟩

theorem epr_route_establishes_theory_model_grounded_remote_prediction
    (framework : CompletenessFramework T)
    (setup : framework.SeparatedSystemsSetup)
    (calculation : framework.RemoteCorrelationCalculation)
    (prediction : framework.RemotePredictionReadoutPrinciple)
    (nonDisturbance : framework.SeparationNonDisturbancePrinciple) :
    framework.toRemoteCorrelationPredictionContext
      |>.TheoryModelGroundedRemoteCorrelationPredictionAt
        framework.toRemoteCorrelationPredictionInterpretation
        framework.wavefunctionDescription
        framework.combinedSystem
        framework.remoteCorrelationModel := by
  have established :=
    framework.epr_remote_prediction_realizes_shared_correlation_route
      setup calculation prediction nonDisturbance
  exact
    framework.toRemoteCorrelationPredictionContext
      |>.established_prediction_and_grounding_establish_theory_model_grounded_prediction
        framework.toRemoteCorrelationPredictionInterpretation
        established
        (framework
          |>.epr_model_inputs_establish_theory_model_grounding setup)

theorem grounded_epr_remote_prediction_transfers_every_shared_claim
    (framework : CompletenessFramework T)
    (grounded :
      framework.toRemoteCorrelationPredictionContext
        |>.TheoryModelGroundedRemoteCorrelationPredictionAt
          framework.toRemoteCorrelationPredictionInterpretation
          framework.wavefunctionDescription
          framework.combinedSystem
          framework.remoteCorrelationModel) :
    ∀ claim : RemoteCorrelationPredictionClaim RemoteQuantityChoice,
      (framework.toRemoteCorrelationPredictionContext.toTheoryModelContext
          framework.toRemoteCorrelationPredictionInterpretation
          |>.theoryEntails
            (remoteCorrelationTheoryAt
              framework.wavefunctionDescription
              framework.remoteCorrelationModel)
            claim ()) ∧
        (framework.toRemoteCorrelationPredictionContext.toTheoryModelContext
          framework.toRemoteCorrelationPredictionInterpretation
          |>.trueIn
            (remoteCorrelationWorldAt
              framework.combinedSystem
              framework.remoteCorrelationModel)
            claim ()) :=
  framework.toRemoteCorrelationPredictionContext
    |>.grounded_prediction_transfers_all_claims_to_theory_and_world
      grounded

def JointRepresentationObstructionCalculation
    (framework : CompletenessFramework T) : Prop :=
  framework.ConditionalStateCalculation →
    framework.ConcretePositionMomentumCalculation →
      framework.JointWavefunctionRepresentationObstruction

theorem separated_correlations_and_reality_criterion_exclude_completeness
    (framework : CompletenessFramework T)
    (setup : framework.SeparatedSystemsSetup)
    (conditional : framework.ConditionalStateCalculation)
    (concrete : framework.ConcretePositionMomentumCalculation)
    (prediction : framework.RemotePredictionReadoutPrinciple)
    (nonDisturbance : framework.SeparationNonDisturbancePrinciple)
    (criterion : framework.ProcedureRelativeRealityCriterion)
    (commonReality : framework.CommonRemoteRealityBridge)
    (obstructionCalculation :
      framework.JointRepresentationObstructionCalculation) :
    ¬framework.completenessContext.CompleteAt
      framework.wavefunctionDescription framework.selectedRegime := by
  have correlations :=
    framework
      |>.conditional_states_and_concrete_pair_establish_remote_correlations
        conditional concrete
  have established :=
    framework.epr_remote_prediction_realizes_shared_correlation_route
      setup correlations prediction nonDisturbance
  have sameAdmissibility :
      framework.alternativeRealityContext.MatchesCompletenessContextAt
        framework.completenessContext framework.secondSystem
          framework.selectedRegime := by
    intro choice
    rfl
  exact
    framework.toRemoteCorrelationPredictionContext
      |>.two_selected_predictions_common_reality_and_joint_obstruction_exclude_completeness
        established framework.alternativeRealityContext framework.secondSystem
        framework.selected_remote_predictions_transfer_to_procedure_relative_reality
        .first .second criterion commonReality framework.completenessContext
        framework.wavefunctionDescription sameAdmissibility trivial trivial
        (obstructionCalculation conditional concrete)

def SimultaneousMeasurementRealityRestriction
    (framework : CompletenessFramework T) : Prop :=
  framework.physicallyAdmissible
      framework.firstRemoteQuantity framework.selectedRegime ∧
    framework.physicallyAdmissible
      framework.secondRemoteQuantity framework.selectedRegime →
        framework.simultaneousMeasurementOrPredictionPossible
          framework.firstRemoteQuantity framework.secondRemoteQuantity
            framework.selectedRegime

def DistantChoiceDependenceResult
    (framework : CompletenessFramework T) : Prop :=
  framework.realityDependsOnDistantProcedureChoice
    framework.secondSystem framework.firstProcedure
      framework.secondProcedure framework.selectedRegime

def DistantChoiceDependenceCalculation
    (framework : CompletenessFramework T) : Prop :=
  framework.toRemoteCorrelationPredictionContext
      |>.EstablishedRemoteCorrelationPrediction →
    framework.SimultaneousMeasurementRealityRestriction →
    framework.DistantChoiceDependenceResult

theorem
    distant_choice_dependence_calculation_establishes_distant_choice_dependence
    (framework : CompletenessFramework T)
    (established :
      framework.toRemoteCorrelationPredictionContext
        |>.EstablishedRemoteCorrelationPrediction)
    (restriction : framework.SimultaneousMeasurementRealityRestriction)
    (calculation : framework.DistantChoiceDependenceCalculation) :
    framework.DistantChoiceDependenceResult :=
  calculation established restriction

def ReasonableRealityExcludesDistantChoiceDependence
    (framework : CompletenessFramework T) : Prop :=
  ¬framework.realityDependsOnDistantProcedureChoice
    framework.secondSystem framework.firstProcedure
      framework.secondProcedure framework.selectedRegime

theorem simultaneous_measurement_objection_is_rejected
    (framework : CompletenessFramework T)
    (established :
      framework.toRemoteCorrelationPredictionContext
        |>.EstablishedRemoteCorrelationPrediction)
    (dependence : framework.DistantChoiceDependenceCalculation)
    (realityIndependent :
      framework.ReasonableRealityExcludesDistantChoiceDependence) :
    ¬framework.SimultaneousMeasurementRealityRestriction := by
  intro restriction
  exact realityIndependent (dependence established restriction)

def AlternativeTheoryAssessment
    (framework : CompletenessFramework T) : Prop :=
  ¬framework.completeAlternativeTheorySupplied framework.selectedRegime ∧
    framework.completeAlternativeTheoryExpected framework.selectedRegime

theorem paper_leaves_complete_alternative_theory_open
    (framework : CompletenessFramework T)
    (assessment : framework.AlternativeTheoryAssessment) :
    ¬framework.completeAlternativeTheorySupplied framework.selectedRegime ∧
      framework.completeAlternativeTheoryExpected framework.selectedRegime :=
  assessment

namespace Countermodels

def NamedConditionalWavefunctionOutputAt
    (readout : ConditionalWavefunctionFormulaReadout Unit) : Prop :=
  readout.FormulaDomainAt

def wrongNamedConditionalWavefunctionReadout :
    ConditionalWavefunctionFormulaReadout Unit where
  momentumConditionalState := ()
  positionConditionalState := ()
  selectedMomentumParameter := 1
  selectedPositionParameter := 0
  positionOffsetValue := 0
  planckConstantValue := 1
  jointWavefunctionValueAt := fun _ _ => 0
  firstBasisValueAt := fun _ _ => 0
  firstCoefficientValueAt := fun _ _ => 0
  secondBasisValueAt := fun _ _ => 0
  secondCoefficientValueAt := fun _ _ => 0
  seriesValue := fun _ => 0
  continuumIntegralValue := fun _ => 0
  momentumBasisValueAt := fun _ _ => 0
  momentumConditionalValueAt := fun _ _ => 0
  momentumEigenvalueValueAt := fun _ => 0
  positionBasisValueAt := fun _ _ => 0
  positionConditionalValueAt := fun _ _ => 0
  positionEigenvalueValueAt := fun _ => 0
  diracDeltaValueAt := fun _ => 0
  commutatorValue := 0
  diracDeltaDistributionActionAt := fun _ _ => 0
  positionBasisDistributionActionAt := fun _ _ => 0
  positionConditionalDistributionActionAt := fun _ _ => 0
  jointContinuumDistributionActionAt := fun _ => 0
  selectedJointDistributionTestFunction := fun _ _ => 1
  distributionalContinuumStateUsed := true
  idealContinuumStateSquareNormalizable := false
  finiteResolutionRegularizationSupplied := false

noncomputable def zeroDistributionPrintedWavefunctionReadout :
    ConditionalWavefunctionFormulaReadout Unit where
  momentumConditionalState := ()
  positionConditionalState := ()
  selectedMomentumParameter := 1
  selectedPositionParameter := 0
  positionOffsetValue := 0
  planckConstantValue := 1
  jointWavefunctionValueAt := fun _ _ => 0
  firstBasisValueAt := fun _ _ => 0
  firstCoefficientValueAt := fun _ _ => 0
  secondBasisValueAt := fun _ _ => 0
  secondCoefficientValueAt := fun _ _ => 0
  seriesValue := fun _ => 0
  continuumIntegralValue := fun _ => 0
  momentumBasisValueAt := fun momentum position =>
    Complex.exp
      ((((2 * Real.pi : Real) : Complex) * Complex.I) *
        (((momentum * position : Real) : Complex)))
  momentumConditionalValueAt := fun momentum position =>
    Complex.exp
      (-((((2 * Real.pi : Real) : Complex) * Complex.I) *
        (((position * momentum : Real) : Complex))))
  momentumEigenvalueValueAt := fun momentum => -momentum
  positionBasisValueAt := fun _ _ => 0
  positionConditionalValueAt := fun _ _ => 0
  positionEigenvalueValueAt := fun position => position
  diracDeltaValueAt := fun _ => 0
  commutatorValue :=
    (1 : Complex) / (((2 * Real.pi : Real) : Complex) * Complex.I)
  diracDeltaDistributionActionAt := fun _ _ => 0
  positionBasisDistributionActionAt := fun _ _ => 0
  positionConditionalDistributionActionAt := fun _ _ => 0
  jointContinuumDistributionActionAt := fun _ => 0
  selectedJointDistributionTestFunction := fun _ _ => 1
  distributionalContinuumStateUsed := true
  idealContinuumStateSquareNormalizable := false
  finiteResolutionRegularizationSupplied := false

noncomputable def physicalDistributionalContinuumReadout :
    ConditionalWavefunctionFormulaReadout Unit where
  momentumConditionalState := ()
  positionConditionalState := ()
  selectedMomentumParameter := 1
  selectedPositionParameter := 0
  positionOffsetValue := 0
  planckConstantValue := 1
  jointWavefunctionValueAt := fun _ _ => 1
  firstBasisValueAt := fun _ _ => 1
  firstCoefficientValueAt := fun _ _ => 1
  secondBasisValueAt := fun _ _ => 1
  secondCoefficientValueAt := fun _ _ => 1
  seriesValue := fun summand => summand 0
  continuumIntegralValue := fun integrand => integrand 0
  momentumBasisValueAt := fun momentum position =>
    Complex.exp
      ((((2 * Real.pi : Real) : Complex) * Complex.I) *
        (((momentum * position : Real) : Complex)))
  momentumConditionalValueAt := fun momentum position =>
    Complex.exp
      (-((((2 * Real.pi : Real) : Complex) * Complex.I) *
        (((position * momentum : Real) : Complex))))
  momentumEigenvalueValueAt := fun momentum => -momentum
  positionBasisValueAt := fun _ _ => 1
  positionConditionalValueAt := fun _ _ => 1
  positionEigenvalueValueAt := fun position => position
  diracDeltaValueAt := fun _ => 1
  commutatorValue :=
    (1 : Complex) / (((2 * Real.pi : Real) : Complex) * Complex.I)
  diracDeltaDistributionActionAt := fun center testFunction =>
    testFunction center
  positionBasisDistributionActionAt := fun center testFunction =>
    testFunction center
  positionConditionalDistributionActionAt := fun center testFunction =>
    testFunction center
  jointContinuumDistributionActionAt := fun testFunction => testFunction 0 0
  selectedJointDistributionTestFunction := fun _ _ => 1
  distributionalContinuumStateUsed := true
  idealContinuumStateSquareNormalizable := false
  finiteResolutionRegularizationSupplied := false

noncomputable def negativePlanckConstantReadout :=
  { physicalDistributionalContinuumReadout with
    planckConstantValue := -1 }

noncomputable def erasedDeltaActionReadout :=
  { physicalDistributionalContinuumReadout with
    diracDeltaDistributionActionAt := fun _ _ => 0 }

noncomputable def erasedJointDistributionReadout :=
  { physicalDistributionalContinuumReadout with
    jointContinuumDistributionActionAt := fun _ => 0 }

noncomputable def falselyNormalizedIdealStateReadout :=
  { physicalDistributionalContinuumReadout with
    idealContinuumStateSquareNormalizable := true }

noncomputable def falselyRegularizedIdealStateReadout :=
  { physicalDistributionalContinuumReadout with
    finiteResolutionRegularizationSupplied := true }

theorem printed_equations_allow_zero_delta_action_and_zero_joint_distribution :
    zeroDistributionPrintedWavefunctionReadout.PrintedWavefunctionEquationsAt /\
      (forall coordinate,
        zeroDistributionPrintedWavefunctionReadout.diracDeltaValueAt
          coordinate = 0) /\
        (forall center testFunction,
          zeroDistributionPrintedWavefunctionReadout.diracDeltaDistributionActionAt
              center testFunction = 0) /\
          (forall testFunction,
            zeroDistributionPrintedWavefunctionReadout.jointContinuumDistributionActionAt
                testFunction = 0) /\
            Not zeroDistributionPrintedWavefunctionReadout.DistributionalContinuumSemanticsAt := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [ConditionalWavefunctionFormulaReadout.PrintedWavefunctionEquationsAt,
      ConditionalWavefunctionFormulaReadout.FormulaDomainAt,
      ConditionalWavefunctionFormulaReadout.EquationSevenFirstBasisExpansionAt,
      ConditionalWavefunctionFormulaReadout.EquationEightSecondBasisExpansionAt,
      ConditionalWavefunctionFormulaReadout.EquationNineCorrelatedContinuumStateAt,
      ConditionalWavefunctionFormulaReadout.EquationTenMomentumBasisAt,
      ConditionalWavefunctionFormulaReadout.EquationElevenMomentumExpansionAt,
      ConditionalWavefunctionFormulaReadout.EquationTwelveRemoteMomentumWavefunctionAt,
      ConditionalWavefunctionFormulaReadout.EquationThirteenRemoteMomentumEigenvalueAt,
      ConditionalWavefunctionFormulaReadout.EquationFourteenPositionBasisAt,
      ConditionalWavefunctionFormulaReadout.EquationFifteenPositionExpansionAt,
      ConditionalWavefunctionFormulaReadout.EquationSixteenRemotePositionWavefunctionAt,
      ConditionalWavefunctionFormulaReadout.EquationSeventeenRemotePositionEigenvalueAt,
      ConditionalWavefunctionFormulaReadout.EquationEighteenNoncommutatorAt,
      ConditionalWavefunctionFormulaReadout.phaseScale,
      zeroDistributionPrintedWavefunctionReadout]
  · intro coordinate
    rfl
  · intro center testFunction
    rfl
  · intro testFunction
    rfl
  · intro semantics
    have response := semantics.1 0 (fun _ => (1 : Complex))
    norm_num [zeroDistributionPrintedWavefunctionReadout] at response

theorem physical_distributional_readout_realizes_full_source_formula :
    physicalDistributionalContinuumReadout.SourceFormulaAt := by
  simp [ConditionalWavefunctionFormulaReadout.SourceFormulaAt,
    ConditionalWavefunctionFormulaReadout.FormulaDomainAt,
    ConditionalWavefunctionFormulaReadout.EquationSevenFirstBasisExpansionAt,
    ConditionalWavefunctionFormulaReadout.EquationEightSecondBasisExpansionAt,
    ConditionalWavefunctionFormulaReadout.EquationNineCorrelatedContinuumStateAt,
    ConditionalWavefunctionFormulaReadout.EquationTenMomentumBasisAt,
    ConditionalWavefunctionFormulaReadout.EquationElevenMomentumExpansionAt,
    ConditionalWavefunctionFormulaReadout.EquationTwelveRemoteMomentumWavefunctionAt,
    ConditionalWavefunctionFormulaReadout.EquationThirteenRemoteMomentumEigenvalueAt,
    ConditionalWavefunctionFormulaReadout.EquationFourteenPositionBasisAt,
    ConditionalWavefunctionFormulaReadout.EquationFifteenPositionExpansionAt,
    ConditionalWavefunctionFormulaReadout.EquationSixteenRemotePositionWavefunctionAt,
    ConditionalWavefunctionFormulaReadout.EquationSeventeenRemotePositionEigenvalueAt,
    ConditionalWavefunctionFormulaReadout.EquationEighteenNoncommutatorAt,
    ConditionalWavefunctionFormulaReadout.DistributionalContinuumSemanticsAt,
    ConditionalWavefunctionFormulaReadout.DiracDeltaSiftingAt,
    ConditionalWavefunctionFormulaReadout.PositionBasisDistributionActionAt,
    ConditionalWavefunctionFormulaReadout.PositionConditionalDistributionActionAt,
    ConditionalWavefunctionFormulaReadout.JointContinuumDistributionActionAt,
    ConditionalWavefunctionFormulaReadout.JointContinuumDistributionNontrivialAt,
    ConditionalWavefunctionFormulaReadout.DistributionalIdealizationScopeAt,
    ConditionalWavefunctionFormulaReadout.phaseScale,
    physicalDistributionalContinuumReadout]

theorem nonzero_planck_scale_need_not_be_physically_positive :
    negativePlanckConstantReadout.planckConstantValue ≠ 0 /\
      Not negativePlanckConstantReadout.FormulaDomainAt := by
  norm_num [ConditionalWavefunctionFormulaReadout.FormulaDomainAt,
    negativePlanckConstantReadout, physicalDistributionalContinuumReadout]

theorem delta_sifting_does_not_supply_nonzero_joint_distribution :
    erasedJointDistributionReadout.DiracDeltaSiftingAt /\
      Not erasedJointDistributionReadout.JointContinuumDistributionNontrivialAt := by
  simp [ConditionalWavefunctionFormulaReadout.DiracDeltaSiftingAt,
    ConditionalWavefunctionFormulaReadout.JointContinuumDistributionNontrivialAt,
    erasedJointDistributionReadout, physicalDistributionalContinuumReadout]

theorem nonzero_joint_distribution_does_not_supply_delta_sifting :
    erasedDeltaActionReadout.JointContinuumDistributionNontrivialAt /\
      Not erasedDeltaActionReadout.DiracDeltaSiftingAt := by
  constructor
  · norm_num
      [ConditionalWavefunctionFormulaReadout.JointContinuumDistributionNontrivialAt,
        erasedDeltaActionReadout, physicalDistributionalContinuumReadout]
  · intro sifting
    have response := sifting 0 (fun _ => (1 : Complex))
    norm_num [erasedDeltaActionReadout,
      physicalDistributionalContinuumReadout] at response

theorem distributional_state_declaration_does_not_imply_nonnormalizability :
    falselyNormalizedIdealStateReadout.distributionalContinuumStateUsed = true /\
      Not falselyNormalizedIdealStateReadout.DistributionalIdealizationScopeAt := by
  norm_num [ConditionalWavefunctionFormulaReadout.DistributionalIdealizationScopeAt,
    falselyNormalizedIdealStateReadout, physicalDistributionalContinuumReadout]

theorem ideal_distributional_state_does_not_supply_finite_resolution_regularization :
    physicalDistributionalContinuumReadout.DistributionalIdealizationScopeAt /\
      Not (physicalDistributionalContinuumReadout.finiteResolutionRegularizationSupplied =
        true) := by
  norm_num [ConditionalWavefunctionFormulaReadout.DistributionalIdealizationScopeAt,
    physicalDistributionalContinuumReadout]

theorem asserted_finite_resolution_regularization_changes_source_scope :
    falselyRegularizedIdealStateReadout.finiteResolutionRegularizationSupplied =
        true /\
      Not falselyRegularizedIdealStateReadout.DistributionalIdealizationScopeAt := by
  norm_num [ConditionalWavefunctionFormulaReadout.DistributionalIdealizationScopeAt,
    falselyRegularizedIdealStateReadout, physicalDistributionalContinuumReadout]

/--
With an uninterpreted continuum integral, the displayed equation alone permits
a zero product wave function. A separate nonfactorization calculation and
its physical admissibility conditions therefore cannot be silently omitted.
-/
theorem correlated_continuum_formula_without_nonfactorization_can_factor :
    wrongNamedConditionalWavefunctionReadout.FormulaDomainAt ∧
      (wrongNamedConditionalWavefunctionReadout
          |>.EquationNineCorrelatedContinuumStateAt) ∧
        ∃ firstWavefunction secondWavefunction : Real → Complex,
          ∀ firstPosition secondPosition,
            wrongNamedConditionalWavefunctionReadout.jointWavefunctionValueAt
                firstPosition secondPosition =
              firstWavefunction firstPosition *
                secondWavefunction secondPosition := by
  constructor
  · norm_num [ConditionalWavefunctionFormulaReadout.FormulaDomainAt,
      wrongNamedConditionalWavefunctionReadout]
  constructor
  · intro firstPosition secondPosition
    simp [wrongNamedConditionalWavefunctionReadout]
  · exact
      ⟨fun _ => 0, fun _ => 0, by
        intro firstPosition secondPosition
        simp [wrongNamedConditionalWavefunctionReadout]⟩

theorem named_conditional_wavefunction_output_does_not_retain_source_formulas :
    NamedConditionalWavefunctionOutputAt
        wrongNamedConditionalWavefunctionReadout /\
      Not wrongNamedConditionalWavefunctionReadout.SourceFormulaAt := by
  constructor
  · norm_num [NamedConditionalWavefunctionOutputAt,
      ConditionalWavefunctionFormulaReadout.FormulaDomainAt,
      wrongNamedConditionalWavefunctionReadout]
  · intro source
    rcases source with
      ⟨_domain, _equationSeven, _equationEight, _equationNine,
        _equationTen, _equationEleven, _equationTwelve,
        equationThirteen, _equationFourteen, _equationFifteen,
        _equationSixteen, _equationSeventeen, _equationEighteen,
        _distributional⟩
    have falseEquality := equationThirteen 1
    norm_num
      [ConditionalWavefunctionFormulaReadout.EquationThirteenRemoteMomentumEigenvalueAt,
        wrongNamedConditionalWavefunctionReadout] at falseEquality

structure ReducedEPRRealityCriterionModel where
  predictionProbability : Real
  disturbanceMagnitude : Real
  admissibleDisturbanceBound : Real

def certaintyButDisturbing : ReducedEPRRealityCriterionModel :=
  { predictionProbability := 1
    disturbanceMagnitude := 1
    admissibleDisturbanceBound := 0 }

def certaintyWithoutNonDisturbance :
    RealityCriterionContext Unit Unit Unit where
  predictableWithCertainty := fun _ _ _ =>
    certaintyButDisturbing.predictionProbability = 1
  leavesUndisturbed := fun _ _ _ =>
    certaintyButDisturbing.disturbanceMagnitude = 0
  physicallyAdmissible := fun _ _ =>
    certaintyButDisturbing.disturbanceMagnitude ≤
      certaintyButDisturbing.admissibleDisturbanceBound

theorem certainty_alone_does_not_apply_the_reality_criterion :
    certaintyWithoutNonDisturbance.predictableWithCertainty () () () ∧
      ¬certaintyWithoutNonDisturbance.leavesUndisturbed () () () ∧
        ¬certaintyWithoutNonDisturbance.physicallyAdmissible () () := by
  norm_num [certaintyWithoutNonDisturbance, certaintyButDisturbing]

def oneQuantityOnly :
    CompletenessContext Unit Bool Unit where
  physicallyAdmissible := fun quantity _ =>
    quantity = false ∨ quantity = true
  representedBy := fun _ quantity _ => quantity = false

theorem representing_one_quantity_does_not_make_description_complete :
    oneQuantityOnly.representedBy () false () ∧
      ¬oneQuantityOnly.CompleteAt () () := by
  constructor
  · rfl
  · intro complete
    have represented := complete.2 true (Or.inr rfl)
    cases represented

structure ReducedEPRSimultaneousRealityModel where
  commutatorMagnitude : Real
  firstRealityAssignmentCount : Nat
  secondRealityAssignmentCount : Nat

def quantitiesDoNotCommute
    (model : ReducedEPRSimultaneousRealityModel) : Prop :=
  model.commutatorMagnitude ≠ 0

def quantitiesAreSimultaneouslyReal
    (model : ReducedEPRSimultaneousRealityModel) : Prop :=
  0 < model.firstRealityAssignmentCount ∧
    0 < model.secondRealityAssignmentCount

def noncommutingWithTwoRealityAssignments :
    ReducedEPRSimultaneousRealityModel :=
  { commutatorMagnitude := 1
    firstRealityAssignmentCount := 1
    secondRealityAssignmentCount := 1 }

theorem noncommutation_alone_does_not_exclude_simultaneous_reality :
    quantitiesDoNotCommute noncommutingWithTwoRealityAssignments ∧
      quantitiesAreSimultaneouslyReal
        noncommutingWithTwoRealityAssignments := by
  norm_num [quantitiesDoNotCommute, quantitiesAreSimultaneouslyReal,
    noncommutingWithTwoRealityAssignments]

structure ReducedEPRSeparationModel where
  interactionStrength : Real
  jointStateCorrelationMagnitude : Real

def noLongerInteracting
    (model : ReducedEPRSeparationModel) : Prop :=
  model.interactionStrength = 0

def remoteCorrelationAvailable
    (model : ReducedEPRSeparationModel) : Prop :=
  0 < model.jointStateCorrelationMagnitude

def separatedWithoutCorrelation : ReducedEPRSeparationModel :=
  { interactionStrength := 0
    jointStateCorrelationMagnitude := 0 }

theorem absence_of_interaction_does_not_by_itself_supply_correlation :
    noLongerInteracting separatedWithoutCorrelation ∧
      ¬remoteCorrelationAvailable separatedWithoutCorrelation := by
  norm_num [noLongerInteracting, remoteCorrelationAvailable,
    separatedWithoutCorrelation]

end Countermodels

end CompletenessFramework

end PhysicsLogic.Papers.EPR1935
