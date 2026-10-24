import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Philosophy.Determination
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-Body Pairwise-Input Insufficiency

Thomas 1935 and Bedaque-Hammer-van Kolck 1998 independently expose the same
narrow obstruction. A two-body interaction is calibrated to selected
two-body data and used, without an independent short-distance three-body
ingredient, to construct a three-body description. A paper-local
short-distance calculation then makes the selected three-body prediction
unstable. If pairwise input were sufficient, the prediction would instead be
stable; the calculated instability therefore proves that the calibrated
pairwise input is insufficient for that three-body prediction.

The established endpoint is output-led: it stores exact selected semantics,
the calibrated pairwise-only setup, the actual instability, excluded
stability, and excluded pairwise sufficiency directly. The implication-valued
calculation and reductio bridges remain reconstructible route certificates.
Theory/model/world grounding requires the selected physical setup but none of
the three obstruction outputs.

The physical mechanisms and remedies remain paper-local. Thomas obtains an
unbounded three-body binding energy and no algebraically least energy in the
singular limit, and allows finite range, neutron-neutron repulsion, or a
symmetry restriction as alternatives. Bedaque-Hammer-van Kolck obtain a
nonunique cutoff-sensitive amplitude and introduce a running leading
three-body force. This module identifies neither pathology nor remedy. A
reduced boundary readout distinguishes calibration and instability, the
counted physical alternatives, actual remedy selection, and restored
two-cutoff prediction control without replacing either paper-local
calculation.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Philosophy.Determination
open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uSystem uPairwiseInput uObservable uRegime uTheory uWorld uDerivation

/--
Proof-free ordinary structure for explaining why calibrated pairwise input
fails to determine one stable three-body prediction. It retains the selected
pairwise-only setup, but no instability, excluded stability, insufficiency,
or paper-local derivation output.
-/
structure PairwiseThreeBodyObstructionConstraint
    (System : Type uSystem)
    (PairwiseInput : Type uPairwiseInput)
    (Observable : Type uObservable)
    (Regime : Type uRegime) where
  system : System
  pairwiseInput : PairwiseInput
  observable : Observable
  regime : Regime
  validAt : System → Regime → Prop
  pairwiseInputCalibratedAt :
    System → PairwiseInput → Regime → Prop
  threeBodyConstructionUsesOnlyPairwiseInputAt :
    System → PairwiseInput → Observable → Regime → Prop

/--
Source-sensitive refinement of the ordinary pairwise-only obstruction
constraint. It adds one typed paper-local derivation and its realization
relation without making provenance part of ordinary physical explanation.
-/
structure PairwiseThreeBodyObstructionSourceConstraint
    (System : Type uSystem)
    (PairwiseInput : Type uPairwiseInput)
    (Observable : Type uObservable)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  obstructionConstraint :
    PairwiseThreeBodyObstructionConstraint
      System PairwiseInput Observable Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

/--
The short-distance instability and its stable-prediction consequences, kept
distinct from the pairwise-only setup and paper-local derivation that explain
them.
-/
structure PairwiseThreeBodyInstabilityPhenomenon
    (System : Type uSystem)
    (PairwiseInput : Type uPairwiseInput)
    (Observable : Type uObservable)
    (Regime : Type uRegime) where
  system : System
  pairwiseInput : PairwiseInput
  observable : Observable
  regime : Regime
  pairwiseInputSufficientForAt :
    System → PairwiseInput → Observable → Regime → Prop
  stableThreeBodyPredictionAt :
    System → PairwiseInput → Observable → Regime → Prop
  shortDistanceInstabilityAt :
    System → PairwiseInput → Observable → Regime → Prop

/--
A reduced value readout for the boundary between a calibrated pairwise
three-body obstruction and a physical remedy. It retains calibration,
short-distance and prediction residuals, counts of finite-range, repulsive,
symmetry, and running-counterterm alternatives, actual selection, two
cutoffs and their predictions, and the residual in the proposed repair.
-/
structure ThreeBodyRemedyBoundaryReadout
    (System : Type uSystem)
    (PairwiseInput : Type uPairwiseInput)
    (Observable : Type uObservable)
    (Regime : Type uRegime) where
  system : System
  pairwiseInput : PairwiseInput
  observable : Observable
  regime : Regime
  twoBodyCalibrationResidualValue : Real
  shortDistanceScaleValue : Real
  instabilityMagnitudeValue : Real
  pairwisePredictionResidualValue : Real
  candidateRemedyCount : Nat
  finiteRangeRevisionCount : Nat
  repulsiveInteractionRevisionCount : Nat
  symmetryRevisionCount : Nat
  runningCountertermCount : Nat
  selectedRemedyCount : Nat
  firstCutoffValue : Real
  secondCutoffValue : Real
  firstPredictionValue : Real
  secondPredictionValue : Real
  remedyResidualValue : Real

namespace ThreeBodyRemedyBoundaryReadout

variable
  {System : Type uSystem}
  {PairwiseInput : Type uPairwiseInput}
  {Observable : Type uObservable}
  {Regime : Type uRegime}

def HasCalibratedPairwiseObstructionAt
    (readout :
      ThreeBodyRemedyBoundaryReadout
        System PairwiseInput Observable Regime) : Prop :=
  readout.twoBodyCalibrationResidualValue = 0 ∧
    0 < readout.shortDistanceScaleValue ∧
      0 < readout.instabilityMagnitudeValue ∧
        readout.pairwisePredictionResidualValue ≠ 0

def HasCandidateRemediesAt
    (readout :
      ThreeBodyRemedyBoundaryReadout
        System PairwiseInput Observable Regime) : Prop :=
  readout.HasCalibratedPairwiseObstructionAt ∧
    0 < readout.candidateRemedyCount ∧
      readout.candidateRemedyCount =
        readout.finiteRangeRevisionCount +
          readout.repulsiveInteractionRevisionCount +
            readout.symmetryRevisionCount + readout.runningCountertermCount

def HasUniqueSelectedRemedyAt
    (readout :
      ThreeBodyRemedyBoundaryReadout
        System PairwiseInput Observable Regime) : Prop :=
  readout.HasCandidateRemediesAt ∧
    readout.selectedRemedyCount = 1 ∧
      readout.selectedRemedyCount ≤ readout.candidateRemedyCount

def HasRunningCountertermControlAt
    (readout :
      ThreeBodyRemedyBoundaryReadout
        System PairwiseInput Observable Regime) : Prop :=
  readout.HasUniqueSelectedRemedyAt ∧
    readout.runningCountertermCount = 1 ∧
      0 < readout.firstCutoffValue ∧
        readout.firstCutoffValue < readout.secondCutoffValue ∧
          readout.firstPredictionValue = readout.secondPredictionValue ∧
            readout.remedyResidualValue = 0

end ThreeBodyRemedyBoundaryReadout

/--
Proof-free data selected from one pairwise-input test. Besides the four
physical indices, the model retains all six proposition-valued relation
families used by the shared reductio.
-/
structure ThreeBodyPairwiseInputModel
    (System : Type uSystem)
    (PairwiseInput : Type uPairwiseInput)
    (Observable : Type uObservable)
    (Regime : Type uRegime) where
  system : System
  pairwiseInput : PairwiseInput
  observable : Observable
  regime : Regime
  validAt : System → Regime → Prop
  pairwiseInputCalibratedAt :
    System → PairwiseInput → Regime → Prop
  threeBodyConstructionUsesOnlyPairwiseInputAt :
    System → PairwiseInput → Observable → Regime → Prop
  pairwiseInputSufficientForAt :
    System → PairwiseInput → Observable → Regime → Prop
  stableThreeBodyPredictionAt :
    System → PairwiseInput → Observable → Regime → Prop
  shortDistanceInstabilityAt :
    System → PairwiseInput → Observable → Regime → Prop

/-- The selected physical scope of one stable three-body prediction test. -/
structure StableThreeBodyPredictionCondition
    (System : Type uSystem) (Observable : Type uObservable)
    (Regime : Type uRegime) where
  system : System
  observable : Observable
  regime : Regime

structure ThreeBodyPairwiseInputTheory
    (Theory : Type uTheory)
    (System : Type uSystem)
    (PairwiseInput : Type uPairwiseInput)
    (Observable : Type uObservable)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    ThreeBodyPairwiseInputModel System PairwiseInput Observable Regime

structure ThreeBodyPairwiseInputWorld
    (World : Type uWorld)
    (System : Type uSystem)
    (PairwiseInput : Type uPairwiseInput)
    (Observable : Type uObservable)
    (Regime : Type uRegime) where
  world : World
  model :
    ThreeBodyPairwiseInputModel System PairwiseInput Observable Regime

inductive ThreeBodyPairwiseInputClaim where
  | selectedThreeBodyPairwiseInputSemantics
  | pairwiseSetup
  | instabilityCalculation
  | sufficiencyStabilityBridge
  | instabilityExclusionBridge
  | routeApplicable
  | shortDistanceInstability
  | stablePredictionExcluded
  | pairwiseInputInsufficient
  | establishedInsufficiency
deriving DecidableEq, Repr

/--
Explicit interpretation of the selected technical model in a paper-local
theory and represented physical system.
-/
structure ThreeBodyPairwiseInputInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (System : Type uSystem)
    (PairwiseInput : Type uPairwiseInput)
    (Observable : Type uObservable)
    (Regime : Type uRegime) where
  theoryUsesPairwiseInputModel :
    Theory →
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime →
      Prop
  pairwiseInputModelRepresentsWorld :
    ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime →
      World → Prop
  theoryClaim :
    Theory →
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime →
      ThreeBodyPairwiseInputClaim → Prop
  physicalClaim :
    World →
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime →
      ThreeBodyPairwiseInputClaim → Prop

/--
Shared semantics for the repeated obstruction. The exact two-body
calibration, three-body construction, stability criterion, and
short-distance pathology are supplied by paper-local adapters. The context
owns one selected system, pairwise input, observable, and regime.
-/
structure ThreeBodyPairwiseInputContext
    (System : Type uSystem)
    (PairwiseInput : Type uPairwiseInput)
    (Observable : Type uObservable)
    (Regime : Type uRegime) where
  selectedSystem : System
  selectedPairwiseInput : PairwiseInput
  selectedObservable : Observable
  selectedRegime : Regime
  validity : ValidityContext System Regime
  pairwiseInputCalibratedAt :
    System → PairwiseInput → Regime → Prop
  threeBodyConstructionUsesOnlyPairwiseInputAt :
    System → PairwiseInput → Observable → Regime → Prop
  pairwiseInputSufficientForAt :
    System → PairwiseInput → Observable → Regime → Prop
  stableThreeBodyPredictionAt :
    System → PairwiseInput → Observable → Regime → Prop
  shortDistanceInstabilityAt :
    System → PairwiseInput → Observable → Regime → Prop

namespace ThreeBodyPairwiseInputModel

variable
  {System : Type uSystem}
  {PairwiseInput : Type uPairwiseInput}
  {Observable : Type uObservable}
  {Regime : Type uRegime}

/--
The remedy readout describes the exact selected pairwise-input model and
retains its validity, calibration, pairwise-only construction,
short-distance instability, excluded stable prediction, and excluded
pairwise sufficiency. The quantitative obstruction is checked before any
candidate or selected remedy is admitted.
-/
def MatchesPairwiseInputModelAt
    (readout :
      ThreeBodyRemedyBoundaryReadout
        System PairwiseInput Observable Regime)
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime) : Prop :=
  readout.system = model.system ∧
    readout.pairwiseInput = model.pairwiseInput ∧
      readout.observable = model.observable ∧
        readout.regime = model.regime ∧
          model.validAt model.system model.regime ∧
            model.pairwiseInputCalibratedAt
                model.system model.pairwiseInput model.regime ∧
              model.threeBodyConstructionUsesOnlyPairwiseInputAt
                  model.system model.pairwiseInput model.observable
                    model.regime ∧
                model.shortDistanceInstabilityAt
                    model.system model.pairwiseInput model.observable
                      model.regime ∧
                  ¬model.stableThreeBodyPredictionAt
                    model.system model.pairwiseInput model.observable
                      model.regime ∧
                    ¬model.pairwiseInputSufficientForAt
                      model.system model.pairwiseInput model.observable
                        model.regime ∧
                      readout.HasCalibratedPairwiseObstructionAt

def PairwiseThreeBodySetup
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime) : Prop :=
  model.validAt model.system model.regime ∧
    model.pairwiseInputCalibratedAt
        model.system model.pairwiseInput model.regime ∧
      model.threeBodyConstructionUsesOnlyPairwiseInputAt
        model.system model.pairwiseInput model.observable model.regime

def ShortDistanceInstabilityCalculation
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime) : Prop :=
  model.PairwiseThreeBodySetup →
    model.shortDistanceInstabilityAt
      model.system model.pairwiseInput model.observable model.regime

/--
This bridge states what pairwise-input sufficiency would entail for the
selected three-body prediction. It remains separate from the instability
calculation.
-/
def PairwiseSufficiencyStabilityBridge
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime) : Prop :=
  model.PairwiseThreeBodySetup →
    model.pairwiseInputSufficientForAt
        model.system model.pairwiseInput model.observable model.regime →
      model.stableThreeBodyPredictionAt
        model.system model.pairwiseInput model.observable model.regime

/--
The paper-local pathology must exclude stability in the selected sense. This
keeps an unbounded energy distinct from a cutoff-sensitive amplitude.
-/
def InstabilityExcludesStability
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime) : Prop :=
  model.shortDistanceInstabilityAt
      model.system model.pairwiseInput model.observable model.regime →
    ¬model.stableThreeBodyPredictionAt
      model.system model.pairwiseInput model.observable model.regime

def TechnicalRouteApplicable
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime) : Prop :=
  model.PairwiseThreeBodySetup ∧
    model.ShortDistanceInstabilityCalculation ∧
      model.PairwiseSufficiencyStabilityBridge ∧
        model.InstabilityExcludesStability

/--
The complete inhabited pairwise-input obstruction, stated directly at one
selected system, pairwise input, observable, and regime. Unlike the
implication-valued calculation and reductio bridges, setup, instability,
excluded stability, and pairwise-input insufficiency all hold at one model.
-/
def NonvacuousThreeBodyPairwiseInputInsufficiencyAt
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime) : Prop :=
  model.validAt model.system model.regime ∧
    model.pairwiseInputCalibratedAt
        model.system model.pairwiseInput model.regime ∧
      model.threeBodyConstructionUsesOnlyPairwiseInputAt
          model.system model.pairwiseInput model.observable model.regime ∧
        model.shortDistanceInstabilityAt
            model.system model.pairwiseInput model.observable model.regime ∧
          ¬model.stableThreeBodyPredictionAt
            model.system model.pairwiseInput model.observable model.regime ∧
            ¬model.pairwiseInputSufficientForAt
              model.system model.pairwiseInput model.observable model.regime

/-- The ordinary pairwise-only constraint selected by one exact model. -/
def selectedPairwiseThreeBodyObstructionConstraint
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime) :
    PairwiseThreeBodyObstructionConstraint
      System PairwiseInput Observable Regime where
  system := model.system
  pairwiseInput := model.pairwiseInput
  observable := model.observable
  regime := model.regime
  validAt := model.validAt
  pairwiseInputCalibratedAt := model.pairwiseInputCalibratedAt
  threeBodyConstructionUsesOnlyPairwiseInputAt :=
    model.threeBodyConstructionUsesOnlyPairwiseInputAt

/-- The source-sensitive pairwise-only constraint selected by one model. -/
def selectedPairwiseThreeBodyObstructionSourceConstraint
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    PairwiseThreeBodyObstructionSourceConstraint
      System PairwiseInput Observable Regime Derivation where
  obstructionConstraint := model.selectedPairwiseThreeBodyObstructionConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The output-side instability phenomenon selected by one exact model. -/
def selectedPairwiseThreeBodyInstabilityPhenomenon
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime) :
    PairwiseThreeBodyInstabilityPhenomenon
      System PairwiseInput Observable Regime where
  system := model.system
  pairwiseInput := model.pairwiseInput
  observable := model.observable
  regime := model.regime
  pairwiseInputSufficientForAt := model.pairwiseInputSufficientForAt
  stableThreeBodyPredictionAt := model.stableThreeBodyPredictionAt
  shortDistanceInstabilityAt := model.shortDistanceInstabilityAt

/-- Direct occurrence of the selected instability and insufficiency. -/
def SelectedPairwiseThreeBodyInstabilityPhenomenonAt
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime) : Prop :=
  model.shortDistanceInstabilityAt
      model.system model.pairwiseInput model.observable model.regime ∧
    ¬model.stableThreeBodyPredictionAt
        model.system model.pairwiseInput model.observable model.regime ∧
      ¬model.pairwiseInputSufficientForAt
        model.system model.pairwiseInput model.observable model.regime

/-- The system, observable, and regime selected for the stability test. -/
def selectedStablePredictionCondition
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime) :
    StableThreeBodyPredictionCondition System Observable Regime where
  system := model.system
  observable := model.observable
  regime := model.regime

/-!
The selected pairwise input is a reduced description of the complete
pairwise-only three-body model. An admissible full description must be exactly
the selected model, lie in the selected physical scope, realize its calibrated
pairwise-only setup, and supply a stable prediction. Exact model selection is
intentional: this neutral projection tests existence of a stable completion at
the paper-selected input and does not manufacture Thomas-style or cutoff-style
alternative full descriptions.
-/
def toStablePredictionDeterminationContext
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime) :
    DeterminationContext
      (ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime)
      PairwiseInput
      (StableThreeBodyPredictionCondition System Observable Regime) where
  reduce := fun candidate => candidate.pairwiseInput
  admissible := fun candidate condition =>
    candidate = model ∧
      condition = model.selectedStablePredictionCondition ∧
        candidate.PairwiseThreeBodySetup ∧
          candidate.stableThreeBodyPredictionAt
            candidate.system candidate.pairwiseInput candidate.observable
              candidate.regime

/--
Direct failure of substantive stable-prediction determination. The selected
pairwise-only setup is inhabited, but its selected model is not stable, so
the corresponding admissible full-description domain is empty and the
pairwise reduction does not determine a stable full model.
-/
def DirectStablePredictionDeterminationFailureAt
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime) : Prop :=
  let determination := model.toStablePredictionDeterminationContext
  let condition := model.selectedStablePredictionCondition
  model.PairwiseThreeBodySetup ∧
    ¬model.stableThreeBodyPredictionAt
      model.system model.pairwiseInput model.observable model.regime ∧
      ¬determination.AdmissibleDomainInhabitedAt condition ∧
        ¬determination.ReducedDeterminesFullAt condition

theorem pairwise_only_instability_refutes_stable_prediction_determination
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime)
    (setup : model.PairwiseThreeBodySetup)
    (notStable :
      ¬model.stableThreeBodyPredictionAt
        model.system model.pairwiseInput model.observable model.regime) :
    model.DirectStablePredictionDeterminationFailureAt := by
  let determination := model.toStablePredictionDeterminationContext
  let condition := model.selectedStablePredictionCondition
  have noAdmissible :
      ¬determination.AdmissibleDomainInhabitedAt condition := by
    rintro ⟨candidate, candidateAdmissible⟩
    rcases candidateAdmissible with
      ⟨candidateIsSelected, _conditionIsSelected, _candidateSetup,
        candidateStable⟩
    subst candidate
    exact notStable candidateStable
  refine ⟨setup, notStable, noAdmissible, ?_⟩
  intro determines
  exact noAdmissible determines.1

theorem nonvacuous_pairwise_obstruction_refutes_stable_prediction_determination
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime)
    (result : model.NonvacuousThreeBodyPairwiseInputInsufficiencyAt) :
    model.DirectStablePredictionDeterminationFailureAt :=
  model.pairwise_only_instability_refutes_stable_prediction_determination
    ⟨result.1, result.2.1, result.2.2.1⟩ result.2.2.2.2.1

theorem stable_pairwise_only_model_realizes_selected_prediction_determination
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime)
    (setup : model.PairwiseThreeBodySetup)
    (stable :
      model.stableThreeBodyPredictionAt
        model.system model.pairwiseInput model.observable model.regime) :
    model.toStablePredictionDeterminationContext.ReducedDeterminesFullAt
      model.selectedStablePredictionCondition := by
  constructor
  · exact ⟨model, rfl, rfl, setup, stable⟩
  · intro left right leftAdmissible rightAdmissible _sameReduced
    exact leftAdmissible.1.trans rightAdmissible.1.symm

end ThreeBodyPairwiseInputModel

namespace ThreeBodyPairwiseInputContext

variable
  {System : Type uSystem}
  {PairwiseInput : Type uPairwiseInput}
  {Observable : Type uObservable}
  {Regime : Type uRegime}
  (context :
    ThreeBodyPairwiseInputContext
      System PairwiseInput Observable Regime)

def modelAt
    (system : System)
    (pairwiseInput : PairwiseInput)
    (observable : Observable)
    (regime : Regime) :
    ThreeBodyPairwiseInputModel
      System PairwiseInput Observable Regime :=
  {
    system := system
    pairwiseInput := pairwiseInput
    observable := observable
    regime := regime
    validAt := context.validity.validAt
    pairwiseInputCalibratedAt := context.pairwiseInputCalibratedAt
    threeBodyConstructionUsesOnlyPairwiseInputAt :=
      context.threeBodyConstructionUsesOnlyPairwiseInputAt
    pairwiseInputSufficientForAt := context.pairwiseInputSufficientForAt
    stableThreeBodyPredictionAt := context.stableThreeBodyPredictionAt
    shortDistanceInstabilityAt := context.shortDistanceInstabilityAt
  }

/--
The unique pairwise-input model fixed by the context's selected system,
pairwise input, observable, and regime.
-/
def selectedModel :
    ThreeBodyPairwiseInputModel
      System PairwiseInput Observable Regime :=
  context.modelAt
    context.selectedSystem context.selectedPairwiseInput
      context.selectedObservable context.selectedRegime

/--
The selected model retains exactly the context's six route-defining relation
families at its four context-owned physical indices. Selection is not
reconstructed from a candidate model.
-/
def SelectedThreeBodyPairwiseInputSemanticsAt
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime) : Prop :=
  model = context.selectedModel

def PairwiseThreeBodySetupAt
    (_context :
      ThreeBodyPairwiseInputContext
        System PairwiseInput Observable Regime)
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime) : Prop :=
  model.PairwiseThreeBodySetup

/--
The complete selected input boundary for grounding a pairwise-only three-body
model. It fixes the exact context-owned model and requires validity, pairwise
calibration, and a pairwise-only three-body construction. Instability,
excluded stability, and excluded pairwise sufficiency remain outside it.
-/
def SelectedPairwiseThreeBodySetupAt
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime) : Prop :=
  context.SelectedThreeBodyPairwiseInputSemanticsAt model ∧
    context.PairwiseThreeBodySetupAt model

def ShortDistanceInstabilityCalculationAt
    (_context :
      ThreeBodyPairwiseInputContext
        System PairwiseInput Observable Regime)
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime) : Prop :=
  model.ShortDistanceInstabilityCalculation

def PairwiseSufficiencyStabilityBridgeAt
    (_context :
      ThreeBodyPairwiseInputContext
        System PairwiseInput Observable Regime)
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime) : Prop :=
  model.PairwiseSufficiencyStabilityBridge

def InstabilityExcludesStabilityAt
    (_context :
      ThreeBodyPairwiseInputContext
        System PairwiseInput Observable Regime)
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime) : Prop :=
  model.InstabilityExcludesStability

def PairwiseInputInsufficiencyRouteApplicableAt
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime) : Prop :=
  context.SelectedThreeBodyPairwiseInputSemanticsAt model ∧
    model.TechnicalRouteApplicable

/-!
The complete reductio route is the ordinary explanatory constraint. The
selected instability and pairwise-input insufficiency are not explanatory
premises, and paper provenance is retained only by the source-sensitive
refinement below. Neither an established endpoint nor a proposed remedy is an
explanatory premise.
-/
def toStructuralExplanationContext
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime) :
    StructuralExplanationContext
      (ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime)
      (PairwiseThreeBodyObstructionConstraint
        System PairwiseInput Observable Regime)
      (PairwiseThreeBodyInstabilityPhenomenon
        System PairwiseInput Observable Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedPairwiseThreeBodyObstructionConstraint ∧
        regime = model.regime ∧
          context.PairwiseInputInsufficiencyRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedPairwiseThreeBodyInstabilityPhenomenon ∧
        regime = model.regime ∧
          candidate.SelectedPairwiseThreeBodyInstabilityPhenomenonAt

/-- Ordinary route explanation of the selected instability and insufficiency. -/
def DirectStructuralPairwiseInputInsufficiencyExplanationAt
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime) : Prop :=
  (context.toStructuralExplanationContext model)
    |>.StructurallyExplains model
      model.selectedPairwiseThreeBodyInstabilityPhenomenon model.regime

def toSourceSensitiveStructuralExplanationContext
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime)
      (PairwiseThreeBodyObstructionSourceConstraint
        System PairwiseInput Observable Regime Derivation)
      (PairwiseThreeBodyInstabilityPhenomenon
        System PairwiseInput Observable Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedPairwiseThreeBodyObstructionSourceConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedPairwiseThreeBodyObstructionConstraint
                regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/-- Source-sensitive explanation of the selected instability and insufficiency. -/
def DirectSourceStructuralPairwiseInputInsufficiencyExplanationAt
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedPairwiseThreeBodyInstabilityPhenomenon model.regime

def EstablishedThreeBodyPairwiseInputInsufficiencyAt
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime) : Prop :=
  context.SelectedThreeBodyPairwiseInputSemanticsAt model ∧
    model.NonvacuousThreeBodyPairwiseInputInsufficiencyAt

theorem established_insufficiency_iff_selected_and_nonvacuous
    {model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime} :
    context.EstablishedThreeBodyPairwiseInputInsufficiencyAt model ↔
      context.SelectedThreeBodyPairwiseInputSemanticsAt model ∧
        model.NonvacuousThreeBodyPairwiseInputInsufficiencyAt := by
  rfl

def PairwiseInputClaimHoldsAt
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime)
    (claim : ThreeBodyPairwiseInputClaim) : Prop :=
  match claim with
  | .selectedThreeBodyPairwiseInputSemantics =>
      context.SelectedThreeBodyPairwiseInputSemanticsAt model
  | .pairwiseSetup =>
      context.PairwiseThreeBodySetupAt model
  | .instabilityCalculation =>
      context.ShortDistanceInstabilityCalculationAt model
  | .sufficiencyStabilityBridge =>
      context.PairwiseSufficiencyStabilityBridgeAt model
  | .instabilityExclusionBridge =>
      context.InstabilityExcludesStabilityAt model
  | .routeApplicable =>
      context.PairwiseInputInsufficiencyRouteApplicableAt model
  | .shortDistanceInstability =>
      model.shortDistanceInstabilityAt
        model.system model.pairwiseInput model.observable model.regime
  | .stablePredictionExcluded =>
      ¬model.stableThreeBodyPredictionAt
        model.system model.pairwiseInput model.observable model.regime
  | .pairwiseInputInsufficient =>
      ¬model.pairwiseInputSufficientForAt
        model.system model.pairwiseInput model.observable model.regime
  | .establishedInsufficiency =>
      context.EstablishedThreeBodyPairwiseInputInsufficiencyAt model

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ThreeBodyPairwiseInputInterpretation
        Theory World System PairwiseInput Observable Regime) :
    TheoryModelContext
      (ThreeBodyPairwiseInputWorld
        World System PairwiseInput Observable Regime)
      (ThreeBodyPairwiseInputTheory
        Theory System PairwiseInput Observable Regime)
      (ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime)
  ThreeBodyPairwiseInputClaim Unit where
  modelOf model theory :=
    theory.model = model ∧
      context.SelectedPairwiseThreeBodySetupAt model ∧
        interpretation.theoryUsesPairwiseInputModel theory.theory model
  represents model world _scope :=
    world.model = model ∧
      context.SelectedPairwiseThreeBodySetupAt model ∧
        interpretation.pairwiseInputModelRepresentsWorld model world.world
  modelEntails model claim _scope :=
    context.SelectedThreeBodyPairwiseInputSemanticsAt model ∧
      context.PairwiseInputClaimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesPairwiseInputModel theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.pairwiseInputModelRepresentsWorld world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def pairwiseTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime) :
    ThreeBodyPairwiseInputTheory
      Theory System PairwiseInput Observable Regime :=
  ⟨theory, model⟩

def pairwiseWorldAt
    {World : Type uWorld}
    (world : World)
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime) :
    ThreeBodyPairwiseInputWorld
      World System PairwiseInput Observable Regime :=
  ⟨world, model⟩

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ThreeBodyPairwiseInputInterpretation
        Theory World System PairwiseInput Observable Regime)
    (theory : Theory)
    (world : World)
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime) : Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (pairwiseTheoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (pairwiseWorldAt world model) ()

def TheoryModelGroundedThreeBodyPairwiseInputInsufficiencyAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ThreeBodyPairwiseInputInterpretation
        Theory World System PairwiseInput Observable Regime)
    (theory : Theory)
    (world : World)
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime) : Prop :=
  context.EstablishedThreeBodyPairwiseInputInsufficiencyAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_calculation_and_bridges_make_route_applicable
    {model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime}
    (selected :
      context.SelectedThreeBodyPairwiseInputSemanticsAt model)
    (setup : context.PairwiseThreeBodySetupAt model)
    (calculation : context.ShortDistanceInstabilityCalculationAt model)
    (sufficiency : context.PairwiseSufficiencyStabilityBridgeAt model)
    (exclusion : context.InstabilityExcludesStabilityAt model) :
    context.PairwiseInputInsufficiencyRouteApplicableAt model :=
  ⟨selected, setup, calculation, sufficiency, exclusion⟩

theorem applicable_route_establishes_pairwise_input_insufficiency
    {model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime}
    (applicable :
      context.PairwiseInputInsufficiencyRouteApplicableAt model) :
    context.EstablishedThreeBodyPairwiseInputInsufficiencyAt model := by
  rcases applicable with
    ⟨selected, setup, calculation, sufficiency, exclusion⟩
  have instability := calculation setup
  have notStable := exclusion instability
  have insufficient :
      ¬model.pairwiseInputSufficientForAt
        model.system model.pairwiseInput model.observable model.regime := by
    intro pairwiseSufficient
    exact notStable (sufficiency setup pairwiseSufficient)
  exact
    ⟨selected,
      setup.1, setup.2.1, setup.2.2,
      instability, notStable, insufficient⟩

/--
The complete source route directly exhibits instability, excluded stability,
and pairwise-input insufficiency without passing through the established
endpoint.
-/
theorem applicable_route_exhibits_pairwise_input_instability_phenomenon
    {model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime}
    (applicable :
      context.PairwiseInputInsufficiencyRouteApplicableAt model) :
    model.SelectedPairwiseThreeBodyInstabilityPhenomenonAt := by
  rcases applicable with
    ⟨_selected, setup, calculation, sufficiency, exclusion⟩
  have instability := calculation setup
  have notStable := exclusion instability
  have insufficient :
      ¬model.pairwiseInputSufficientForAt
        model.system model.pairwiseInput model.observable model.regime := by
    intro pairwiseSufficient
    exact notStable (sufficiency setup pairwiseSufficient)
  exact ⟨instability, notStable, insufficient⟩

/--
The applicable reductio yields ordinary structural explanation without
consuming the established shared endpoint.
-/
theorem
    applicable_route_realizes_structural_pairwise_input_insufficiency
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime)
    (applicable :
      context.PairwiseInputInsufficiencyRouteApplicableAt model) :
    context.DirectStructuralPairwiseInputInsufficiencyExplanationAt
      model := by
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toStructuralExplanationContext model)
      model model.selectedPairwiseThreeBodyObstructionConstraint
      model.selectedPairwiseThreeBodyInstabilityPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨selectedCandidate, _selectedConstraint, _selectedRegime,
        candidateRoute⟩
    subst candidate
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_pairwise_input_instability_phenomenon
            candidateRoute⟩

/--
An independently realized source derivation and applicable reductio yield
source-sensitive explanation without consuming the established endpoint.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_pairwise_input_insufficiency
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.PairwiseInputInsufficiencyRouteApplicableAt model) :
    context.DirectSourceStructuralPairwiseInputInsufficiencyExplanationAt
      model sourceDerivation derivationObtains := by
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toSourceSensitiveStructuralExplanationContext
        model sourceDerivation derivationObtains)
      model
      (model.selectedPairwiseThreeBodyObstructionSourceConstraint
        sourceDerivation derivationObtains)
      model.selectedPairwiseThreeBodyInstabilityPhenomenon model.regime
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, applicable⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨selectedCandidate, _sourceConstraint, _sourceRegime,
        _sourceRealized, _sameCandidate, _ordinaryConstraint,
          _ordinaryRegime, candidateRoute⟩
    subst candidate
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_pairwise_input_instability_phenomenon
            candidateRoute⟩

/-- Source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_pairwise_input_insufficiency_explanation_exposes_derivation
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralPairwiseInputInsufficiencyExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary explanation. -/
theorem
    source_structural_pairwise_input_insufficiency_explanation_entails_ordinary_explanation
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralPairwiseInputInsufficiencyExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralPairwiseInputInsufficiencyExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have ordinarySatisfies := satisfies.2.2.2.2
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toStructuralExplanationContext model)
      model model.selectedPairwiseThreeBodyObstructionConstraint
      model.selectedPairwiseThreeBodyInstabilityPhenomenon model.regime
  · exact ordinarySatisfies
  · intro candidate candidateSatisfies
    rcases candidateSatisfies with
      ⟨selectedCandidate, _constraint, _regime, candidateRoute⟩
    subst candidate
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_pairwise_input_instability_phenomenon
            candidateRoute⟩

/-- Structural explanation entails the selected obstruction phenomenon. -/
theorem structural_explanation_entails_pairwise_input_instability_phenomenon
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime)
    (explanation :
      context.DirectStructuralPairwiseInputInsufficiencyExplanationAt
        model) :
    model.SelectedPairwiseThreeBodyInstabilityPhenomenonAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model)
      model model.selectedPairwiseThreeBodyInstabilityPhenomenon
        model.regime explanation
  exact obtains.2.2.2

/--
An established shared obstruction exposes one actual selected model whose
pairwise setup, short-distance instability, excluded stability, and
pairwise-input insufficiency all hold directly.
-/
theorem established_insufficiency_exhibits_nonvacuous_pairwise_input_obstruction
    {model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime}
    (established :
      context.EstablishedThreeBodyPairwiseInputInsufficiencyAt model) :
    model.NonvacuousThreeBodyPairwiseInputInsufficiencyAt :=
  established.2

theorem established_insufficiency_refutes_stable_prediction_determination
    {model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime}
    (established :
      context.EstablishedThreeBodyPairwiseInputInsufficiencyAt model) :
    model.DirectStablePredictionDeterminationFailureAt :=
  model
    |>.nonvacuous_pairwise_obstruction_refutes_stable_prediction_determination
      established.2

theorem established_insufficiency_exposes_selected_semantics
    {model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime}
    (established :
      context.EstablishedThreeBodyPairwiseInputInsufficiencyAt model) :
    context.SelectedThreeBodyPairwiseInputSemanticsAt model :=
  established.1

theorem established_insufficiency_exposes_setup
    {model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime}
    (established :
      context.EstablishedThreeBodyPairwiseInputInsufficiencyAt model) :
    context.PairwiseThreeBodySetupAt model :=
  ⟨established.2.1, established.2.2.1, established.2.2.2.1⟩

theorem established_insufficiency_exposes_complete_route
    {model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime}
    (established :
      context.EstablishedThreeBodyPairwiseInputInsufficiencyAt model) :
    context.PairwiseInputInsufficiencyRouteApplicableAt model := by
  rcases established with
    ⟨selected,
      ⟨valid, calibrated, pairwiseOnly, instability, notStable,
        insufficient⟩⟩
  have setup : context.PairwiseThreeBodySetupAt model :=
    ⟨valid, calibrated, pairwiseOnly⟩
  have calculation : context.ShortDistanceInstabilityCalculationAt model :=
    fun _setup => instability
  have sufficiency : context.PairwiseSufficiencyStabilityBridgeAt model :=
    fun _setup sufficient => False.elim (insufficient sufficient)
  have exclusion : context.InstabilityExcludesStabilityAt model :=
    fun _instability stable => notStable stable
  exact ⟨selected, setup, calculation, sufficiency, exclusion⟩

theorem established_insufficiency_exposes_obstruction
    {model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime}
    (established :
      context.EstablishedThreeBodyPairwiseInputInsufficiencyAt model) :
    model.shortDistanceInstabilityAt
        model.system model.pairwiseInput model.observable model.regime ∧
      ¬model.stableThreeBodyPredictionAt
          model.system model.pairwiseInput model.observable model.regime ∧
        ¬model.pairwiseInputSufficientForAt
          model.system model.pairwiseInput model.observable model.regime :=
  ⟨established.2.2.2.2.1, established.2.2.2.2.2.1,
    established.2.2.2.2.2.2⟩

theorem established_insufficiency_realizes_every_shared_claim
    {model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime}
    (established :
      context.EstablishedThreeBodyPairwiseInputInsufficiencyAt model) :
    ∀ claim, context.PairwiseInputClaimHoldsAt model claim := by
  have route := context.established_insufficiency_exposes_complete_route
    established
  rcases established with
    ⟨selected,
      ⟨valid, calibrated, pairwiseOnly, instability, notStable,
        insufficient⟩⟩
  intro claim
  cases claim with
  | selectedThreeBodyPairwiseInputSemantics => exact selected
  | pairwiseSetup => exact ⟨valid, calibrated, pairwiseOnly⟩
  | instabilityCalculation => exact route.2.2.1
  | sufficiencyStabilityBridge => exact route.2.2.2.1
  | instabilityExclusionBridge => exact route.2.2.2.2
  | routeApplicable => exact route
  | shortDistanceInstability => exact instability
  | stablePredictionExcluded => exact notStable
  | pairwiseInputInsufficient => exact insufficient
  | establishedInsufficiency =>
      exact
        ⟨selected, valid, calibrated, pairwiseOnly,
          instability, notStable, insufficient⟩

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ThreeBodyPairwiseInputInterpretation
        Theory World System PairwiseInput Observable Regime)
    (theory : Theory)
    (world : World)
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime)
    (setup : context.SelectedPairwiseThreeBodySetupAt model)
    (theoryUses :
      interpretation.theoryUsesPairwiseInputModel theory model)
    (represents :
      interpretation.pairwiseInputModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.PairwiseInputClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.PairwiseInputClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  constructor
  · constructor
    · exact ⟨rfl, setup, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, setup, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion.2⟩

theorem established_result_and_grounding_establish_grounded_result
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ThreeBodyPairwiseInputInterpretation
        Theory World System PairwiseInput Observable Regime)
    (theory : Theory)
    (world : World)
    (model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime)
    (established :
      context.EstablishedThreeBodyPairwiseInputInsufficiencyAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedThreeBodyPairwiseInputInsufficiencyAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_insufficiency_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ThreeBodyPairwiseInputInterpretation
        Theory World System PairwiseInput Observable Regime}
    {theory : Theory}
    {world : World}
    {model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime}
    (grounded :
      context.TheoryModelGroundedThreeBodyPairwiseInputInsufficiencyAt
        interpretation theory world model) :
    context.PairwiseInputInsufficiencyRouteApplicableAt model :=
  context.established_insufficiency_exposes_complete_route grounded.1

theorem grounded_insufficiency_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ThreeBodyPairwiseInputInterpretation
        Theory World System PairwiseInput Observable Regime}
    {theory : Theory}
    {world : World}
    {model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime}
    (grounded :
      context.TheoryModelGroundedThreeBodyPairwiseInputInsufficiencyAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_insufficiency_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ThreeBodyPairwiseInputInterpretation
        Theory World System PairwiseInput Observable Regime}
    {theory : Theory}
    {world : World}
    {model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime}
    (grounded :
      context.TheoryModelGroundedThreeBodyPairwiseInputInsufficiencyAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails
          (pairwiseTheoryAt theory model) claim ()) ∧
        (context.toTheoryModelContext interpretation
          |>.trueIn
            (pairwiseWorldAt world model) claim ()) := by
  intro claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨context.established_insufficiency_exposes_selected_semantics
        grounded.1,
      context.established_insufficiency_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (pairwiseTheoryAt theory model)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (pairwiseWorldAt world model)
        claim () modelConclusion grounded.2.2⟩

theorem grounded_result_transfers_established_claim_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ThreeBodyPairwiseInputInterpretation
        Theory World System PairwiseInput Observable Regime}
    {theory : Theory}
    {world : World}
    {model :
      ThreeBodyPairwiseInputModel
        System PairwiseInput Observable Regime}
    (grounded :
      context.TheoryModelGroundedThreeBodyPairwiseInputInsufficiencyAt
        interpretation theory world model) :
    interpretation.theoryClaim
        theory model .establishedInsufficiency ∧
      interpretation.physicalClaim
        world model .establishedInsufficiency := by
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model .establishedInsufficiency () :=
    ⟨context.established_insufficiency_exposes_selected_semantics
        grounded.1,
      grounded.1⟩
  have theoryConclusion :=
    model_conclusion_transfers_to_theory_through_soundness_bridge
      (context.toTheoryModelContext interpretation)
      model (pairwiseTheoryAt theory model)
      .establishedInsufficiency () modelConclusion grounded.2.1
  have worldConclusion :=
    model_conclusion_transfers_to_world_through_representation_bridge
      (context.toTheoryModelContext interpretation)
      model (pairwiseWorldAt world model)
      .establishedInsufficiency () modelConclusion grounded.2.2
  exact ⟨theoryConclusion.2, worldConclusion.2⟩

namespace Countermodels

def setupWithoutInstability :
    ThreeBodyPairwiseInputContext Unit Unit Unit Unit where
  selectedSystem := ()
  selectedPairwiseInput := ()
  selectedObservable := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  pairwiseInputCalibratedAt := fun _ _ _ => True
  threeBodyConstructionUsesOnlyPairwiseInputAt := fun _ _ _ _ => True
  pairwiseInputSufficientForAt := fun _ _ _ _ => True
  stableThreeBodyPredictionAt := fun _ _ _ _ => True
  shortDistanceInstabilityAt := fun _ _ _ _ => False

def setupWithoutInstabilityModel :
    ThreeBodyPairwiseInputModel Unit Unit Unit Unit :=
  setupWithoutInstability.selectedModel

theorem calibrated_pairwise_setup_does_not_supply_instability :
    setupWithoutInstability.PairwiseThreeBodySetupAt
        setupWithoutInstabilityModel ∧
      ¬setupWithoutInstabilityModel.shortDistanceInstabilityAt
        setupWithoutInstabilityModel.system
          setupWithoutInstabilityModel.pairwiseInput
            setupWithoutInstabilityModel.observable
              setupWithoutInstabilityModel.regime := by
  exact ⟨⟨trivial, trivial, trivial⟩, id⟩

def declaredInsufficiencyWithStablePrediction :
    ThreeBodyPairwiseInputContext Unit Unit Unit Unit :=
  { setupWithoutInstability with
    pairwiseInputSufficientForAt := fun _ _ _ _ => False }

def declaredInsufficiencyWithStablePredictionModel :
    ThreeBodyPairwiseInputModel Unit Unit Unit Unit :=
  declaredInsufficiencyWithStablePrediction.selectedModel

/--
An opaque failure of the technical sufficiency relation does not by itself
refute determination. With an actual calibrated pairwise-only setup and stable
selected prediction, the admissible full-description domain is inhabited and
the selected reduction determines its exact full model.
-/
theorem declared_pairwise_insufficiency_without_stability_failure_does_not_refute_determination :
    (¬declaredInsufficiencyWithStablePredictionModel.pairwiseInputSufficientForAt
        declaredInsufficiencyWithStablePredictionModel.system
        declaredInsufficiencyWithStablePredictionModel.pairwiseInput
        declaredInsufficiencyWithStablePredictionModel.observable
        declaredInsufficiencyWithStablePredictionModel.regime) ∧
      (declaredInsufficiencyWithStablePredictionModel
        |>.toStablePredictionDeterminationContext
        |>.AdmissibleDomainInhabitedAt
          (declaredInsufficiencyWithStablePredictionModel
            |>.selectedStablePredictionCondition)) ∧
        (declaredInsufficiencyWithStablePredictionModel
          |>.toStablePredictionDeterminationContext
          |>.ReducedDeterminesFullAt
            (declaredInsufficiencyWithStablePredictionModel
              |>.selectedStablePredictionCondition)) := by
  have setup :
      declaredInsufficiencyWithStablePredictionModel.PairwiseThreeBodySetup :=
    ⟨trivial, trivial, trivial⟩
  have stable :
      declaredInsufficiencyWithStablePredictionModel
        |>.stableThreeBodyPredictionAt
          declaredInsufficiencyWithStablePredictionModel.system
          declaredInsufficiencyWithStablePredictionModel.pairwiseInput
          declaredInsufficiencyWithStablePredictionModel.observable
          declaredInsufficiencyWithStablePredictionModel.regime :=
    trivial
  have determines :=
    declaredInsufficiencyWithStablePredictionModel
      |>.stable_pairwise_only_model_realizes_selected_prediction_determination
        setup stable
  exact ⟨id, determines.1, determines⟩

def vacuousBridgesWithoutSetup :
    ThreeBodyPairwiseInputContext Unit Unit Unit Unit where
  selectedSystem := ()
  selectedPairwiseInput := ()
  selectedObservable := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => False }
  pairwiseInputCalibratedAt := fun _ _ _ => False
  threeBodyConstructionUsesOnlyPairwiseInputAt := fun _ _ _ _ => False
  pairwiseInputSufficientForAt := fun _ _ _ _ => False
  stableThreeBodyPredictionAt := fun _ _ _ _ => False
  shortDistanceInstabilityAt := fun _ _ _ _ => False

def vacuousBridgesWithoutSetupModel :
    ThreeBodyPairwiseInputModel Unit Unit Unit Unit :=
  vacuousBridgesWithoutSetup.selectedModel

theorem implication_valued_bridges_without_setup_are_not_applicable :
    vacuousBridgesWithoutSetup.ShortDistanceInstabilityCalculationAt
        vacuousBridgesWithoutSetupModel ∧
      vacuousBridgesWithoutSetup.PairwiseSufficiencyStabilityBridgeAt
        vacuousBridgesWithoutSetupModel ∧
      vacuousBridgesWithoutSetup.InstabilityExcludesStabilityAt
        vacuousBridgesWithoutSetupModel ∧
      ¬(vacuousBridgesWithoutSetup
        |>.PairwiseInputInsufficiencyRouteApplicableAt
          vacuousBridgesWithoutSetupModel) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro setup
    exact False.elim (setup.1)
  · intro setup
    exact False.elim (setup.1)
  · intro instability
    exact False.elim instability
  · intro applicable
    exact applicable.2.1.1

/--
All three implication-valued bridges can hold with a false setup, so they do
not by themselves exhibit a direct three-body pairwise-input obstruction.
-/
theorem implication_valued_bridges_without_setup_are_not_directly_nonvacuous :
    vacuousBridgesWithoutSetup.ShortDistanceInstabilityCalculationAt
        vacuousBridgesWithoutSetupModel ∧
      vacuousBridgesWithoutSetup.PairwiseSufficiencyStabilityBridgeAt
        vacuousBridgesWithoutSetupModel ∧
        vacuousBridgesWithoutSetup.InstabilityExcludesStabilityAt
          vacuousBridgesWithoutSetupModel ∧
          ¬(vacuousBridgesWithoutSetupModel
            |>.NonvacuousThreeBodyPairwiseInputInsufficiencyAt) ∧
            ¬(vacuousBridgesWithoutSetup
              |>.EstablishedThreeBodyPairwiseInputInsufficiencyAt
                vacuousBridgesWithoutSetupModel) := by
  refine
    ⟨implication_valued_bridges_without_setup_are_not_applicable.1,
      implication_valued_bridges_without_setup_are_not_applicable.2.1,
      implication_valued_bridges_without_setup_are_not_applicable.2.2.1,
      ?_, ?_⟩
  · intro nonvacuous
    exact nonvacuous.1
  · intro established
    exact established.2.1

def completeTechnicalRoute :
    ThreeBodyPairwiseInputContext Unit Unit Unit Unit where
  selectedSystem := ()
  selectedPairwiseInput := ()
  selectedObservable := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  pairwiseInputCalibratedAt := fun _ _ _ => True
  threeBodyConstructionUsesOnlyPairwiseInputAt := fun _ _ _ _ => True
  pairwiseInputSufficientForAt := fun _ _ _ _ => False
  stableThreeBodyPredictionAt := fun _ _ _ _ => False
  shortDistanceInstabilityAt := fun _ _ _ _ => True

def completeTechnicalRouteModel :
    ThreeBodyPairwiseInputModel Unit Unit Unit Unit :=
  completeTechnicalRoute.selectedModel

noncomputable def pairwiseObstructionWithoutSelectedRemedy :
    ThreeBodyRemedyBoundaryReadout Unit Unit Unit Unit where
  system := ()
  pairwiseInput := ()
  observable := ()
  regime := ()
  twoBodyCalibrationResidualValue := 0
  shortDistanceScaleValue := 1
  instabilityMagnitudeValue := 1
  pairwisePredictionResidualValue := 1
  candidateRemedyCount := 2
  finiteRangeRevisionCount := 1
  repulsiveInteractionRevisionCount := 0
  symmetryRevisionCount := 0
  runningCountertermCount := 1
  selectedRemedyCount := 0
  firstCutoffValue := 1
  secondCutoffValue := 2
  firstPredictionValue := 0
  secondPredictionValue := 1
  remedyResidualValue := 1

theorem pairwise_insufficiency_does_not_select_a_unique_remedy :
    (completeTechnicalRoute
        |>.EstablishedThreeBodyPairwiseInputInsufficiencyAt
          completeTechnicalRouteModel) ∧
      ThreeBodyPairwiseInputModel.MatchesPairwiseInputModelAt
          pairwiseObstructionWithoutSelectedRemedy
            completeTechnicalRouteModel ∧
        pairwiseObstructionWithoutSelectedRemedy.HasCandidateRemediesAt ∧
          ¬pairwiseObstructionWithoutSelectedRemedy.HasUniqueSelectedRemedyAt := by
  have setup :
      completeTechnicalRoute.PairwiseThreeBodySetupAt
        completeTechnicalRouteModel :=
    ⟨trivial, trivial, trivial⟩
  have applicable :
      completeTechnicalRoute
        |>.PairwiseInputInsufficiencyRouteApplicableAt
          completeTechnicalRouteModel :=
    ⟨rfl, setup,
      fun _ => trivial,
      fun _ sufficient => False.elim sufficient,
      fun _ stable => stable⟩
  refine
    ⟨completeTechnicalRoute
      |>.applicable_route_establishes_pairwise_input_insufficiency
        applicable, ?_, ?_, ?_⟩
  · norm_num [ThreeBodyPairwiseInputModel.MatchesPairwiseInputModelAt,
      ThreeBodyRemedyBoundaryReadout.HasCalibratedPairwiseObstructionAt,
      pairwiseObstructionWithoutSelectedRemedy,
      completeTechnicalRouteModel, completeTechnicalRoute,
      ThreeBodyPairwiseInputContext.selectedModel,
      ThreeBodyPairwiseInputContext.modelAt]
  · norm_num [ThreeBodyRemedyBoundaryReadout.HasCandidateRemediesAt,
      ThreeBodyRemedyBoundaryReadout.HasCalibratedPairwiseObstructionAt,
      pairwiseObstructionWithoutSelectedRemedy]
  · norm_num [ThreeBodyRemedyBoundaryReadout.HasUniqueSelectedRemedyAt,
      pairwiseObstructionWithoutSelectedRemedy]

noncomputable def pairwiseObstructionWithRunningCountertermControl :
    ThreeBodyRemedyBoundaryReadout Unit Unit Unit Unit where
  system := ()
  pairwiseInput := ()
  observable := ()
  regime := ()
  twoBodyCalibrationResidualValue := 0
  shortDistanceScaleValue := 1
  instabilityMagnitudeValue := 1
  pairwisePredictionResidualValue := 1
  candidateRemedyCount := 1
  finiteRangeRevisionCount := 0
  repulsiveInteractionRevisionCount := 0
  symmetryRevisionCount := 0
  runningCountertermCount := 1
  selectedRemedyCount := 1
  firstCutoffValue := 1
  secondCutoffValue := 2
  firstPredictionValue := 1
  secondPredictionValue := 1
  remedyResidualValue := 0

/--
A diagnosed pairwise obstruction is compatible with a selected running
three-body counterterm and a restored two-cutoff low-energy prediction.
-/
theorem pairwise_insufficiency_can_support_running_counterterm_control :
    (completeTechnicalRoute
        |>.EstablishedThreeBodyPairwiseInputInsufficiencyAt
          completeTechnicalRouteModel) ∧
      ThreeBodyPairwiseInputModel.MatchesPairwiseInputModelAt
          pairwiseObstructionWithRunningCountertermControl
            completeTechnicalRouteModel ∧
        pairwiseObstructionWithRunningCountertermControl.HasRunningCountertermControlAt := by
  refine
    ⟨pairwise_insufficiency_does_not_select_a_unique_remedy.1, ?_, ?_⟩
  · norm_num [ThreeBodyPairwiseInputModel.MatchesPairwiseInputModelAt,
      ThreeBodyRemedyBoundaryReadout.HasCalibratedPairwiseObstructionAt,
      pairwiseObstructionWithRunningCountertermControl,
      completeTechnicalRouteModel, completeTechnicalRoute,
      ThreeBodyPairwiseInputContext.selectedModel,
      ThreeBodyPairwiseInputContext.modelAt]
  · norm_num [ThreeBodyRemedyBoundaryReadout.HasRunningCountertermControlAt,
      ThreeBodyRemedyBoundaryReadout.HasUniqueSelectedRemedyAt,
      ThreeBodyRemedyBoundaryReadout.HasCandidateRemediesAt,
      ThreeBodyRemedyBoundaryReadout.HasCalibratedPairwiseObstructionAt,
      pairwiseObstructionWithRunningCountertermControl]

/--
Even the complete output-led obstruction and ordinary explanation do not
reconstruct a missing paper-local derivation.
-/
theorem
    complete_pairwise_input_outputs_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    (completeTechnicalRoute
      |>.EstablishedThreeBodyPairwiseInputInsufficiencyAt
        completeTechnicalRouteModel) ∧
      (completeTechnicalRoute
        |>.DirectStructuralPairwiseInputInsufficiencyExplanationAt
          completeTechnicalRouteModel) ∧
        ¬(completeTechnicalRoute
          |>.DirectSourceStructuralPairwiseInputInsufficiencyExplanationAt
            completeTechnicalRouteModel () (fun _ : Unit => False)) := by
  have established :=
    pairwise_insufficiency_does_not_select_a_unique_remedy.1
  have route :=
    completeTechnicalRoute
      |>.established_insufficiency_exposes_complete_route established
  have ordinary :=
    completeTechnicalRoute
      |>.applicable_route_realizes_structural_pairwise_input_insufficiency
        completeTechnicalRouteModel route
  refine ⟨established, ordinary, ?_⟩
  intro sourceExplanation
  exact
    completeTechnicalRoute
      |>.source_structural_pairwise_input_insufficiency_explanation_exposes_derivation
        completeTechnicalRouteModel sourceExplanation

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def theoryRejectsEstablishedResult :
    ThreeBodyPairwiseInputInterpretation
      TestTheory TestWorld Unit Unit Unit Unit where
  theoryUsesPairwiseInputModel := fun _ _ => True
  pairwiseInputModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    match claim with
    | .establishedInsufficiency => False
    | _ => True
  physicalClaim := fun _ _ _ => True

theorem completed_technical_route_does_not_supply_theory_model_grounding :
    let model :
        ThreeBodyPairwiseInputModel Unit Unit Unit Unit :=
      completeTechnicalRouteModel
    (completeTechnicalRoute
        |>.EstablishedThreeBodyPairwiseInputInsufficiencyAt model) ∧
      ¬completeTechnicalRoute.TheoryModelGroundingAt
        theoryRejectsEstablishedResult .selected .selected model := by
  let model :
      ThreeBodyPairwiseInputModel Unit Unit Unit Unit :=
    completeTechnicalRouteModel
  have setup :
      completeTechnicalRoute.PairwiseThreeBodySetupAt model :=
    ⟨trivial, trivial, trivial⟩
  have applicable :
      completeTechnicalRoute
        |>.PairwiseInputInsufficiencyRouteApplicableAt model :=
    ⟨rfl, setup,
      fun _ => trivial,
      fun _ sufficient => False.elim sufficient,
      fun _ stable => stable⟩
  have established :=
    completeTechnicalRoute
      |>.applicable_route_establishes_pairwise_input_insufficiency
        applicable
  refine ⟨established, ?_⟩
  intro grounding
  have transferred :=
    grounding.1.2 .establishedInsufficiency ⟨rfl, established⟩
  exact transferred.2

def declaredPairwiseClaimsInterpretation :
    ThreeBodyPairwiseInputInterpretation
      TestTheory TestWorld Unit Unit Unit Unit where
  theoryUsesPairwiseInputModel := fun _ _ => True
  pairwiseInputModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def declaredGroundingWithoutPairwiseRoute :
    setupWithoutInstability.TheoryModelGroundingAt
      declaredPairwiseClaimsInterpretation
      .selected .selected setupWithoutInstabilityModel := by
  apply
    setupWithoutInstability
      |>.theory_model_inputs_establish_grounding
        declaredPairwiseClaimsInterpretation
        .selected .selected setupWithoutInstabilityModel
  · exact ⟨rfl, ⟨trivial, trivial, trivial⟩⟩
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_pairwise_route :
    setupWithoutInstability.TheoryModelGroundingAt
        declaredPairwiseClaimsInterpretation
        .selected .selected setupWithoutInstabilityModel ∧
      ¬(setupWithoutInstability
        |>.PairwiseInputInsufficiencyRouteApplicableAt
          setupWithoutInstabilityModel) := by
  refine ⟨declaredGroundingWithoutPairwiseRoute, ?_⟩
  intro route
  exact route.2.2.1 route.2.1

theorem
    setup_bounded_grounding_does_not_exhibit_nonvacuous_pairwise_obstruction :
    setupWithoutInstability.TheoryModelGroundingAt
        declaredPairwiseClaimsInterpretation
        .selected .selected setupWithoutInstabilityModel ∧
      ¬(setupWithoutInstabilityModel
        |>.NonvacuousThreeBodyPairwiseInputInsufficiencyAt) ∧
      ¬(setupWithoutInstability
        |>.EstablishedThreeBodyPairwiseInputInsufficiencyAt
          setupWithoutInstabilityModel) := by
  refine ⟨declaredGroundingWithoutPairwiseRoute, ?_⟩
  have noDirect :
      ¬(setupWithoutInstabilityModel
        |>.NonvacuousThreeBodyPairwiseInputInsufficiencyAt) := by
    intro direct
    exact direct.2.2.2.1
  exact ⟨noDirect, fun established => noDirect established.2⟩

theorem theory_and_world_pairwise_claims_do_not_reconstruct_route :
    let semantics :=
      setupWithoutInstability.toTheoryModelContext
        declaredPairwiseClaimsInterpretation
    let theory :=
      pairwiseTheoryAt TestTheory.selected setupWithoutInstabilityModel
    let world :=
      pairwiseWorldAt TestWorld.selected setupWithoutInstabilityModel
    (∀ claim, semantics.theoryEntails theory claim ()) ∧
      (∀ claim, semantics.trueIn world claim ()) ∧
        ¬(setupWithoutInstability
          |>.EstablishedThreeBodyPairwiseInputInsufficiencyAt
            setupWithoutInstabilityModel) := by
  dsimp
  constructor
  · intro _claim
    exact ⟨trivial, trivial⟩
  · constructor
    · intro _claim
      exact ⟨trivial, trivial⟩
    · intro established
      exact established.2.2.2.2.1

def selectedPairwiseInputContext :
    ThreeBodyPairwiseInputContext Bool Bool Bool Bool where
  selectedSystem := false
  selectedPairwiseInput := false
  selectedObservable := false
  selectedRegime := false
  validity :=
    { validAt := fun system regime =>
        system = false ∧ regime = false }
  pairwiseInputCalibratedAt := fun system pairwiseInput regime =>
    system = false ∧ pairwiseInput = false ∧ regime = false
  threeBodyConstructionUsesOnlyPairwiseInputAt :=
    fun system pairwiseInput observable regime =>
      system = false ∧ pairwiseInput = false ∧ observable = false ∧
        regime = false
  pairwiseInputSufficientForAt :=
    fun system pairwiseInput observable regime =>
      system = true ∧ pairwiseInput = false ∧ observable = false ∧
        regime = false
  stableThreeBodyPredictionAt :=
    fun system pairwiseInput observable regime =>
      system = true ∧ pairwiseInput = false ∧ observable = false ∧
        regime = false
  shortDistanceInstabilityAt :=
    fun system pairwiseInput observable regime =>
      system = false ∧ pairwiseInput = false ∧ observable = false ∧
        regime = false

def selectedPairwiseInputModel :
    ThreeBodyPairwiseInputModel Bool Bool Bool Bool :=
  selectedPairwiseInputContext.selectedModel

def changedSystemModel :
    ThreeBodyPairwiseInputModel Bool Bool Bool Bool :=
  { selectedPairwiseInputModel with system := true }

def changedPairwiseInputModel :
    ThreeBodyPairwiseInputModel Bool Bool Bool Bool :=
  { selectedPairwiseInputModel with pairwiseInput := true }

def changedObservableModel :
    ThreeBodyPairwiseInputModel Bool Bool Bool Bool :=
  { selectedPairwiseInputModel with observable := true }

def changedRegimeModel :
    ThreeBodyPairwiseInputModel Bool Bool Bool Bool :=
  { selectedPairwiseInputModel with regime := true }

def changedValidityModel :
    ThreeBodyPairwiseInputModel Bool Bool Bool Bool :=
  { selectedPairwiseInputModel with validAt := fun _ _ => False }

def changedCalibrationModel :
    ThreeBodyPairwiseInputModel Bool Bool Bool Bool :=
  {
    selectedPairwiseInputModel with
    pairwiseInputCalibratedAt := fun _ _ _ => False
  }

def changedPairwiseConstructionModel :
    ThreeBodyPairwiseInputModel Bool Bool Bool Bool :=
  {
    selectedPairwiseInputModel with
    threeBodyConstructionUsesOnlyPairwiseInputAt := fun _ _ _ _ => False
  }

def changedSufficiencyModel :
    ThreeBodyPairwiseInputModel Bool Bool Bool Bool :=
  {
    selectedPairwiseInputModel with
    pairwiseInputSufficientForAt := fun _ _ _ _ => True
  }

def changedStabilityModel :
    ThreeBodyPairwiseInputModel Bool Bool Bool Bool :=
  {
    selectedPairwiseInputModel with
    stableThreeBodyPredictionAt := fun _ _ _ _ => True
  }

def changedInstabilityModel :
    ThreeBodyPairwiseInputModel Bool Bool Bool Bool :=
  {
    selectedPairwiseInputModel with
    shortDistanceInstabilityAt := fun _ _ _ _ => False
  }

/--
The retained Bool model has a calibrated pairwise-only setup and an actual
short-distance instability. Its selected sufficiency and stability claims
are false, while an off-route system witnesses that the two relation families
are nonempty and coincide away from the selected reductio.
-/
theorem selected_pairwise_input_model_has_nonvacuous_insufficiency_route :
    (selectedPairwiseInputContext
      |>.EstablishedThreeBodyPairwiseInputInsufficiencyAt
        selectedPairwiseInputModel) ∧
      ∃ system,
        system ≠ selectedPairwiseInputModel.system ∧
          selectedPairwiseInputModel.pairwiseInputSufficientForAt
              system selectedPairwiseInputModel.pairwiseInput
              selectedPairwiseInputModel.observable
              selectedPairwiseInputModel.regime ∧
            selectedPairwiseInputModel.stableThreeBodyPredictionAt
              system selectedPairwiseInputModel.pairwiseInput
              selectedPairwiseInputModel.observable
              selectedPairwiseInputModel.regime := by
  constructor
  · have setup : selectedPairwiseInputModel.PairwiseThreeBodySetup := by
      simp [selectedPairwiseInputModel, selectedPairwiseInputContext,
        ThreeBodyPairwiseInputContext.selectedModel,
        ThreeBodyPairwiseInputContext.modelAt,
        ThreeBodyPairwiseInputModel.PairwiseThreeBodySetup]
    have calculation :
        selectedPairwiseInputModel.ShortDistanceInstabilityCalculation := by
      intro _
      simp [selectedPairwiseInputModel, selectedPairwiseInputContext,
        ThreeBodyPairwiseInputContext.selectedModel,
        ThreeBodyPairwiseInputContext.modelAt]
    have stabilityBridge :
        selectedPairwiseInputModel.PairwiseSufficiencyStabilityBridge := by
      intro _ sufficient
      simp [selectedPairwiseInputModel, selectedPairwiseInputContext,
        ThreeBodyPairwiseInputContext.selectedModel,
        ThreeBodyPairwiseInputContext.modelAt] at sufficient
    have exclusion :
        selectedPairwiseInputModel.InstabilityExcludesStability := by
      intro _ stable
      simp [selectedPairwiseInputModel, selectedPairwiseInputContext,
        ThreeBodyPairwiseInputContext.selectedModel,
        ThreeBodyPairwiseInputContext.modelAt] at stable
    have route :
        selectedPairwiseInputContext
          |>.PairwiseInputInsufficiencyRouteApplicableAt
            selectedPairwiseInputModel :=
      ⟨rfl, setup, calculation, stabilityBridge, exclusion⟩
    exact
      selectedPairwiseInputContext
        |>.applicable_route_establishes_pairwise_input_insufficiency route
  · refine ⟨true, ?_⟩
    simp [selectedPairwiseInputModel, selectedPairwiseInputContext,
      ThreeBodyPairwiseInputContext.selectedModel,
      ThreeBodyPairwiseInputContext.modelAt]

/--
Every selected physical index changes a predicate consumed by the technical
route, independently of exact whole-model equality.
-/
theorem all_four_selected_pairwise_input_indices_are_semantically_active :
    (selectedPairwiseInputModel.validAt
        selectedPairwiseInputModel.system selectedPairwiseInputModel.regime ∧
      ¬changedSystemModel.validAt
        changedSystemModel.system changedSystemModel.regime) ∧
    (selectedPairwiseInputModel.pairwiseInputCalibratedAt
        selectedPairwiseInputModel.system
        selectedPairwiseInputModel.pairwiseInput
        selectedPairwiseInputModel.regime ∧
      ¬changedPairwiseInputModel.pairwiseInputCalibratedAt
        changedPairwiseInputModel.system
        changedPairwiseInputModel.pairwiseInput
        changedPairwiseInputModel.regime) ∧
    (selectedPairwiseInputModel.threeBodyConstructionUsesOnlyPairwiseInputAt
        selectedPairwiseInputModel.system
        selectedPairwiseInputModel.pairwiseInput
        selectedPairwiseInputModel.observable
        selectedPairwiseInputModel.regime ∧
      ¬changedObservableModel.threeBodyConstructionUsesOnlyPairwiseInputAt
        changedObservableModel.system changedObservableModel.pairwiseInput
        changedObservableModel.observable changedObservableModel.regime) ∧
    (selectedPairwiseInputModel.validAt
        selectedPairwiseInputModel.system selectedPairwiseInputModel.regime ∧
      ¬changedRegimeModel.validAt
        changedRegimeModel.system changedRegimeModel.regime) := by
  simp [selectedPairwiseInputModel, selectedPairwiseInputContext,
    changedSystemModel, changedPairwiseInputModel, changedObservableModel,
    changedRegimeModel, ThreeBodyPairwiseInputContext.selectedModel,
    ThreeBodyPairwiseInputContext.modelAt]

/-- Every retained relation family changes a route-used truth value. -/
theorem all_six_pairwise_input_relation_families_change_route_semantics :
    (selectedPairwiseInputModel.validAt false false ∧
      ¬changedValidityModel.validAt false false) ∧
    (selectedPairwiseInputModel.pairwiseInputCalibratedAt false false false ∧
      ¬changedCalibrationModel.pairwiseInputCalibratedAt false false false) ∧
    (selectedPairwiseInputModel.threeBodyConstructionUsesOnlyPairwiseInputAt
        false false false false ∧
      ¬(changedPairwiseConstructionModel
        |>.threeBodyConstructionUsesOnlyPairwiseInputAt
          false false false false)) ∧
    (¬selectedPairwiseInputModel.pairwiseInputSufficientForAt
        false false false false ∧
      changedSufficiencyModel.pairwiseInputSufficientForAt
        false false false false) ∧
    (¬selectedPairwiseInputModel.stableThreeBodyPredictionAt
        false false false false ∧
      changedStabilityModel.stableThreeBodyPredictionAt
        false false false false) ∧
    (selectedPairwiseInputModel.shortDistanceInstabilityAt
        false false false false ∧
      ¬changedInstabilityModel.shortDistanceInstabilityAt
        false false false false) := by
  simp [selectedPairwiseInputModel, selectedPairwiseInputContext,
    changedValidityModel, changedCalibrationModel,
    changedPairwiseConstructionModel, changedSufficiencyModel,
    changedStabilityModel, changedInstabilityModel,
    ThreeBodyPairwiseInputContext.selectedModel,
    ThreeBodyPairwiseInputContext.modelAt]

theorem selected_pairwise_input_indices_are_distinct :
    selectedPairwiseInputContext.SelectedThreeBodyPairwiseInputSemanticsAt
        selectedPairwiseInputModel ∧
      (¬(selectedPairwiseInputContext
        |>.SelectedThreeBodyPairwiseInputSemanticsAt changedSystemModel)) ∧
      (¬(selectedPairwiseInputContext
        |>.SelectedThreeBodyPairwiseInputSemanticsAt
          changedPairwiseInputModel)) ∧
      (¬(selectedPairwiseInputContext
        |>.SelectedThreeBodyPairwiseInputSemanticsAt changedObservableModel)) ∧
      ¬(selectedPairwiseInputContext
        |>.SelectedThreeBodyPairwiseInputSemanticsAt changedRegimeModel) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg (fun model => model.system) selected
    simp [changedSystemModel, selectedPairwiseInputModel,
      selectedPairwiseInputContext,
      ThreeBodyPairwiseInputContext.selectedModel,
      ThreeBodyPairwiseInputContext.modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.pairwiseInput) selected
    simp [changedPairwiseInputModel, selectedPairwiseInputModel,
      selectedPairwiseInputContext,
      ThreeBodyPairwiseInputContext.selectedModel,
      ThreeBodyPairwiseInputContext.modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.observable) selected
    simp [changedObservableModel, selectedPairwiseInputModel,
      selectedPairwiseInputContext,
      ThreeBodyPairwiseInputContext.selectedModel,
      ThreeBodyPairwiseInputContext.modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.regime) selected
    simp [changedRegimeModel, selectedPairwiseInputModel,
      selectedPairwiseInputContext,
      ThreeBodyPairwiseInputContext.selectedModel,
      ThreeBodyPairwiseInputContext.modelAt] at changed

theorem selected_pairwise_input_relations_are_not_semantically_inert :
    (¬selectedPairwiseInputContext.SelectedThreeBodyPairwiseInputSemanticsAt
        changedValidityModel) ∧
      (¬selectedPairwiseInputContext.SelectedThreeBodyPairwiseInputSemanticsAt
        changedCalibrationModel) ∧
      (¬selectedPairwiseInputContext.SelectedThreeBodyPairwiseInputSemanticsAt
        changedPairwiseConstructionModel) ∧
      (¬selectedPairwiseInputContext.SelectedThreeBodyPairwiseInputSemanticsAt
        changedSufficiencyModel) ∧
      (¬selectedPairwiseInputContext.SelectedThreeBodyPairwiseInputSemanticsAt
        changedStabilityModel) ∧
      (¬selectedPairwiseInputContext.SelectedThreeBodyPairwiseInputSemanticsAt
        changedInstabilityModel) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have atFalse :=
      congrArg (fun model => model.validAt false false) selected
    simp [changedValidityModel, selectedPairwiseInputModel,
      selectedPairwiseInputContext,
      ThreeBodyPairwiseInputContext.selectedModel,
      ThreeBodyPairwiseInputContext.modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.pairwiseInputCalibratedAt false false false)
        selected
    simp [changedCalibrationModel, selectedPairwiseInputModel,
      selectedPairwiseInputContext,
      ThreeBodyPairwiseInputContext.selectedModel,
      ThreeBodyPairwiseInputContext.modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.threeBodyConstructionUsesOnlyPairwiseInputAt
            false false false false)
        selected
    simp [changedPairwiseConstructionModel, selectedPairwiseInputModel,
      selectedPairwiseInputContext,
      ThreeBodyPairwiseInputContext.selectedModel,
      ThreeBodyPairwiseInputContext.modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.pairwiseInputSufficientForAt false false false false)
        selected
    simp [changedSufficiencyModel, selectedPairwiseInputModel,
      selectedPairwiseInputContext,
      ThreeBodyPairwiseInputContext.selectedModel,
      ThreeBodyPairwiseInputContext.modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.stableThreeBodyPredictionAt false false false false)
        selected
    simp [changedStabilityModel, selectedPairwiseInputModel,
      selectedPairwiseInputContext,
      ThreeBodyPairwiseInputContext.selectedModel,
      ThreeBodyPairwiseInputContext.modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.shortDistanceInstabilityAt false false false false)
        selected
    simp [changedInstabilityModel, selectedPairwiseInputModel,
      selectedPairwiseInputContext,
      ThreeBodyPairwiseInputContext.selectedModel,
      ThreeBodyPairwiseInputContext.modelAt] at atFalse

theorem selected_pairwise_input_indices_and_relations_are_not_semantically_inert :
    (selectedPairwiseInputContext.SelectedThreeBodyPairwiseInputSemanticsAt
        selectedPairwiseInputModel ∧
      (¬(selectedPairwiseInputContext
        |>.SelectedThreeBodyPairwiseInputSemanticsAt changedSystemModel)) ∧
      (¬(selectedPairwiseInputContext
        |>.SelectedThreeBodyPairwiseInputSemanticsAt
          changedPairwiseInputModel)) ∧
      (¬(selectedPairwiseInputContext
        |>.SelectedThreeBodyPairwiseInputSemanticsAt changedObservableModel)) ∧
      ¬(selectedPairwiseInputContext
        |>.SelectedThreeBodyPairwiseInputSemanticsAt changedRegimeModel)) ∧
    ((¬selectedPairwiseInputContext.SelectedThreeBodyPairwiseInputSemanticsAt
        changedValidityModel) ∧
      (¬selectedPairwiseInputContext.SelectedThreeBodyPairwiseInputSemanticsAt
        changedCalibrationModel) ∧
      (¬selectedPairwiseInputContext.SelectedThreeBodyPairwiseInputSemanticsAt
        changedPairwiseConstructionModel) ∧
      (¬selectedPairwiseInputContext.SelectedThreeBodyPairwiseInputSemanticsAt
        changedSufficiencyModel) ∧
      (¬selectedPairwiseInputContext.SelectedThreeBodyPairwiseInputSemanticsAt
        changedStabilityModel) ∧
      (¬selectedPairwiseInputContext.SelectedThreeBodyPairwiseInputSemanticsAt
        changedInstabilityModel)) :=
  ⟨selected_pairwise_input_indices_are_distinct,
    selected_pairwise_input_relations_are_not_semantically_inert⟩

theorem selected_pairwise_input_model_realizes_nonvacuous_direct_insufficiency :
    selectedPairwiseInputModel
      |>.NonvacuousThreeBodyPairwiseInputInsufficiencyAt := by
  simp [ThreeBodyPairwiseInputModel.NonvacuousThreeBodyPairwiseInputInsufficiencyAt,
    selectedPairwiseInputModel, selectedPairwiseInputContext,
    ThreeBodyPairwiseInputContext.selectedModel,
    ThreeBodyPairwiseInputContext.modelAt]

inductive SelectedThreeBodyPairwiseInputIndex where
  | system
  | pairwiseInput
  | observable
  | regime
deriving DecidableEq, Repr

def mutateSelectedThreeBodyPairwiseInputIndex :
    SelectedThreeBodyPairwiseInputIndex →
      ThreeBodyPairwiseInputModel Bool Bool Bool Bool
  | .system => changedSystemModel
  | .pairwiseInput => changedPairwiseInputModel
  | .observable => changedObservableModel
  | .regime => changedRegimeModel

inductive ThreeBodyPairwiseInputRetainedFamily where
  | validity
  | calibration
  | pairwiseConstruction
  | sufficiency
  | stability
  | instability
deriving DecidableEq, Repr

def mutateThreeBodyPairwiseInputRetainedFamily :
    ThreeBodyPairwiseInputRetainedFamily →
      ThreeBodyPairwiseInputModel Bool Bool Bool Bool
  | .validity => changedValidityModel
  | .calibration => changedCalibrationModel
  | .pairwiseConstruction => changedPairwiseConstructionModel
  | .sufficiency => changedSufficiencyModel
  | .stability => changedStabilityModel
  | .instability => changedInstabilityModel

theorem all_four_selected_pairwise_input_indices_change_direct_semantics
    (index : SelectedThreeBodyPairwiseInputIndex) :
    (selectedPairwiseInputModel
        |>.NonvacuousThreeBodyPairwiseInputInsufficiencyAt) ∧
      ¬((mutateSelectedThreeBodyPairwiseInputIndex index)
        |>.NonvacuousThreeBodyPairwiseInputInsufficiencyAt) := by
  refine
    ⟨selected_pairwise_input_model_realizes_nonvacuous_direct_insufficiency,
      ?_⟩
  cases index <;>
    simp [mutateSelectedThreeBodyPairwiseInputIndex,
      changedSystemModel, changedPairwiseInputModel, changedObservableModel,
      changedRegimeModel,
      ThreeBodyPairwiseInputModel.NonvacuousThreeBodyPairwiseInputInsufficiencyAt,
      selectedPairwiseInputModel, selectedPairwiseInputContext,
      ThreeBodyPairwiseInputContext.selectedModel,
      ThreeBodyPairwiseInputContext.modelAt]

theorem all_six_pairwise_input_relation_families_change_direct_semantics
    (family : ThreeBodyPairwiseInputRetainedFamily) :
    (selectedPairwiseInputModel
        |>.NonvacuousThreeBodyPairwiseInputInsufficiencyAt) ∧
      ¬((mutateThreeBodyPairwiseInputRetainedFamily family)
        |>.NonvacuousThreeBodyPairwiseInputInsufficiencyAt) := by
  refine
    ⟨selected_pairwise_input_model_realizes_nonvacuous_direct_insufficiency,
      ?_⟩
  cases family <;>
    simp [mutateThreeBodyPairwiseInputRetainedFamily,
      changedValidityModel, changedCalibrationModel,
      changedPairwiseConstructionModel, changedSufficiencyModel,
      changedStabilityModel, changedInstabilityModel,
      ThreeBodyPairwiseInputModel.NonvacuousThreeBodyPairwiseInputInsufficiencyAt,
      selectedPairwiseInputModel, selectedPairwiseInputContext,
      ThreeBodyPairwiseInputContext.selectedModel,
      ThreeBodyPairwiseInputContext.modelAt]

inductive PhysicalThreeBodySystem where
  | deuteronTritonSystem
  | bosonDimerScatteringSystem
deriving DecidableEq

inductive PhysicalCalibratedPairwiseInput where
  | fixedDeuteronInteraction
  | resummedLargeScatteringLength
deriving DecidableEq

inductive PhysicalThreeBodyObservable where
  | tritonGroundStateBinding
  | atomDimerScatteringAmplitude
deriving DecidableEq

inductive PhysicalThreeBodyObstructionRegime where
  | singularNuclearRangeLimit
  | cutoffSensitiveEffectiveTheory
deriving DecidableEq

def physicalThomasPairwiseContext :
    ThreeBodyPairwiseInputContext
      PhysicalThreeBodySystem PhysicalCalibratedPairwiseInput
      PhysicalThreeBodyObservable PhysicalThreeBodyObstructionRegime where
  selectedSystem := .deuteronTritonSystem
  selectedPairwiseInput := .fixedDeuteronInteraction
  selectedObservable := .tritonGroundStateBinding
  selectedRegime := .singularNuclearRangeLimit
  validity := {
    validAt := fun system regime =>
      match system, regime with
      | .deuteronTritonSystem, .singularNuclearRangeLimit => True
      | .bosonDimerScatteringSystem, .cutoffSensitiveEffectiveTheory => True
      | _, _ => False
  }
  pairwiseInputCalibratedAt := fun system input regime =>
    match system, input, regime with
    | .deuteronTritonSystem, .fixedDeuteronInteraction,
        .singularNuclearRangeLimit => True
    | .bosonDimerScatteringSystem, .resummedLargeScatteringLength,
        .cutoffSensitiveEffectiveTheory => True
    | _, _, _ => False
  threeBodyConstructionUsesOnlyPairwiseInputAt :=
    fun system input observable regime =>
      match system, input, observable, regime with
      | .deuteronTritonSystem, .fixedDeuteronInteraction,
          .tritonGroundStateBinding, .singularNuclearRangeLimit => True
      | .bosonDimerScatteringSystem, .resummedLargeScatteringLength,
          .atomDimerScatteringAmplitude, .cutoffSensitiveEffectiveTheory => True
      | _, _, _, _ => False
  pairwiseInputSufficientForAt := fun _ _ _ _ => False
  stableThreeBodyPredictionAt := fun _ _ _ _ => False
  shortDistanceInstabilityAt := fun system input observable regime =>
    match system, input, observable, regime with
    | .deuteronTritonSystem, .fixedDeuteronInteraction,
        .tritonGroundStateBinding, .singularNuclearRangeLimit => True
    | .bosonDimerScatteringSystem, .resummedLargeScatteringLength,
        .atomDimerScatteringAmplitude, .cutoffSensitiveEffectiveTheory => True
    | _, _, _, _ => False

def physicalThomasPairwiseModel :=
  physicalThomasPairwiseContext.selectedModel

def physicalCalibratedPairWithoutCollapseContext :=
  { physicalThomasPairwiseContext with
    stableThreeBodyPredictionAt := fun system input observable regime =>
      match system, input, observable, regime with
      | .deuteronTritonSystem, .fixedDeuteronInteraction,
          .tritonGroundStateBinding, .singularNuclearRangeLimit => True
      | _, _, _, _ => False
    shortDistanceInstabilityAt := fun system input observable regime =>
      match system, input, observable, regime with
      | .bosonDimerScatteringSystem, .resummedLargeScatteringLength,
          .atomDimerScatteringAmplitude,
          .cutoffSensitiveEffectiveTheory => True
      | _, _, _, _ => False }

def physicalCalibratedPairWithoutCollapseModel :=
  physicalCalibratedPairWithoutCollapseContext.selectedModel

def bhvkRunningCountertermControlContext :
    ThreeBodyPairwiseInputContext
      PhysicalThreeBodySystem PhysicalCalibratedPairwiseInput
      PhysicalThreeBodyObservable PhysicalThreeBodyObstructionRegime :=
  { physicalThomasPairwiseContext with
    selectedSystem := .bosonDimerScatteringSystem
    selectedPairwiseInput := .resummedLargeScatteringLength
    selectedObservable := .atomDimerScatteringAmplitude
    selectedRegime := .cutoffSensitiveEffectiveTheory }

def bhvkRunningCountertermControlModel :=
  bhvkRunningCountertermControlContext.selectedModel

noncomputable def physicalThomasUnselectedRemedyReadout :
    ThreeBodyRemedyBoundaryReadout
      PhysicalThreeBodySystem PhysicalCalibratedPairwiseInput
      PhysicalThreeBodyObservable PhysicalThreeBodyObstructionRegime where
  system := .deuteronTritonSystem
  pairwiseInput := .fixedDeuteronInteraction
  observable := .tritonGroundStateBinding
  regime := .singularNuclearRangeLimit
  twoBodyCalibrationResidualValue := 0
  shortDistanceScaleValue := 1
  instabilityMagnitudeValue := 1
  pairwisePredictionResidualValue := 1
  candidateRemedyCount := 3
  finiteRangeRevisionCount := 1
  repulsiveInteractionRevisionCount := 1
  symmetryRevisionCount := 1
  runningCountertermCount := 0
  selectedRemedyCount := 0
  firstCutoffValue := 1
  secondCutoffValue := 2
  firstPredictionValue := 0
  secondPredictionValue := 1
  remedyResidualValue := 1

noncomputable def physicalRunningCountertermControlReadout :
    ThreeBodyRemedyBoundaryReadout
      PhysicalThreeBodySystem PhysicalCalibratedPairwiseInput
      PhysicalThreeBodyObservable PhysicalThreeBodyObstructionRegime where
  system := .bosonDimerScatteringSystem
  pairwiseInput := .resummedLargeScatteringLength
  observable := .atomDimerScatteringAmplitude
  regime := .cutoffSensitiveEffectiveTheory
  twoBodyCalibrationResidualValue := 0
  shortDistanceScaleValue := 1
  instabilityMagnitudeValue := 1
  pairwisePredictionResidualValue := 1
  candidateRemedyCount := 1
  finiteRangeRevisionCount := 0
  repulsiveInteractionRevisionCount := 0
  symmetryRevisionCount := 0
  runningCountertermCount := 1
  selectedRemedyCount := 1
  firstCutoffValue := 1
  secondCutoffValue := 2
  firstPredictionValue := 1
  secondPredictionValue := 1
  remedyResidualValue := 0

theorem
    three_body_obstructions_distinguish_systems_inputs_collapse_remedies_and_running_controls :
    physicalThomasPairwiseModel.system ≠
        bhvkRunningCountertermControlModel.system ∧
      physicalThomasPairwiseModel.pairwiseInput ≠
          bhvkRunningCountertermControlModel.pairwiseInput ∧
        physicalThomasPairwiseModel.observable ≠
            bhvkRunningCountertermControlModel.observable ∧
          physicalThomasPairwiseModel.regime ≠
              bhvkRunningCountertermControlModel.regime ∧
            physicalCalibratedPairWithoutCollapseModel.pairwiseInputCalibratedAt
                .deuteronTritonSystem .fixedDeuteronInteraction
                  .singularNuclearRangeLimit ∧
              ¬physicalCalibratedPairWithoutCollapseModel.shortDistanceInstabilityAt
                  .deuteronTritonSystem .fixedDeuteronInteraction
                    .tritonGroundStateBinding .singularNuclearRangeLimit ∧
                physicalCalibratedPairWithoutCollapseModel.stableThreeBodyPredictionAt
                    .deuteronTritonSystem .fixedDeuteronInteraction
                      .tritonGroundStateBinding .singularNuclearRangeLimit ∧
                  ¬physicalCalibratedPairWithoutCollapseModel.pairwiseInputSufficientForAt
                      .deuteronTritonSystem .fixedDeuteronInteraction
                        .tritonGroundStateBinding .singularNuclearRangeLimit ∧
                    ¬physicalCalibratedPairWithoutCollapseModel.NonvacuousThreeBodyPairwiseInputInsufficiencyAt ∧
                      ThreeBodyPairwiseInputModel.MatchesPairwiseInputModelAt
                          physicalThomasUnselectedRemedyReadout
                            physicalThomasPairwiseModel ∧
                        physicalThomasUnselectedRemedyReadout.HasCandidateRemediesAt ∧
                          ¬physicalThomasUnselectedRemedyReadout.HasUniqueSelectedRemedyAt ∧
                            physicalRunningCountertermControlReadout.HasRunningCountertermControlAt ∧
                              physicalThomasPairwiseContext.EstablishedThreeBodyPairwiseInputInsufficiencyAt
                                  physicalThomasPairwiseModel ∧
                                bhvkRunningCountertermControlContext.EstablishedThreeBodyPairwiseInputInsufficiencyAt
                                    bhvkRunningCountertermControlModel := by
  norm_num [physicalThomasPairwiseModel,
    bhvkRunningCountertermControlModel,
    physicalCalibratedPairWithoutCollapseModel,
    physicalThomasPairwiseContext,
    physicalCalibratedPairWithoutCollapseContext,
    bhvkRunningCountertermControlContext,
    physicalThomasUnselectedRemedyReadout,
    physicalRunningCountertermControlReadout,
    ThreeBodyRemedyBoundaryReadout.HasCalibratedPairwiseObstructionAt,
    ThreeBodyRemedyBoundaryReadout.HasCandidateRemediesAt,
    ThreeBodyRemedyBoundaryReadout.HasUniqueSelectedRemedyAt,
    ThreeBodyRemedyBoundaryReadout.HasRunningCountertermControlAt,
    ThreeBodyPairwiseInputModel.MatchesPairwiseInputModelAt,
    ThreeBodyPairwiseInputModel.NonvacuousThreeBodyPairwiseInputInsufficiencyAt,
    EstablishedThreeBodyPairwiseInputInsufficiencyAt,
    SelectedThreeBodyPairwiseInputSemanticsAt,
    selectedModel, modelAt]
  decide

inductive PhysicalThreeBodySource where
  | thomas1935
  | bedaqueHammerVanKolck1998
deriving DecidableEq

inductive PhysicalThreeBodyChannel where
  | symmetricTwoNeutronsAndProton
  | identicalBosonDimer
  | spinOneHalfThreeNucleonAnalogy
  | spinThreeHalfProtectedAnalogy
deriving DecidableEq

inductive PhysicalThreeBodyMechanism where
  | shrinkingRangeVariationalCollapse
  | resummedBosonDimerCutoffPhase
  | pauliProtectedQuartetControl
deriving DecidableEq

inductive PhysicalThreeBodyRemedy where
  | finiteNeutronProtonInteractionRange
  | nonnegligibleNeutronNeutronRepulsion
  | forbiddenSymmetricTwoNeutronState
  | leadingRunningThreeBodyForce
  | noSelectedRemedy
deriving DecidableEq

inductive PhysicalThreeBodyEvidence where
  | fixedDeuteronBindingRangeFamily
  | variationalEnergyUpperBounds
  | originalPrintedEquationThirtySix
  | resummedAuxiliaryDibaryon
  | bosonDimerLogarithmicExchangeKernel
  | imaginaryAsymptoticRootPair
  | originalEquationTwelveSineRatio
  | independentlyFittedAtomDimerDatum
  | finiteCutoffPhaseShiftComparison
  | singleShallowEFTBoundState
deriving DecidableEq

inductive PhysicalThreeBodyScopeClaim where
  | sourceQualifiedPairwiseInputInsufficiency
  | sourceQualifiedLowMomentumRunningControl
  | thomasSelectsOneUniquePhysicalRemedy
  | thomasDerivesModernLimitCycleRunning
  | bosonCalculationIsAlreadyAFullNuclearDoubletCalculation
  | protectedQuartetRequiresTheSameLeadingForce
  | twoBodyScatteringLengthFixesTheThreeBodyDatum
  | finiteCutoffPredictionsAreExactlyIdentical
  | everyThreeBodyBoundStateLiesWithinEFTValidity
  | fittedLeadingForceDeterminesMicroscopicNuclearPotential
  | sourceDerivesCoulombAndHigherRangeCorrections
deriving DecidableEq

/--
Original-source values distinguish Thomas's signed variational energies from
BHvK's bosonic integral equation, independently calibrated running force,
finite-cutoff accuracy, and qualified shallow-state inference.
-/
structure PhysicalSourceThreeBodyReadout where
  source : PhysicalThreeBodySource
  channel : PhysicalThreeBodyChannel
  comparisonChannel : PhysicalThreeBodyChannel
  mechanism : PhysicalThreeBodyMechanism
  selectedRemedy : PhysicalThreeBodyRemedy
  firstAlternativeRemedy : PhysicalThreeBodyRemedy
  secondAlternativeRemedy : PhysicalThreeBodyRemedy
  selectedEvidence : PhysicalThreeBodyEvidence
  comparisonEvidence : PhysicalThreeBodyEvidence
  twoBodyBindingAt : Nat → Real
  interactionRangeAt : Nat → Real
  pairwisePotentialDepthAt : Nat → Real
  threeBodyTotalEnergyAt : Nat → Real
  variationalEnergyUpperBoundAt : Nat → Real
  firstThreeBodyBindingMagnitudeValue : Real
  secondThreeBodyBindingMagnitudeValue : Real
  candidateRemedyCountValue : Nat
  selectedRemedyCountValue : Nat
  scatteringLengthValue : Real
  forceRangeValue : Real
  inverseScatteringLengthValue : Real
  particleMassValue : Real
  incomingMomentumValue : Real
  outgoingMomentumValue : Real
  loopMomentumValue : Real
  totalEnergyValue : Real
  firstCutoffValue : Real
  secondCutoffValue : Real
  referenceThreeBodyScaleValue : Real
  exchangeKernelNumeratorValue : Real
  exchangeKernelDenominatorValue : Real
  exchangeKernelLogArgumentValue : Real
  exchangeKernelPrefactorValue : Real
  bosonicStatisticsWeightValue : Real
  quartetStatisticsWeightValue : Real
  criticalStatisticsWeightValue : Real
  asymptoticPowerRealPartValue : Real
  positiveImaginaryExponentValue : Real
  negativeImaginaryExponentValue : Real
  reportedImaginaryExponentValue : Real
  quotedExponentToleranceValue : Real
  firstUltravioletPhaseValue : Real
  secondUltravioletPhaseValue : Real
  firstUnrenormalizedAmplitudeValue : Real
  secondUnrenormalizedAmplitudeValue : Real
  firstRunningCountertermValue : Real
  secondRunningCountertermValue : Real
  fittedAtomDimerScatteringLengthValue : Real
  predictedAtomDimerEffectiveRangeValue : Real
  predictedShallowBindingEnergyValue : Real
  firstRenormalizedPredictionValue : Real
  secondRenormalizedPredictionValue : Real
  finiteCutoffResidualValue : Real
  finiteCutoffToleranceValue : Real
  fixedDeuteronCalibrationRetained : Bool
  variationalKineticBoundAssumed : Bool
  neutronNeutronInteractionNeglected : Bool
  symmetricNeutronSpatialStateAllowed : Bool
  algebraicallyLeastThreeBodyEnergyExists : Bool
  originalEquationThirtySixRetained : Bool
  finiteRangeAlternativeRetained : Bool
  repulsiveNeutronAlternativeRetained : Bool
  antisymmetricStateAlternativeRetained : Bool
  auxiliaryDibaryonResummed : Bool
  bosonicExchangeKernelRetained : Bool
  imaginaryRootPairRetained : Bool
  asymptoticAmplitudeHasInverseMomentumFactor : Bool
  ultravioletPhaseFixedByTwoBodyInput : Bool
  runningThreeBodyForcePromotedToLeadingOrder : Bool
  independentThreeBodyDatumFitted : Bool
  protectedQuartetNeedsLeadingThreeBodyForce : Bool
  onlySuppressedFiniteCutoffAccuracy : Bool
  exactAllCutoffIndependenceEstablished : Bool
  onlyShallowBoundStateWithinEFTDomain : Bool
  allBoundStatesWithinEFTDomain : Bool
  microscopicNuclearPotentialUniquelyDetermined : Bool
  coulombCorrectionsDerived : Bool
  higherRangeCorrectionsDerived : Bool

noncomputable def physicalThreeBodyRunningLogPhase
    (exponent cutoff referenceScale : Real) : Real :=
  exponent * Real.log (cutoff / referenceScale)

noncomputable def physicalThreeBodyRunningArctangentShift
    (exponent : Real) : Real :=
  Real.arctan (1 / exponent)

noncomputable def physicalThreeBodyRunningForceAtPhase
    (exponent phase : Real) : Real :=
  -Real.sin (phase - physicalThreeBodyRunningArctangentShift exponent) /
    Real.sin (phase + physicalThreeBodyRunningArctangentShift exponent)

noncomputable def physicalThreeBodyRunningForceAtCutoff
    (exponent cutoff referenceScale : Real) : Real :=
  physicalThreeBodyRunningForceAtPhase exponent
    (physicalThreeBodyRunningLogPhase exponent cutoff referenceScale)

def PhysicalThomasFixedDeuteronVariationalCollapseAt
    (readout : PhysicalSourceThreeBodyReadout) : Prop :=
  readout.source = .thomas1935 ∧
    readout.channel = .symmetricTwoNeutronsAndProton ∧
      readout.mechanism = .shrinkingRangeVariationalCollapse ∧
        readout.fixedDeuteronCalibrationRetained = true ∧
          readout.variationalKineticBoundAssumed = true ∧
            readout.neutronNeutronInteractionNeglected = true ∧
              readout.symmetricNeutronSpatialStateAllowed = true ∧
                (∀ index, 0 < readout.interactionRangeAt index) ∧
                  (∀ index,
                    readout.twoBodyBindingAt index =
                      readout.twoBodyBindingAt 0) ∧
                    readout.interactionRangeAt 1 <
                        readout.interactionRangeAt 0 ∧
                      readout.pairwisePotentialDepthAt 0 <
                          readout.pairwisePotentialDepthAt 1 ∧
                        (∀ lowerBound,
                          ∃ index,
                            readout.threeBodyTotalEnergyAt index < lowerBound) ∧
                          (∀ index,
                            readout.threeBodyTotalEnergyAt index ≤
                              readout.variationalEnergyUpperBoundAt index) ∧
                            readout.firstThreeBodyBindingMagnitudeValue =
                                -readout.threeBodyTotalEnergyAt 0 ∧
                              readout.secondThreeBodyBindingMagnitudeValue =
                                  -readout.threeBodyTotalEnergyAt 1 ∧
                                readout.firstThreeBodyBindingMagnitudeValue <
                                    readout.secondThreeBodyBindingMagnitudeValue ∧
                                  readout.algebraicallyLeastThreeBodyEnergyExists =
                                    false ∧
                                    readout.originalEquationThirtySixRetained =
                                      true

def PhysicalThomasUnselectedAlternativesAt
    (readout : PhysicalSourceThreeBodyReadout) : Prop :=
  readout.source = .thomas1935 ∧
    readout.selectedRemedy = .noSelectedRemedy ∧
      readout.firstAlternativeRemedy =
          .finiteNeutronProtonInteractionRange ∧
        readout.secondAlternativeRemedy =
            .nonnegligibleNeutronNeutronRepulsion ∧
          readout.finiteRangeAlternativeRetained = true ∧
            readout.repulsiveNeutronAlternativeRetained = true ∧
              readout.antisymmetricStateAlternativeRetained = true ∧
                readout.candidateRemedyCountValue = 3 ∧
                  readout.selectedRemedyCountValue = 0 ∧
                    readout.runningThreeBodyForcePromotedToLeadingOrder =
                      false

def PhysicalBHvKBosonDimerExchangeKernelAt
    (readout : PhysicalSourceThreeBodyReadout) : Prop :=
  readout.source = .bedaqueHammerVanKolck1998 ∧
    readout.channel = .identicalBosonDimer ∧
      readout.comparisonChannel = .spinOneHalfThreeNucleonAnalogy ∧
        readout.mechanism = .resummedBosonDimerCutoffPhase ∧
          0 < readout.forceRangeValue ∧
            readout.forceRangeValue < readout.scatteringLengthValue ∧
              readout.inverseScatteringLengthValue =
                  1 / readout.scatteringLengthValue ∧
                0 < readout.inverseScatteringLengthValue ∧
                  readout.inverseScatteringLengthValue <
                      readout.outgoingMomentumValue ∧
                    readout.outgoingMomentumValue <
                        readout.loopMomentumValue ∧
                      readout.loopMomentumValue <
                          readout.firstCutoffValue ∧
                        readout.auxiliaryDibaryonResummed = true ∧
                          readout.bosonicExchangeKernelRetained = true ∧
                            readout.exchangeKernelNumeratorValue =
                                readout.loopMomentumValue ^ 2 +
                                  readout.outgoingMomentumValue *
                                    readout.loopMomentumValue +
                                    readout.outgoingMomentumValue ^ 2 -
                                      readout.particleMassValue *
                                        readout.totalEnergyValue ∧
                              readout.exchangeKernelDenominatorValue =
                                  readout.loopMomentumValue ^ 2 -
                                    readout.outgoingMomentumValue *
                                      readout.loopMomentumValue +
                                      readout.outgoingMomentumValue ^ 2 -
                                        readout.particleMassValue *
                                          readout.totalEnergyValue ∧
                                0 < readout.exchangeKernelDenominatorValue ∧
                                  readout.exchangeKernelLogArgumentValue =
                                      readout.exchangeKernelNumeratorValue /
                                        readout.exchangeKernelDenominatorValue ∧
                                    readout.exchangeKernelPrefactorValue =
                                        (4 / 3) *
                                          (readout.inverseScatteringLengthValue +
                                            Real.sqrt
                                              (3 *
                                                readout.outgoingMomentumValue ^ 2 /
                                                  4 -
                                                readout.particleMassValue *
                                                  readout.totalEnergyValue))

def PhysicalBHvKImaginaryRootsAndCutoffAmbiguityAt
    (readout : PhysicalSourceThreeBodyReadout) : Prop :=
  readout.bosonicStatisticsWeightValue = 1 ∧
    readout.quartetStatisticsWeightValue = -(1 / 2) ∧
      readout.quartetStatisticsWeightValue <
          readout.criticalStatisticsWeightValue ∧
        readout.criticalStatisticsWeightValue <
            readout.bosonicStatisticsWeightValue ∧
          readout.imaginaryRootPairRetained = true ∧
            readout.asymptoticPowerRealPartValue = 0 ∧
              0 < readout.positiveImaginaryExponentValue ∧
                readout.negativeImaginaryExponentValue =
                    -readout.positiveImaginaryExponentValue ∧
                  |readout.positiveImaginaryExponentValue -
                      readout.reportedImaginaryExponentValue| ≤
                    readout.quotedExponentToleranceValue ∧
                    readout.asymptoticAmplitudeHasInverseMomentumFactor =
                      false ∧
                      readout.firstUltravioletPhaseValue ≠
                          readout.secondUltravioletPhaseValue ∧
                        readout.firstUnrenormalizedAmplitudeValue ≠
                            readout.secondUnrenormalizedAmplitudeValue ∧
                          readout.ultravioletPhaseFixedByTwoBodyInput = false ∧
                            readout.protectedQuartetNeedsLeadingThreeBodyForce =
                              false

def PhysicalBHvKIndependentRunningCountertermAt
    (readout : PhysicalSourceThreeBodyReadout) : Prop :=
  readout.selectedRemedy = .leadingRunningThreeBodyForce ∧
    readout.runningThreeBodyForcePromotedToLeadingOrder = true ∧
      readout.independentThreeBodyDatumFitted = true ∧
        readout.candidateRemedyCountValue = 1 ∧
          readout.selectedRemedyCountValue = 1 ∧
            0 < readout.referenceThreeBodyScaleValue ∧
              0 < readout.firstCutoffValue ∧
                readout.firstCutoffValue < readout.secondCutoffValue ∧
                  readout.firstRunningCountertermValue =
                      physicalThreeBodyRunningForceAtCutoff
                        readout.positiveImaginaryExponentValue
                          readout.firstCutoffValue
                            readout.referenceThreeBodyScaleValue ∧
                    readout.secondRunningCountertermValue =
                        physicalThreeBodyRunningForceAtCutoff
                          readout.positiveImaginaryExponentValue
                            readout.secondCutoffValue
                              readout.referenceThreeBodyScaleValue ∧
                      readout.firstRunningCountertermValue ≠
                          readout.secondRunningCountertermValue ∧
                        readout.fittedAtomDimerScatteringLengthValue =
                            (156 / 100) * readout.scatteringLengthValue ∧
                          readout.predictedAtomDimerEffectiveRangeValue =
                              (57 / 100) * readout.scatteringLengthValue ∧
                            readout.predictedShallowBindingEnergyValue =
                                (3 / 2) /
                                  (readout.particleMassValue *
                                    readout.scatteringLengthValue ^ 2)

def PhysicalBHvKScopedFiniteCutoffPredictionAt
    (readout : PhysicalSourceThreeBodyReadout) : Prop :=
  readout.onlySuppressedFiniteCutoffAccuracy = true ∧
    readout.exactAllCutoffIndependenceEstablished = false ∧
      readout.firstRenormalizedPredictionValue ≠
          readout.secondRenormalizedPredictionValue ∧
        readout.finiteCutoffResidualValue =
            |readout.firstRenormalizedPredictionValue -
              readout.secondRenormalizedPredictionValue| ∧
          0 < readout.finiteCutoffResidualValue ∧
            readout.finiteCutoffResidualValue <
                readout.finiteCutoffToleranceValue ∧
              readout.onlyShallowBoundStateWithinEFTDomain = true ∧
                readout.allBoundStatesWithinEFTDomain = false ∧
                  readout.microscopicNuclearPotentialUniquelyDetermined =
                    false ∧
                    readout.coulombCorrectionsDerived = false ∧
                      readout.higherRangeCorrectionsDerived = false

noncomputable def physicalThomasOriginalSourceReadout :
    PhysicalSourceThreeBodyReadout where
  source := .thomas1935
  channel := .symmetricTwoNeutronsAndProton
  comparisonChannel := .spinOneHalfThreeNucleonAnalogy
  mechanism := .shrinkingRangeVariationalCollapse
  selectedRemedy := .noSelectedRemedy
  firstAlternativeRemedy := .finiteNeutronProtonInteractionRange
  secondAlternativeRemedy := .nonnegligibleNeutronNeutronRepulsion
  selectedEvidence := .fixedDeuteronBindingRangeFamily
  comparisonEvidence := .originalPrintedEquationThirtySix
  twoBodyBindingAt := fun _ => 1
  interactionRangeAt := fun index => 1 / ((index : Real) + 1)
  pairwisePotentialDepthAt := fun index => ((index : Real) + 1) ^ 2
  threeBodyTotalEnergyAt := fun index => -((index : Real) + 1)
  variationalEnergyUpperBoundAt := fun index => -((index : Real) + 1 / 2)
  firstThreeBodyBindingMagnitudeValue := 1
  secondThreeBodyBindingMagnitudeValue := 2
  candidateRemedyCountValue := 3
  selectedRemedyCountValue := 0
  scatteringLengthValue := 1
  forceRangeValue := 1
  inverseScatteringLengthValue := 1
  particleMassValue := 1
  incomingMomentumValue := 0
  outgoingMomentumValue := 0
  loopMomentumValue := 0
  totalEnergyValue := -1
  firstCutoffValue := 1
  secondCutoffValue := 2
  referenceThreeBodyScaleValue := 1
  exchangeKernelNumeratorValue := 0
  exchangeKernelDenominatorValue := 0
  exchangeKernelLogArgumentValue := 0
  exchangeKernelPrefactorValue := 0
  bosonicStatisticsWeightValue := 0
  quartetStatisticsWeightValue := 0
  criticalStatisticsWeightValue := 0
  asymptoticPowerRealPartValue := 0
  positiveImaginaryExponentValue := 0
  negativeImaginaryExponentValue := 0
  reportedImaginaryExponentValue := 0
  quotedExponentToleranceValue := 0
  firstUltravioletPhaseValue := 0
  secondUltravioletPhaseValue := 0
  firstUnrenormalizedAmplitudeValue := 0
  secondUnrenormalizedAmplitudeValue := 0
  firstRunningCountertermValue := 0
  secondRunningCountertermValue := 0
  fittedAtomDimerScatteringLengthValue := 0
  predictedAtomDimerEffectiveRangeValue := 0
  predictedShallowBindingEnergyValue := 0
  firstRenormalizedPredictionValue := 0
  secondRenormalizedPredictionValue := 0
  finiteCutoffResidualValue := 0
  finiteCutoffToleranceValue := 0
  fixedDeuteronCalibrationRetained := true
  variationalKineticBoundAssumed := true
  neutronNeutronInteractionNeglected := true
  symmetricNeutronSpatialStateAllowed := true
  algebraicallyLeastThreeBodyEnergyExists := false
  originalEquationThirtySixRetained := true
  finiteRangeAlternativeRetained := true
  repulsiveNeutronAlternativeRetained := true
  antisymmetricStateAlternativeRetained := true
  auxiliaryDibaryonResummed := false
  bosonicExchangeKernelRetained := false
  imaginaryRootPairRetained := false
  asymptoticAmplitudeHasInverseMomentumFactor := false
  ultravioletPhaseFixedByTwoBodyInput := false
  runningThreeBodyForcePromotedToLeadingOrder := false
  independentThreeBodyDatumFitted := false
  protectedQuartetNeedsLeadingThreeBodyForce := false
  onlySuppressedFiniteCutoffAccuracy := false
  exactAllCutoffIndependenceEstablished := false
  onlyShallowBoundStateWithinEFTDomain := false
  allBoundStatesWithinEFTDomain := false
  microscopicNuclearPotentialUniquelyDetermined := false
  coulombCorrectionsDerived := false
  higherRangeCorrectionsDerived := false

noncomputable def physicalBHvKOriginalSourceReadout :
    PhysicalSourceThreeBodyReadout where
  source := .bedaqueHammerVanKolck1998
  channel := .identicalBosonDimer
  comparisonChannel := .spinOneHalfThreeNucleonAnalogy
  mechanism := .resummedBosonDimerCutoffPhase
  selectedRemedy := .leadingRunningThreeBodyForce
  firstAlternativeRemedy := .leadingRunningThreeBodyForce
  secondAlternativeRemedy := .noSelectedRemedy
  selectedEvidence := .bosonDimerLogarithmicExchangeKernel
  comparisonEvidence := .originalEquationTwelveSineRatio
  twoBodyBindingAt := fun _ => 1
  interactionRangeAt := fun _ => 1 / 16
  pairwisePotentialDepthAt := fun _ => 1
  threeBodyTotalEnergyAt := fun _ => -3 / 2
  variationalEnergyUpperBoundAt := fun _ => -1
  firstThreeBodyBindingMagnitudeValue := 3 / 2
  secondThreeBodyBindingMagnitudeValue := 3 / 2
  candidateRemedyCountValue := 1
  selectedRemedyCountValue := 1
  scatteringLengthValue := 1
  forceRangeValue := 1 / 16
  inverseScatteringLengthValue := 1
  particleMassValue := 1
  incomingMomentumValue := 0
  outgoingMomentumValue := 2
  loopMomentumValue := 3
  totalEnergyValue := -1
  firstCutoffValue := 4
  secondCutoffValue :=
    4 * Real.exp
      (Real.arctan ((625 : Real) / 629) / ((629 : Real) / 625))
  referenceThreeBodyScaleValue := 4
  exchangeKernelNumeratorValue := 20
  exchangeKernelDenominatorValue :=
    (3 : Real) ^ 2 - 2 * 3 + 2 ^ 2 - 1 * (-1)
  exchangeKernelLogArgumentValue := 5 / 2
  exchangeKernelPrefactorValue :=
    (4 / 3) * (1 + Real.sqrt (3 * (2 : Real) ^ 2 / 4 - 1 * (-1)))
  bosonicStatisticsWeightValue := 1
  quartetStatisticsWeightValue := -(1 / 2)
  criticalStatisticsWeightValue := 4135 / 10000
  asymptoticPowerRealPartValue := 0
  positiveImaginaryExponentValue := 629 / 625
  negativeImaginaryExponentValue := -(629 / 625)
  reportedImaginaryExponentValue := 629 / 625
  quotedExponentToleranceValue := 1 / 10000
  firstUltravioletPhaseValue := 0
  secondUltravioletPhaseValue := 1 / 2
  firstUnrenormalizedAmplitudeValue := 1
  secondUnrenormalizedAmplitudeValue := 3 / 2
  firstRunningCountertermValue := 1
  secondRunningCountertermValue := 0
  fittedAtomDimerScatteringLengthValue := 39 / 25
  predictedAtomDimerEffectiveRangeValue := 57 / 100
  predictedShallowBindingEnergyValue := 3 / 2
  firstRenormalizedPredictionValue := 5 / 4
  secondRenormalizedPredictionValue := 81 / 64
  finiteCutoffResidualValue := 1 / 64
  finiteCutoffToleranceValue := 1 / 32
  fixedDeuteronCalibrationRetained := false
  variationalKineticBoundAssumed := false
  neutronNeutronInteractionNeglected := false
  symmetricNeutronSpatialStateAllowed := false
  algebraicallyLeastThreeBodyEnergyExists := false
  originalEquationThirtySixRetained := false
  finiteRangeAlternativeRetained := false
  repulsiveNeutronAlternativeRetained := false
  antisymmetricStateAlternativeRetained := false
  auxiliaryDibaryonResummed := true
  bosonicExchangeKernelRetained := true
  imaginaryRootPairRetained := true
  asymptoticAmplitudeHasInverseMomentumFactor := false
  ultravioletPhaseFixedByTwoBodyInput := false
  runningThreeBodyForcePromotedToLeadingOrder := true
  independentThreeBodyDatumFitted := true
  protectedQuartetNeedsLeadingThreeBodyForce := false
  onlySuppressedFiniteCutoffAccuracy := true
  exactAllCutoffIndependenceEstablished := false
  onlyShallowBoundStateWithinEFTDomain := true
  allBoundStatesWithinEFTDomain := false
  microscopicNuclearPotentialUniquelyDetermined := false
  coulombCorrectionsDerived := false
  higherRangeCorrectionsDerived := false

theorem physical_running_force_is_pi_periodic
    (exponent phase : Real) :
    physicalThreeBodyRunningForceAtPhase exponent (phase + Real.pi) =
      physicalThreeBodyRunningForceAtPhase exponent phase := by
  have numerator :
      phase + Real.pi - physicalThreeBodyRunningArctangentShift exponent =
        (phase - physicalThreeBodyRunningArctangentShift exponent) + Real.pi := by
    ring
  have denominator :
      phase + Real.pi + physicalThreeBodyRunningArctangentShift exponent =
        (phase + physicalThreeBodyRunningArctangentShift exponent) + Real.pi := by
    ring
  simp [physicalThreeBodyRunningForceAtPhase, numerator, denominator,
    Real.sin_add_pi, div_neg, neg_div]

theorem physical_bhvk_original_arctangent_shift_is_positive :
    0 < physicalThreeBodyRunningArctangentShift ((629 : Real) / 625) := by
  apply Real.arctan_pos.mpr
  norm_num [physicalThreeBodyRunningArctangentShift]

theorem physical_bhvk_original_running_denominator_is_nonzero :
    Real.sin
        (physicalThreeBodyRunningArctangentShift ((629 : Real) / 625)) ≠ 0 := by
  have upper :
      physicalThreeBodyRunningArctangentShift ((629 : Real) / 625) <
        Real.pi := by
    have bound := Real.arctan_lt_pi_div_two ((625 : Real) / 629)
    have positivePi := Real.pi_pos
    norm_num [physicalThreeBodyRunningArctangentShift] at bound ⊢
    linarith
  exact (Real.sin_pos_of_pos_of_lt_pi
    physical_bhvk_original_arctangent_shift_is_positive upper).ne'

theorem physical_thomas_fixed_deuteron_variational_collapse_is_nonvacuous :
    PhysicalThomasFixedDeuteronVariationalCollapseAt
      physicalThomasOriginalSourceReadout := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_,
    by
      dsimp [physicalThomasOriginalSourceReadout]
      norm_num,
    by norm_num [physicalThomasOriginalSourceReadout], ?_, ?_,
    by norm_num [physicalThomasOriginalSourceReadout],
    by norm_num [physicalThomasOriginalSourceReadout],
    by norm_num [physicalThomasOriginalSourceReadout],
    rfl, rfl⟩
  · intro index
    dsimp [physicalThomasOriginalSourceReadout]
    positivity
  · intro index
    rfl
  · intro lowerBound
    obtain ⟨index, exceeds⟩ := exists_nat_gt (-lowerBound)
    refine ⟨index, ?_⟩
    change -((index : Real) + 1) < lowerBound
    linarith
  · intro index
    change -((index : Real) + 1) ≤ -((index : Real) + 1 / 2)
    linarith

theorem physical_thomas_original_alternatives_are_nonvacuous :
    PhysicalThomasUnselectedAlternativesAt
      physicalThomasOriginalSourceReadout := by
  norm_num [PhysicalThomasUnselectedAlternativesAt,
    physicalThomasOriginalSourceReadout]

theorem physical_bhvk_boson_dimer_exchange_kernel_is_nonvacuous :
    PhysicalBHvKBosonDimerExchangeKernelAt
      physicalBHvKOriginalSourceReadout := by
  refine ⟨rfl, rfl, rfl, rfl,
    by norm_num [physicalBHvKOriginalSourceReadout],
    by norm_num [physicalBHvKOriginalSourceReadout],
    by norm_num [physicalBHvKOriginalSourceReadout],
    by norm_num [physicalBHvKOriginalSourceReadout],
    by norm_num [physicalBHvKOriginalSourceReadout],
    by norm_num [physicalBHvKOriginalSourceReadout],
    by norm_num [physicalBHvKOriginalSourceReadout], rfl, rfl,
    by norm_num [physicalBHvKOriginalSourceReadout],
    by rfl,
    by
      dsimp [physicalBHvKOriginalSourceReadout]
      norm_num,
    by
      dsimp [physicalBHvKOriginalSourceReadout]
      norm_num,
    by rfl⟩

theorem physical_bhvk_imaginary_roots_and_cutoff_ambiguity_are_nonvacuous :
    PhysicalBHvKImaginaryRootsAndCutoffAmbiguityAt
      physicalBHvKOriginalSourceReadout := by
  norm_num [PhysicalBHvKImaginaryRootsAndCutoffAmbiguityAt,
    physicalBHvKOriginalSourceReadout]

theorem physical_bhvk_first_running_counterterm_matches_original_formula :
    physicalBHvKOriginalSourceReadout.firstRunningCountertermValue =
      physicalThreeBodyRunningForceAtCutoff
        physicalBHvKOriginalSourceReadout.positiveImaginaryExponentValue
          physicalBHvKOriginalSourceReadout.firstCutoffValue
            physicalBHvKOriginalSourceReadout.referenceThreeBodyScaleValue := by
  norm_num [physicalBHvKOriginalSourceReadout,
    physicalThreeBodyRunningForceAtCutoff,
    physicalThreeBodyRunningForceAtPhase,
    physicalThreeBodyRunningLogPhase, Real.sin_neg]
  exact (div_self physical_bhvk_original_running_denominator_is_nonzero).symm

theorem physical_bhvk_second_running_counterterm_matches_original_formula :
    physicalBHvKOriginalSourceReadout.secondRunningCountertermValue =
      physicalThreeBodyRunningForceAtCutoff
        physicalBHvKOriginalSourceReadout.positiveImaginaryExponentValue
          physicalBHvKOriginalSourceReadout.secondCutoffValue
            physicalBHvKOriginalSourceReadout.referenceThreeBodyScaleValue := by
  have phase :
      ((629 : Real) / 625) *
          (Real.arctan ((625 : Real) / 629) / ((629 : Real) / 625)) =
        Real.arctan ((625 : Real) / 629) := by
    field_simp
  norm_num [physicalBHvKOriginalSourceReadout,
    physicalThreeBodyRunningForceAtCutoff,
    physicalThreeBodyRunningForceAtPhase,
    physicalThreeBodyRunningLogPhase,
    physicalThreeBodyRunningArctangentShift, Real.log_exp, phase]

theorem physical_bhvk_independently_fitted_running_force_is_nonvacuous :
    PhysicalBHvKIndependentRunningCountertermAt
      physicalBHvKOriginalSourceReadout := by
  have shiftPositive := physical_bhvk_original_arctangent_shift_is_positive
  have exponentialAboveOne :
      1 < Real.exp
        (Real.arctan ((625 : Real) / 629) / ((629 : Real) / 625)) := by
    rw [← Real.exp_zero, Real.exp_lt_exp]
    norm_num [physicalThreeBodyRunningArctangentShift] at shiftPositive ⊢
    positivity
  norm_num [PhysicalBHvKIndependentRunningCountertermAt,
    physicalBHvKOriginalSourceReadout, exponentialAboveOne]
  exact ⟨physical_bhvk_first_running_counterterm_matches_original_formula,
    physical_bhvk_second_running_counterterm_matches_original_formula⟩

theorem physical_bhvk_finite_cutoff_and_shallow_state_scopes_are_nonvacuous :
    PhysicalBHvKScopedFiniteCutoffPredictionAt
      physicalBHvKOriginalSourceReadout := by
  norm_num [PhysicalBHvKScopedFiniteCutoffPredictionAt,
    physicalBHvKOriginalSourceReadout]

noncomputable def physicalThomasFixedPotentialDepthControl :=
  { physicalThomasOriginalSourceReadout with
    pairwisePotentialDepthAt := fun _ => 1 }

noncomputable def physicalThomasUnpreservedDeuteronDatumControl :=
  { physicalThomasOriginalSourceReadout with
    twoBodyBindingAt := fun index => (index : Real) + 1 }

noncomputable def physicalThomasPositiveEnergySignControl :=
  { physicalThomasOriginalSourceReadout with
    firstThreeBodyBindingMagnitudeValue := -1 }

noncomputable def physicalThomasFiniteGroundEnergyControl :=
  { physicalThomasOriginalSourceReadout with
    algebraicallyLeastThreeBodyEnergyExists := true }

noncomputable def physicalThomasSelectedFiniteRangeControl :=
  { physicalThomasOriginalSourceReadout with
    selectedRemedy := .finiteNeutronProtonInteractionRange
    selectedRemedyCountValue := 1 }

noncomputable def physicalThomasInventedRunningForceControl :=
  { physicalThomasOriginalSourceReadout with
    runningThreeBodyForcePromotedToLeadingOrder := true }

noncomputable def physicalBHvKNuclearChannelSubstitutionControl :=
  { physicalBHvKOriginalSourceReadout with
    channel := .spinOneHalfThreeNucleonAnalogy }

noncomputable def physicalBHvKMissingResummationControl :=
  { physicalBHvKOriginalSourceReadout with
    auxiliaryDibaryonResummed := false }

noncomputable def physicalBHvKWrongExchangeKernelSignControl :=
  { physicalBHvKOriginalSourceReadout with
    exchangeKernelDenominatorValue := 20 }

noncomputable def physicalBHvKArtificialInverseMomentumControl :=
  { physicalBHvKOriginalSourceReadout with
    asymptoticAmplitudeHasInverseMomentumFactor := true }

noncomputable def physicalBHvKTwoBodyDeterminedPhaseControl :=
  { physicalBHvKOriginalSourceReadout with
    ultravioletPhaseFixedByTwoBodyInput := true }

noncomputable def physicalBHvKQuartetForceOverclaimControl :=
  { physicalBHvKOriginalSourceReadout with
    protectedQuartetNeedsLeadingThreeBodyForce := true }

noncomputable def physicalBHvKFixedCountertermControl :=
  { physicalBHvKOriginalSourceReadout with
    secondRunningCountertermValue := 1 }

noncomputable def physicalBHvKMissingIndependentDatumControl :=
  { physicalBHvKOriginalSourceReadout with
    independentThreeBodyDatumFitted := false }

noncomputable def physicalBHvKExactFiniteCutoffOverclaimControl :=
  { physicalBHvKOriginalSourceReadout with
    exactAllCutoffIndependenceEstablished := true }

noncomputable def physicalBHvKAllBoundStatesValidOverclaimControl :=
  { physicalBHvKOriginalSourceReadout with
    allBoundStatesWithinEFTDomain := true }

noncomputable def physicalBHvKMicroscopicPotentialOverclaimControl :=
  { physicalBHvKOriginalSourceReadout with
    microscopicNuclearPotentialUniquelyDetermined := true }

noncomputable def physicalBHvKCoulombCorrectionOverclaimControl :=
  { physicalBHvKOriginalSourceReadout with
    coulombCorrectionsDerived := true }

theorem thomas_zero_range_calibration_depth_energy_and_remedies_are_independent :
    PhysicalThomasFixedDeuteronVariationalCollapseAt
        physicalThomasOriginalSourceReadout ∧
      ¬PhysicalThomasFixedDeuteronVariationalCollapseAt
          physicalThomasFixedPotentialDepthControl ∧
        ¬PhysicalThomasFixedDeuteronVariationalCollapseAt
            physicalThomasUnpreservedDeuteronDatumControl ∧
          ¬PhysicalThomasFixedDeuteronVariationalCollapseAt
              physicalThomasPositiveEnergySignControl ∧
            ¬PhysicalThomasFixedDeuteronVariationalCollapseAt
                physicalThomasFiniteGroundEnergyControl ∧
              PhysicalThomasUnselectedAlternativesAt
                  physicalThomasOriginalSourceReadout ∧
                ¬PhysicalThomasUnselectedAlternativesAt
                    physicalThomasSelectedFiniteRangeControl ∧
                  ¬PhysicalThomasUnselectedAlternativesAt
                      physicalThomasInventedRunningForceControl := by
  refine ⟨physical_thomas_fixed_deuteron_variational_collapse_is_nonvacuous,
    ?_, ?_, ?_, ?_,
    physical_thomas_original_alternatives_are_nonvacuous, ?_, ?_⟩
  · norm_num [PhysicalThomasFixedDeuteronVariationalCollapseAt,
      physicalThomasFixedPotentialDepthControl,
      physicalThomasOriginalSourceReadout]
  · intro collapse
    have calibration := collapse.2.2.2.2.2.2.2.2.1 1
    norm_num [physicalThomasUnpreservedDeuteronDatumControl,
      physicalThomasOriginalSourceReadout] at calibration
  · norm_num [PhysicalThomasFixedDeuteronVariationalCollapseAt,
      physicalThomasPositiveEnergySignControl,
      physicalThomasOriginalSourceReadout]
  · norm_num [PhysicalThomasFixedDeuteronVariationalCollapseAt,
      physicalThomasFiniteGroundEnergyControl,
      physicalThomasOriginalSourceReadout]
  · norm_num [PhysicalThomasUnselectedAlternativesAt,
      physicalThomasSelectedFiniteRangeControl,
      physicalThomasOriginalSourceReadout]
  · norm_num [PhysicalThomasUnselectedAlternativesAt,
      physicalThomasInventedRunningForceControl,
      physicalThomasOriginalSourceReadout]

theorem bhvk_bosonic_kernel_imaginary_roots_and_quartet_scope_are_independent :
    PhysicalBHvKBosonDimerExchangeKernelAt
        physicalBHvKOriginalSourceReadout ∧
      ¬PhysicalBHvKBosonDimerExchangeKernelAt
          physicalBHvKNuclearChannelSubstitutionControl ∧
        ¬PhysicalBHvKBosonDimerExchangeKernelAt
            physicalBHvKMissingResummationControl ∧
          ¬PhysicalBHvKBosonDimerExchangeKernelAt
              physicalBHvKWrongExchangeKernelSignControl ∧
            PhysicalBHvKImaginaryRootsAndCutoffAmbiguityAt
                physicalBHvKOriginalSourceReadout ∧
              ¬PhysicalBHvKImaginaryRootsAndCutoffAmbiguityAt
                  physicalBHvKArtificialInverseMomentumControl ∧
                ¬PhysicalBHvKImaginaryRootsAndCutoffAmbiguityAt
                    physicalBHvKTwoBodyDeterminedPhaseControl ∧
                  ¬PhysicalBHvKImaginaryRootsAndCutoffAmbiguityAt
                      physicalBHvKQuartetForceOverclaimControl := by
  refine ⟨physical_bhvk_boson_dimer_exchange_kernel_is_nonvacuous,
    ?_, ?_, ?_,
    physical_bhvk_imaginary_roots_and_cutoff_ambiguity_are_nonvacuous,
    ?_, ?_, ?_⟩
  all_goals
    simp [PhysicalBHvKBosonDimerExchangeKernelAt,
      PhysicalBHvKImaginaryRootsAndCutoffAmbiguityAt,
      physicalBHvKNuclearChannelSubstitutionControl,
      physicalBHvKMissingResummationControl,
      physicalBHvKWrongExchangeKernelSignControl,
      physicalBHvKArtificialInverseMomentumControl,
      physicalBHvKTwoBodyDeterminedPhaseControl,
      physicalBHvKQuartetForceOverclaimControl,
      physicalBHvKOriginalSourceReadout]
    <;> norm_num

theorem bhvk_running_datum_finite_cutoff_and_shallow_state_scopes_are_independent :
    PhysicalBHvKIndependentRunningCountertermAt
        physicalBHvKOriginalSourceReadout ∧
      ¬PhysicalBHvKIndependentRunningCountertermAt
          physicalBHvKFixedCountertermControl ∧
        ¬PhysicalBHvKIndependentRunningCountertermAt
            physicalBHvKMissingIndependentDatumControl ∧
          PhysicalBHvKScopedFiniteCutoffPredictionAt
              physicalBHvKOriginalSourceReadout ∧
            ¬PhysicalBHvKScopedFiniteCutoffPredictionAt
                physicalBHvKExactFiniteCutoffOverclaimControl ∧
              ¬PhysicalBHvKScopedFiniteCutoffPredictionAt
                  physicalBHvKAllBoundStatesValidOverclaimControl ∧
                ¬PhysicalBHvKScopedFiniteCutoffPredictionAt
                    physicalBHvKMicroscopicPotentialOverclaimControl ∧
                  ¬PhysicalBHvKScopedFiniteCutoffPredictionAt
                      physicalBHvKCoulombCorrectionOverclaimControl := by
  refine ⟨physical_bhvk_independently_fitted_running_force_is_nonvacuous,
    ?_, ?_,
    physical_bhvk_finite_cutoff_and_shallow_state_scopes_are_nonvacuous,
    ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalBHvKIndependentRunningCountertermAt,
      PhysicalBHvKScopedFiniteCutoffPredictionAt,
      physicalBHvKFixedCountertermControl,
      physicalBHvKMissingIndependentDatumControl,
      physicalBHvKExactFiniteCutoffOverclaimControl,
      physicalBHvKAllBoundStatesValidOverclaimControl,
      physicalBHvKMicroscopicPotentialOverclaimControl,
      physicalBHvKCoulombCorrectionOverclaimControl,
      physicalBHvKOriginalSourceReadout]

def physicalThreeBodyInterpretationPossibility :
    PossibilityStatusContext
      PhysicalThreeBodyScopeClaim PhysicalThreeBodySource where
  consideredPossibleAt := fun claim source =>
    (source = .thomas1935 ∧
      (claim = .thomasSelectsOneUniquePhysicalRemedy ∨
        claim = .thomasDerivesModernLimitCycleRunning)) ∨
      (source = .bedaqueHammerVanKolck1998 ∧
        (claim = .bosonCalculationIsAlreadyAFullNuclearDoubletCalculation ∨
          claim = .protectedQuartetRequiresTheSameLeadingForce ∨
          claim = .twoBodyScatteringLengthFixesTheThreeBodyDatum ∨
          claim = .finiteCutoffPredictionsAreExactlyIdentical ∨
          claim = .everyThreeBodyBoundStateLiesWithinEFTValidity ∨
          claim = .fittedLeadingForceDeterminesMicroscopicNuclearPotential ∨
          claim = .sourceDerivesCoulombAndHigherRangeCorrections))

def physicalThreeBodyInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalThreeBodyScopeClaim PhysicalThreeBodySource where
  establishedAt := fun claim source =>
    claim = .sourceQualifiedPairwiseInputInsufficiency ∨
      (claim = .sourceQualifiedLowMomentumRunningControl ∧
        source = .bedaqueHammerVanKolck1998)

def physicalThreeBodyRemedySelection :
    AlternativeSelectionStatusContext
      PhysicalThreeBodyRemedy PhysicalThreeBodySource where
  proposedAt := fun remedy source =>
    (source = .thomas1935 ∧
      (remedy = .finiteNeutronProtonInteractionRange ∨
        remedy = .nonnegligibleNeutronNeutronRepulsion ∨
        remedy = .forbiddenSymmetricTwoNeutronState)) ∨
      (source = .bedaqueHammerVanKolck1998 ∧
        remedy = .leadingRunningThreeBodyForce)
  alternativesDistinctAt := fun left right _ => left ≠ right
  uniquelySelectedAt := fun remedy source =>
    remedy = .leadingRunningThreeBodyForce ∧
      source = .bedaqueHammerVanKolck1998

theorem three_body_source_overclaims_remain_epistemically_open :
    physicalThreeBodyInterpretationPossibility.TentativeAt
        physicalThreeBodyInterpretationEstablishment
          .thomasSelectsOneUniquePhysicalRemedy .thomas1935 ∧
      physicalThreeBodyInterpretationPossibility.TentativeAt
          physicalThreeBodyInterpretationEstablishment
            .thomasDerivesModernLimitCycleRunning .thomas1935 ∧
        physicalThreeBodyInterpretationPossibility.TentativeAt
            physicalThreeBodyInterpretationEstablishment
              .bosonCalculationIsAlreadyAFullNuclearDoubletCalculation
                .bedaqueHammerVanKolck1998 ∧
          physicalThreeBodyInterpretationPossibility.TentativeAt
              physicalThreeBodyInterpretationEstablishment
                .protectedQuartetRequiresTheSameLeadingForce
                  .bedaqueHammerVanKolck1998 ∧
            physicalThreeBodyInterpretationPossibility.TentativeAt
                physicalThreeBodyInterpretationEstablishment
                  .twoBodyScatteringLengthFixesTheThreeBodyDatum
                    .bedaqueHammerVanKolck1998 ∧
              physicalThreeBodyInterpretationPossibility.TentativeAt
                  physicalThreeBodyInterpretationEstablishment
                    .finiteCutoffPredictionsAreExactlyIdentical
                      .bedaqueHammerVanKolck1998 ∧
                physicalThreeBodyInterpretationPossibility.TentativeAt
                    physicalThreeBodyInterpretationEstablishment
                      .everyThreeBodyBoundStateLiesWithinEFTValidity
                        .bedaqueHammerVanKolck1998 ∧
                  physicalThreeBodyInterpretationPossibility.TentativeAt
                      physicalThreeBodyInterpretationEstablishment
                        .fittedLeadingForceDeterminesMicroscopicNuclearPotential
                          .bedaqueHammerVanKolck1998 ∧
                    physicalThreeBodyRemedySelection.OpenAlternativePairAt
                        .finiteNeutronProtonInteractionRange
                          .nonnegligibleNeutronNeutronRepulsion .thomas1935 ∧
                      physicalThreeBodyRemedySelection.uniquelySelectedAt
                          .leadingRunningThreeBodyForce
                            .bedaqueHammerVanKolck1998 := by
  simp [PossibilityStatusContext.TentativeAt,
    AlternativeSelectionStatusContext.OpenAlternativePairAt,
    physicalThreeBodyInterpretationPossibility,
    physicalThreeBodyInterpretationEstablishment,
    physicalThreeBodyRemedySelection]

theorem
    three_body_sources_distinguish_zero_range_collapse_boson_dimer_running_and_scoped_prediction :
    physicalThomasOriginalSourceReadout.source ≠
        physicalBHvKOriginalSourceReadout.source ∧
      physicalThomasOriginalSourceReadout.channel ≠
          physicalBHvKOriginalSourceReadout.channel ∧
        physicalThomasOriginalSourceReadout.mechanism ≠
            physicalBHvKOriginalSourceReadout.mechanism ∧
          PhysicalThomasFixedDeuteronVariationalCollapseAt
              physicalThomasOriginalSourceReadout ∧
            PhysicalThomasUnselectedAlternativesAt
                physicalThomasOriginalSourceReadout ∧
              PhysicalBHvKBosonDimerExchangeKernelAt
                  physicalBHvKOriginalSourceReadout ∧
                PhysicalBHvKImaginaryRootsAndCutoffAmbiguityAt
                    physicalBHvKOriginalSourceReadout ∧
                  PhysicalBHvKIndependentRunningCountertermAt
                      physicalBHvKOriginalSourceReadout ∧
                    PhysicalBHvKScopedFiniteCutoffPredictionAt
                        physicalBHvKOriginalSourceReadout ∧
                      ¬PhysicalThomasUnselectedAlternativesAt
                          physicalThomasSelectedFiniteRangeControl ∧
                        ¬PhysicalBHvKBosonDimerExchangeKernelAt
                            physicalBHvKNuclearChannelSubstitutionControl ∧
                          ¬PhysicalBHvKImaginaryRootsAndCutoffAmbiguityAt
                              physicalBHvKArtificialInverseMomentumControl ∧
                            ¬PhysicalBHvKIndependentRunningCountertermAt
                                physicalBHvKFixedCountertermControl ∧
                              ¬PhysicalBHvKScopedFiniteCutoffPredictionAt
                                  physicalBHvKExactFiniteCutoffOverclaimControl ∧
                                physicalThreeBodyRemedySelection.OpenAlternativePairAt
                                    .finiteNeutronProtonInteractionRange
                                      .nonnegligibleNeutronNeutronRepulsion
                                        .thomas1935 ∧
                                  physicalThreeBodyRemedySelection.uniquelySelectedAt
                                      .leadingRunningThreeBodyForce
                                        .bedaqueHammerVanKolck1998 := by
  refine ⟨by simp [physicalThomasOriginalSourceReadout,
    physicalBHvKOriginalSourceReadout],
    by simp [physicalThomasOriginalSourceReadout,
      physicalBHvKOriginalSourceReadout],
    by simp [physicalThomasOriginalSourceReadout,
      physicalBHvKOriginalSourceReadout],
    physical_thomas_fixed_deuteron_variational_collapse_is_nonvacuous,
    physical_thomas_original_alternatives_are_nonvacuous,
    physical_bhvk_boson_dimer_exchange_kernel_is_nonvacuous,
    physical_bhvk_imaginary_roots_and_cutoff_ambiguity_are_nonvacuous,
    physical_bhvk_independently_fitted_running_force_is_nonvacuous,
    physical_bhvk_finite_cutoff_and_shallow_state_scopes_are_nonvacuous,
    thomas_zero_range_calibration_depth_energy_and_remedies_are_independent.2.2.2.2.2.2.1,
    bhvk_bosonic_kernel_imaginary_roots_and_quartet_scope_are_independent.2.1,
    bhvk_bosonic_kernel_imaginary_roots_and_quartet_scope_are_independent.2.2.2.2.2.1,
    bhvk_running_datum_finite_cutoff_and_shallow_state_scopes_are_independent.2.1,
    bhvk_running_datum_finite_cutoff_and_shallow_state_scopes_are_independent.2.2.2.2.1,
    three_body_source_overclaims_remain_epistemically_open.2.2.2.2.2.2.2.2.1,
    three_body_source_overclaims_remain_epistemically_open.2.2.2.2.2.2.2.2.2⟩

end Countermodels

end ThreeBodyPairwiseInputContext

end PhysicsLogic.Framework
