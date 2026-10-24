import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.RenormalizationGroup
import PhysicsLogic.Framework.LargeScatteringLengthResummation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic

/-!
# Renormalized Prediction

Kaplan-Savage-Wise 1998 and Bedaque-Hammer-van Kolck 1998 independently use
the same narrow technical inference in different nonperturbative effective
theories. A paper-local calculation makes effective parameters run with a
subtraction scale or cutoff. A separate matching calculation shows that the
effective description agrees with one target prediction at every selected
scale. The technical route separately requires an actual target prediction,
then establishes both an extensional cross-scale agreement law and a direct
nonvacuous prediction at two distinct scales. Physical grounding further
requires empirical adequacy and representation of one physical system.

The established proposition is output-led: it stores exact semantic
selection, the direct nonvacuous prediction, and cross-scale agreement.
Because the direct output contains the selected setup, both calculations,
parameter flow, and all-scale matching, the complete implication-valued route
remains reconstructible without making that route the scientific result.

The proof-free shared model retains the four selected physical indices and
all eleven map or proposition families used by the route. A stronger empirical
route additionally requires the target to be adequate for one physical system
and every effective description to represent that same system before
transferring the prediction to physical outcomes.

This component does not define a beta function, regulator, counterterm,
scattering amplitude, truncation order, or effective field theory. Those
objects, scope qualifications, and calculations remain paper-local.
Its explicit parameter-variation requirement makes this a coordinate-qualified
route, not a general test for renormalized physics or departure from an RG
fixed point. In particular, constancy of one dimensionless coupling does not
establish constancy of the other retained couplings.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.Representation
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.RenormalizationGroup

universe
  uSystem uTarget uEffective uScale uRegime uObservable uValue uParameter
  uTheory uWorld uDerivation uResummationSystem uMomentum
  uResummationRegime uResummedDescription uLowEnergyTarget

/--
Exact proof-free semantics selected by one renormalized-prediction route.
Every field is data, a function, or a proposition-valued relation. No field
stores a setup proof, calculation result, bridge, or desired conclusion.
-/
structure RenormalizedPredictionCalculationModel
    (System : Type uSystem) (Target : Type uTarget)
    (Effective : Type uEffective) (Scale : Type uScale)
    (Regime : Type uRegime) (Observable : Type uObservable)
    (Value : Type uValue) (Parameter : Type uParameter) where
  system : System
  target : Target
  regime : Regime
  sector : ObservableSector Observable
  foundation :
    ScaleMatchingContext
      Target Effective Scale Regime Observable Value Parameter
  selectedPhysicalSystem : System → Prop
  selectedTarget : System → Target → Prop
  selectedRegime : System → Regime → Prop
  selectedSector : System → ObservableSector Observable → Prop
  parameterFlowCalculation : System → Prop
  allScaleMatchingCalculation : System → Prop

/--
Direct physical content of one renormalized prediction. Unlike the
implication-valued calculation bridges, this proposition requires the selected
setup, both paper-local calculations, an actual target prediction, running
parameters, all-scale matching, and a witnessed scale-independent effective
prediction to hold together at one model.
-/
def RenormalizedPredictionCalculationModel.NonvacuousRenormalizedPredictionAt
    {System : Type uSystem} {Target : Type uTarget}
    {Effective : Type uEffective} {Scale : Type uScale}
    {Regime : Type uRegime} {Observable : Type uObservable}
    {Value : Type uValue} {Parameter : Type uParameter}
    (model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter) :
    Prop :=
  model.selectedPhysicalSystem model.system ∧
    model.selectedTarget model.system model.target ∧
      model.selectedRegime model.system model.regime ∧
        model.selectedSector model.system model.sector ∧
          model.parameterFlowCalculation model.system ∧
            model.allScaleMatchingCalculation model.system ∧
              model.foundation.TargetPredictionActiveAt
                  model.target model.regime model.sector ∧
                model.foundation.ParametersRun ∧
                  (∀ scale,
                    model.foundation.MatchedAt
                      model.target scale model.regime model.sector) ∧
                    model.foundation.NonvacuousScaleIndependentPredictionsAt
                      model.regime model.sector

/--
Proof-free constraint selecting one exact renormalized-prediction model. It
stores no route applicability, calculation result, or established endpoint.
-/
structure RenormalizedPredictionConstraint
    (System : Type uSystem) (Target : Type uTarget)
    (Effective : Type uEffective) (Scale : Type uScale)
    (Regime : Type uRegime) (Observable : Type uObservable)
    (Value : Type uValue) (Parameter : Type uParameter) where
  model :
    RenormalizedPredictionCalculationModel
      System Target Effective Scale Regime Observable Value Parameter

/--
The selected model constraint together with one typed paper-local derivation.
The proposition-valued source relation stores no proof and keeps distinct
renormalization arguments from collapsing into one anonymous calculation.
-/
structure RenormalizedPredictionDerivationConstraint
    (System : Type uSystem) (Target : Type uTarget)
    (Effective : Type uEffective) (Scale : Type uScale)
    (Regime : Type uRegime) (Observable : Type uObservable)
    (Value : Type uValue) (Parameter : Type uParameter)
    (Derivation : Type uDerivation) where
  predictionConstraint :
    RenormalizedPredictionConstraint
      System Target Effective Scale Regime Observable Value Parameter
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The situated system/target/sector phenomenon explained by a renormalization
route. Its fields are selected physical data, not prediction proofs.
-/
structure RenormalizedPredictionPhenomenon
    (System : Type uSystem) (Target : Type uTarget)
    (Regime : Type uRegime) (Observable : Type uObservable) where
  system : System
  target : Target
  regime : Regime
  sector : ObservableSector Observable

/-- The proof-free constraint selected by one calculation model. -/
def RenormalizedPredictionCalculationModel.selectedRenormalizedPredictionConstraint
    {System : Type uSystem} {Target : Type uTarget}
    {Effective : Type uEffective} {Scale : Type uScale}
    {Regime : Type uRegime} {Observable : Type uObservable}
    {Value : Type uValue} {Parameter : Type uParameter}
    (model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter) :
    RenormalizedPredictionConstraint
      System Target Effective Scale Regime Observable Value Parameter where
  model := model

/-- The selected constraint plus one typed paper-local derivation relation. -/
def RenormalizedPredictionCalculationModel.selectedRenormalizedPredictionDerivationConstraint
    {System : Type uSystem} {Target : Type uTarget}
    {Effective : Type uEffective} {Scale : Type uScale}
    {Regime : Type uRegime} {Observable : Type uObservable}
    {Value : Type uValue} {Parameter : Type uParameter}
    (model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    RenormalizedPredictionDerivationConstraint
      System Target Effective Scale Regime Observable Value Parameter
        Derivation where
  predictionConstraint := model.selectedRenormalizedPredictionConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The proof-free situated phenomenon selected by one calculation model. -/
def RenormalizedPredictionCalculationModel.selectedRenormalizedPredictionPhenomenon
    {System : Type uSystem} {Target : Type uTarget}
    {Effective : Type uEffective} {Scale : Type uScale}
    {Regime : Type uRegime} {Observable : Type uObservable}
    {Value : Type uValue} {Parameter : Type uParameter}
    (model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter) :
    RenormalizedPredictionPhenomenon System Target Regime Observable where
  system := model.system
  target := model.target
  regime := model.regime
  sector := model.sector

/--
Paper-local vocabulary and the exact physical indices selected for one route.
The context determines a unique proof-free calculation model below.
-/
structure RenormalizedPredictionContext
    (System : Type uSystem) (Target : Type uTarget)
    (Effective : Type uEffective) (Scale : Type uScale)
    (Regime : Type uRegime) (Observable : Type uObservable)
    (Value : Type uValue) (Parameter : Type uParameter) where
  selectedSystem : System
  selectedTargetDescription : Target
  selectedRegimeValue : Regime
  selectedObservableSector : ObservableSector Observable
  foundation :
    ScaleMatchingContext
      Target Effective Scale Regime Observable Value Parameter
  selectedPhysicalSystem : System → Prop
  selectedTarget : System → Target → Prop
  selectedRegime : System → Regime → Prop
  selectedSector : System → ObservableSector Observable → Prop
  parameterFlowCalculation : System → Prop
  allScaleMatchingCalculation : System → Prop

/--
The target and scale-dependent effective descriptions remain distinct from
the physical system they may represent.
-/
inductive RenormalizationDescription
    (Target : Type uTarget) (Effective : Type uEffective) where
  | target : Target → RenormalizationDescription Target Effective
  | effective : Effective → RenormalizationDescription Target Effective

/--
Paper-local empirical interpretation. Matching two predictions does not by
itself assert that either description represents a physical system.
-/
structure RenormalizedPredictionInterpretation
    (System : Type uSystem) (Target : Type uTarget)
    (Effective : Type uEffective) (Regime : Type uRegime)
    (Observable : Type uObservable) (Value : Type uValue) where
  targetDescribes : Target → System → Regime → Prop
  effectiveDescribes : Effective → System → Regime → Prop
  physicalObtains : System → Observable → Value → Prop

/-- The containing theory is distinct from its selected calculation model. -/
structure RenormalizedPredictionTheory
    (Theory : Type uTheory)
    (System : Type uSystem) (Target : Type uTarget)
    (Effective : Type uEffective) (Scale : Type uScale)
    (Regime : Type uRegime) (Observable : Type uObservable)
    (Value : Type uValue) (Parameter : Type uParameter) where
  theory : Theory
  model :
    RenormalizedPredictionCalculationModel
      System Target Effective Scale Regime Observable Value Parameter

/-- The represented physical world is distinct from model and theory. -/
structure RenormalizedPredictionWorld
    (World : Type uWorld)
    (System : Type uSystem) (Target : Type uTarget)
    (Effective : Type uEffective) (Scale : Type uScale)
    (Regime : Type uRegime) (Observable : Type uObservable)
    (Value : Type uValue) (Parameter : Type uParameter) where
  world : World
  model :
    RenormalizedPredictionCalculationModel
      System Target Effective Scale Regime Observable Value Parameter

/-- Every proposition retained by the shared technical and empirical routes. -/
inductive RenormalizedPredictionClaim where
  | selectedRenormalizedPredictionSemantics
  | renormalizationSetup
  | parameterFlowCalculation
  | allScaleMatchingCalculation
  | parameterFlowBridge
  | allScaleMatchingBridge
  | renormalizationRouteApplicable
  | targetPredictionActive
  | parametersRun
  | allScaleMatching
  | crossScalePredictionAgreement
  | nonvacuousRenormalizedPrediction
  | physicalScaleIndependence
  | targetEmpiricalAdequacy
  | everyEffectiveScaleRepresents
  | empiricalGroundingRouteApplicable
  | everyEffectiveScaleEmpiricallyAdequate
  | empiricallyGroundedRenormalizedPrediction
deriving DecidableEq, Repr

/-- Paper-local meanings for theory use, world representation, and claims. -/
structure RenormalizedPredictionTheoryModelInterpretation
    (Theory : Type uTheory) (World : Type uWorld)
    (System : Type uSystem) (Target : Type uTarget)
    (Effective : Type uEffective) (Scale : Type uScale)
    (Regime : Type uRegime) (Observable : Type uObservable)
    (Value : Type uValue) (Parameter : Type uParameter) where
  empiricalInterpretation :
    RenormalizedPredictionInterpretation
      System Target Effective Regime Observable Value
  theoryUsesRenormalizedPredictionModel :
    Theory →
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter →
      Prop
  renormalizedPredictionModelRepresentsWorld :
    RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter →
      World → Prop
  theoryClaim :
    Theory →
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter →
      RenormalizedPredictionClaim → Prop
  physicalClaim :
    World →
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter →
      RenormalizedPredictionClaim → Prop

/--
Proof-free handoff from a selected nonperturbative two-body sector to a later
renormalized prediction. The two system types, selected regimes, and output
descriptions need not coincide: KSW extends a pionless PDS sector to a
pion-inclusive amplitude, while BHvK inserts a dressed two-boson propagator
into a cutoff-sensitive three-body problem.
-/
structure ResummedSectorRenormalizedPredictionHandoff
    (ResummationSystem : Type uResummationSystem)
    (Momentum : Type uMomentum)
    (ResummationRegime : Type uResummationRegime)
    (ResummedDescription : Type uResummedDescription)
    (LowEnergyTarget : Type uLowEnergyTarget)
    (System : Type uSystem) (Target : Type uTarget)
    (Effective : Type uEffective) (Scale : Type uScale)
    (Regime : Type uRegime) (Observable : Type uObservable)
    (Value : Type uValue) (Parameter : Type uParameter) where
  resummationModel :
    LargeScatteringLengthResummationCalculationModel
      ResummationSystem Momentum ResummationRegime ResummedDescription
        LowEnergyTarget
  predictionModel :
    RenormalizedPredictionCalculationModel
      System Target Effective Scale Regime Observable Value Parameter
  resummedSectorMatchesPredictionSystemAt :
    ResummationSystem -> Momentum -> ResummationRegime -> System -> Regime ->
      ObservableSector Observable -> Prop
  resummedInputSupportsRenormalizationAt :
    ResummedDescription -> LowEnergyTarget -> ResummationSystem -> Momentum ->
      ResummationRegime -> System -> Target -> Regime ->
        ObservableSector Observable -> Prop

namespace ResummedSectorRenormalizedPredictionHandoff

variable
  {ResummationSystem : Type uResummationSystem}
  {Momentum : Type uMomentum}
  {ResummationRegime : Type uResummationRegime}
  {ResummedDescription : Type uResummedDescription}
  {LowEnergyTarget : Type uLowEnergyTarget}
  {System : Type uSystem} {Target : Type uTarget}
  {Effective : Type uEffective} {Scale : Type uScale}
  {Regime : Type uRegime} {Observable : Type uObservable}
  {Value : Type uValue} {Parameter : Type uParameter}

/-- The selected two-body sector is relevant to the later prediction system. -/
def SelectedResummedPredictionSectorAt
    (handoff :
      ResummedSectorRenormalizedPredictionHandoff
        ResummationSystem Momentum ResummationRegime ResummedDescription
          LowEnergyTarget System Target Effective Scale Regime Observable
            Value Parameter) : Prop :=
  handoff.resummedSectorMatchesPredictionSystemAt
    handoff.resummationModel.system handoff.resummationModel.momentum
    handoff.resummationModel.regime handoff.predictionModel.system
    handoff.predictionModel.regime handoff.predictionModel.sector

/--
Actual paper-local use of the obtained two-body description and recovered
low-energy target in the separate renormalization calculation.
-/
def SelectedResummedRenormalizationHandoffAt
    (handoff :
      ResummedSectorRenormalizedPredictionHandoff
        ResummationSystem Momentum ResummationRegime ResummedDescription
          LowEnergyTarget System Target Effective Scale Regime Observable
            Value Parameter) : Prop :=
  handoff.SelectedResummedPredictionSectorAt ∧
    handoff.resummedInputSupportsRenormalizationAt
      handoff.resummationModel.resummedDescription
      handoff.resummationModel.lowEnergyTarget handoff.resummationModel.system
      handoff.resummationModel.momentum handoff.resummationModel.regime
      handoff.predictionModel.system handoff.predictionModel.target
      handoff.predictionModel.regime handoff.predictionModel.sector

/--
An actually composed EFT route retains the direct two-body result, the
independent subsystem/calculation handoff, and the direct renormalized
prediction. Neither completed endpoint alone identifies the intermediate
paper-local physics.
-/
def NonvacuousResummationGroundedRenormalizedPredictionAt
    (handoff :
      ResummedSectorRenormalizedPredictionHandoff
        ResummationSystem Momentum ResummationRegime ResummedDescription
          LowEnergyTarget System Target Effective Scale Regime Observable
            Value Parameter) : Prop :=
  handoff.resummationModel.NonvacuousLargeScatteringLengthResummationAt ∧
    handoff.SelectedResummedRenormalizationHandoffAt ∧
      handoff.predictionModel.NonvacuousRenormalizedPredictionAt

theorem resummation_handoff_and_renormalized_prediction_realize_composition
    (handoff :
      ResummedSectorRenormalizedPredictionHandoff
        ResummationSystem Momentum ResummationRegime ResummedDescription
          LowEnergyTarget System Target Effective Scale Regime Observable
            Value Parameter)
    (resummation :
      handoff.resummationModel.NonvacuousLargeScatteringLengthResummationAt)
    (calculationHandoff : handoff.SelectedResummedRenormalizationHandoffAt)
    (prediction : handoff.predictionModel.NonvacuousRenormalizedPredictionAt) :
    handoff.NonvacuousResummationGroundedRenormalizedPredictionAt :=
  ⟨resummation, calculationHandoff, prediction⟩

theorem composed_prediction_retains_two_body_resummation_and_handoff
    (handoff :
      ResummedSectorRenormalizedPredictionHandoff
        ResummationSystem Momentum ResummationRegime ResummedDescription
          LowEnergyTarget System Target Effective Scale Regime Observable
            Value Parameter)
    (composed :
      handoff.NonvacuousResummationGroundedRenormalizedPredictionAt) :
    handoff.resummationModel.NonvacuousLargeScatteringLengthResummationAt ∧
      handoff.SelectedResummedRenormalizationHandoffAt :=
  ⟨composed.1, composed.2.1⟩

theorem composed_prediction_retains_nonvacuous_renormalized_result
    (handoff :
      ResummedSectorRenormalizedPredictionHandoff
        ResummationSystem Momentum ResummationRegime ResummedDescription
          LowEnergyTarget System Target Effective Scale Regime Observable
            Value Parameter)
    (composed :
      handoff.NonvacuousResummationGroundedRenormalizedPredictionAt) :
    handoff.predictionModel.NonvacuousRenormalizedPredictionAt :=
  composed.2.2

end ResummedSectorRenormalizedPredictionHandoff

namespace RenormalizedPredictionContext

variable
  {System : Type uSystem} {Target : Type uTarget}
  {Effective : Type uEffective} {Scale : Type uScale}
  {Regime : Type uRegime} {Observable : Type uObservable}
  {Value : Type uValue} {Parameter : Type uParameter}
  (context :
    RenormalizedPredictionContext
      System Target Effective Scale Regime Observable Value Parameter)

/-- The complete proof-free model fixed by this context. -/
def calculationModel :
    RenormalizedPredictionCalculationModel
      System Target Effective Scale Regime Observable Value Parameter where
  system := context.selectedSystem
  target := context.selectedTargetDescription
  regime := context.selectedRegimeValue
  sector := context.selectedObservableSector
  foundation := context.foundation
  selectedPhysicalSystem := context.selectedPhysicalSystem
  selectedTarget := context.selectedTarget
  selectedRegime := context.selectedRegime
  selectedSector := context.selectedSector
  parameterFlowCalculation := context.parameterFlowCalculation
  allScaleMatchingCalculation := context.allScaleMatchingCalculation

def SelectedRenormalizedPredictionSemanticsAt
    (model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter) :
    Prop :=
  model = context.calculationModel

def RenormalizationSetupAt
    (_context :
      RenormalizedPredictionContext
        System Target Effective Scale Regime Observable Value Parameter)
    (model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter) :
    Prop :=
  model.selectedPhysicalSystem model.system ∧
    model.selectedTarget model.system model.target ∧
      model.selectedRegime model.system model.regime ∧
        model.selectedSector model.system model.sector

/-- Exact selected semantics together with the inhabited pre-calculation setup. -/
def SelectedRenormalizedPredictionSetupAt
    (model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter) :
    Prop :=
  context.SelectedRenormalizedPredictionSemanticsAt model ∧
    context.RenormalizationSetupAt model

def ParameterFlowCalculationAt
    (_context :
      RenormalizedPredictionContext
        System Target Effective Scale Regime Observable Value Parameter)
    (model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter) :
    Prop :=
  model.parameterFlowCalculation model.system

def AllScaleMatchingCalculationAt
    (_context :
      RenormalizedPredictionContext
        System Target Effective Scale Regime Observable Value Parameter)
    (model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter) :
    Prop :=
  model.allScaleMatchingCalculation model.system

/-- Interpret the paper-local flow calculation as nonconstant parameters. -/
def ParameterFlowBridgeAt
    (_context :
      RenormalizedPredictionContext
        System Target Effective Scale Regime Observable Value Parameter)
    (model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter) :
    Prop :=
  model.parameterFlowCalculation model.system →
    model.foundation.ParametersRun

/-- Interpret the matching calculation as agreement at every selected scale. -/
def AllScaleMatchingBridgeAt
    (_context :
      RenormalizedPredictionContext
        System Target Effective Scale Regime Observable Value Parameter)
    (model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter) :
    Prop :=
  model.allScaleMatchingCalculation model.system →
    ∀ scale,
      model.foundation.MatchedAt
        model.target scale model.regime model.sector

def RenormalizationRouteApplicableAt
    (model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter) :
    Prop :=
  context.SelectedRenormalizedPredictionSemanticsAt model ∧
    context.RenormalizationSetupAt model ∧
      context.ParameterFlowCalculationAt model ∧
        context.AllScaleMatchingCalculationAt model ∧
          context.ParameterFlowBridgeAt model ∧
            context.AllScaleMatchingBridgeAt model ∧
              model.foundation.TargetPredictionActiveAt
                model.target model.regime model.sector

/-- Direct established content; implication-valued bridges are reconstructed. -/
def EstablishedRenormalizedPredictionAt
    (model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter) :
    Prop :=
  context.SelectedRenormalizedPredictionSemanticsAt model ∧
    model.NonvacuousRenormalizedPredictionAt ∧
      model.foundation.PredictionsAgreeAcrossScalesAt
        model.regime model.sector

def toStructuralExplanationContext
    (model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter) :
    StructuralExplanationContext
      (RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter)
      (RenormalizedPredictionConstraint
        System Target Effective Scale Regime Observable Value Parameter)
      (RenormalizedPredictionPhenomenon System Target Regime Observable)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint = model.selectedRenormalizedPredictionConstraint ∧
        scope = () ∧
          context.RenormalizationRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon = model.selectedRenormalizedPredictionPhenomenon ∧
        scope = () ∧
          candidate.NonvacuousRenormalizedPredictionAt ∧
            candidate.foundation.PredictionsAgreeAcrossScalesAt
              candidate.regime candidate.sector

/-- Ordinary structural explanation of one selected renormalized prediction. -/
def DirectStructuralRenormalizedPredictionExplanationAt
    (model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter) :
    Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedRenormalizedPredictionPhenomenon ()

def toSourceSensitiveStructuralExplanationContext
    (model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter)
      (RenormalizedPredictionDerivationConstraint
        System Target Effective Scale Regime Observable Value Parameter
          Derivation)
      (RenormalizedPredictionPhenomenon System Target Regime Observable)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint =
          model.selectedRenormalizedPredictionDerivationConstraint
            sourceDerivation derivationObtains ∧
        scope = () ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedRenormalizedPredictionConstraint scope
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/--
Source-sensitive structural explanation of one selected renormalized
prediction. The source relation is independent of the completed endpoint.
-/
def DirectSourceStructuralRenormalizedPredictionExplanationAt
    (model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains
    model model.selectedRenormalizedPredictionPhenomenon ()

def toEmpiricalContext
    (_context :
      RenormalizedPredictionContext
        System Target Effective Scale Regime Observable Value Parameter)
    (model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter)
    (interpretation :
      RenormalizedPredictionInterpretation
        System Target Effective Regime Observable Value) :
    EmpiricalContext
      System (RenormalizationDescription Target Effective)
        Regime Observable Value where
  observableIn := model.foundation.observableIn
  predicts
    | .target target, observable, value =>
        model.foundation.targetPredicts target observable value
    | .effective effective, observable, value =>
        model.foundation.effectivePredicts effective observable value
  describes
    | .target target, system, regime =>
        interpretation.targetDescribes target system regime
    | .effective effective, system, regime =>
        interpretation.effectiveDescribes effective system regime
  obtains := interpretation.physicalObtains

def TargetEmpiricallyAdequateAt
    (interpretation :
      RenormalizedPredictionInterpretation
        System Target Effective Regime Observable Value)
    (model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter) :
    Prop :=
  (context.toEmpiricalContext model interpretation).EmpiricallyAdequate
    (.target model.target) model.system model.regime model.sector

def EffectiveEmpiricallyAdequateAt
    (interpretation :
      RenormalizedPredictionInterpretation
        System Target Effective Regime Observable Value)
    (model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter)
    (scale : Scale) : Prop :=
  (context.toEmpiricalContext model interpretation).EmpiricallyAdequate
    (.effective (model.foundation.effectiveAt scale))
      model.system model.regime model.sector

def EveryEffectiveScaleRepresentsAt
    (_context :
      RenormalizedPredictionContext
        System Target Effective Scale Regime Observable Value Parameter)
    (interpretation :
      RenormalizedPredictionInterpretation
        System Target Effective Regime Observable Value)
    (model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter) :
    Prop :=
  ∀ scale,
    interpretation.effectiveDescribes
      (model.foundation.effectiveAt scale) model.system model.regime

/-- Empirical grounding is independent of the technical calculations. -/
def EmpiricalGroundingRouteApplicableAt
    (interpretation :
      RenormalizedPredictionInterpretation
        System Target Effective Regime Observable Value)
    (model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter) :
    Prop :=
  context.SelectedRenormalizedPredictionSemanticsAt model ∧
    context.RenormalizationSetupAt model ∧
      context.TargetEmpiricallyAdequateAt interpretation model ∧
        context.EveryEffectiveScaleRepresentsAt interpretation model

/--
The scale-independent prediction is physically grounded only after the target
is empirically adequate and every effective description represents the same
system and is empirically adequate there.
-/
def PhysicallyGroundedScaleIndependenceAt
    (interpretation :
      RenormalizedPredictionInterpretation
        System Target Effective Regime Observable Value)
    (model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter) :
    Prop :=
  context.TargetEmpiricallyAdequateAt interpretation model ∧
    context.EveryEffectiveScaleRepresentsAt interpretation model ∧
      model.foundation.NonvacuousScaleIndependentPredictionsAt
          model.regime model.sector ∧
        ∀ scale,
          context.EffectiveEmpiricallyAdequateAt
            interpretation model scale

/--
The stronger result retains the complete technical route and the independent
empirical grounding route, then establishes adequacy at every selected scale
and physically grounded scale independence.
-/
def EmpiricallyGroundedRenormalizedPredictionAt
    (interpretation :
      RenormalizedPredictionInterpretation
        System Target Effective Regime Observable Value)
    (model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter) :
    Prop :=
  context.EstablishedRenormalizedPredictionAt model ∧
    context.EmpiricalGroundingRouteApplicableAt interpretation model ∧
      (∀ scale,
        context.EffectiveEmpiricallyAdequateAt
          interpretation model scale) ∧
        context.PhysicallyGroundedScaleIndependenceAt
          interpretation model

def RenormalizedPredictionClaimHoldsAt
    (interpretation :
      RenormalizedPredictionInterpretation
        System Target Effective Regime Observable Value)
    (model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter) :
    RenormalizedPredictionClaim → Prop
  | .selectedRenormalizedPredictionSemantics =>
      context.SelectedRenormalizedPredictionSemanticsAt model
  | .renormalizationSetup =>
      context.RenormalizationSetupAt model
  | .parameterFlowCalculation =>
      context.ParameterFlowCalculationAt model
  | .allScaleMatchingCalculation =>
      context.AllScaleMatchingCalculationAt model
  | .parameterFlowBridge =>
      context.ParameterFlowBridgeAt model
  | .allScaleMatchingBridge =>
      context.AllScaleMatchingBridgeAt model
  | .renormalizationRouteApplicable =>
      context.RenormalizationRouteApplicableAt model
  | .targetPredictionActive =>
      model.foundation.TargetPredictionActiveAt
        model.target model.regime model.sector
  | .parametersRun => model.foundation.ParametersRun
  | .allScaleMatching =>
      ∀ scale,
        model.foundation.MatchedAt
          model.target scale model.regime model.sector
  | .crossScalePredictionAgreement =>
      model.foundation.PredictionsAgreeAcrossScalesAt
        model.regime model.sector
  | .nonvacuousRenormalizedPrediction =>
      model.NonvacuousRenormalizedPredictionAt
  | .physicalScaleIndependence =>
      context.PhysicallyGroundedScaleIndependenceAt
        interpretation model
  | .targetEmpiricalAdequacy =>
      context.TargetEmpiricallyAdequateAt interpretation model
  | .everyEffectiveScaleRepresents =>
      context.EveryEffectiveScaleRepresentsAt interpretation model
  | .empiricalGroundingRouteApplicable =>
      context.EmpiricalGroundingRouteApplicableAt interpretation model
  | .everyEffectiveScaleEmpiricallyAdequate =>
      ∀ scale,
        context.EffectiveEmpiricallyAdequateAt
          interpretation model scale
  | .empiricallyGroundedRenormalizedPrediction =>
      context.EmpiricallyGroundedRenormalizedPredictionAt
        interpretation model

def renormalizedPredictionTheoryAt
    (_context :
      RenormalizedPredictionContext
        System Target Effective Scale Regime Observable Value Parameter)
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter) :
    RenormalizedPredictionTheory
      Theory System Target Effective Scale Regime Observable Value Parameter :=
  ⟨theory, model⟩

def renormalizedPredictionWorldAt
    (_context :
      RenormalizedPredictionContext
        System Target Effective Scale Regime Observable Value Parameter)
    {World : Type uWorld}
    (world : World)
    (model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter) :
    RenormalizedPredictionWorld
      World System Target Effective Scale Regime Observable Value Parameter :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      RenormalizedPredictionTheoryModelInterpretation
        Theory World System Target Effective Scale Regime Observable
          Value Parameter) :
    TheoryModelContext
      (RenormalizedPredictionWorld
        World System Target Effective Scale Regime Observable Value Parameter)
      (RenormalizedPredictionTheory
        Theory System Target Effective Scale Regime Observable Value Parameter)
      (RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter)
      RenormalizedPredictionClaim Unit where
  modelOf model theory :=
    theory.model = model ∧
      context.SelectedRenormalizedPredictionSetupAt model ∧
        interpretation.theoryUsesRenormalizedPredictionModel
          theory.theory model
  represents model world _scope :=
    world.model = model ∧
      context.SelectedRenormalizedPredictionSetupAt model ∧
        interpretation.renormalizedPredictionModelRepresentsWorld
          model world.world
  modelEntails model claim _scope :=
    context.SelectedRenormalizedPredictionSemanticsAt model ∧
      context.RenormalizedPredictionClaimHoldsAt
        interpretation.empiricalInterpretation model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesRenormalizedPredictionModel
        theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.renormalizedPredictionModelRepresentsWorld
        world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      RenormalizedPredictionTheoryModelInterpretation
        Theory World System Target Effective Scale Regime Observable
          Value Parameter)
    (theory : Theory) (world : World)
    (model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter) :
    Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (context.renormalizedPredictionTheoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (context.renormalizedPredictionWorldAt world model) ()

def TheoryModelGroundedRenormalizedPredictionAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      RenormalizedPredictionTheoryModelInterpretation
        Theory World System Target Effective Scale Regime Observable
          Value Parameter)
    (theory : Theory) (world : World)
    (model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter) :
    Prop :=
  context.EmpiricallyGroundedRenormalizedPredictionAt
      interpretation.empiricalInterpretation model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_calculations_and_bridges_make_route_applicable
    {model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter}
    (selectedSetup :
      context.SelectedRenormalizedPredictionSetupAt model)
    (flowCalculation : context.ParameterFlowCalculationAt model)
    (matchingCalculation : context.AllScaleMatchingCalculationAt model)
    (flowBridge : context.ParameterFlowBridgeAt model)
    (matchingBridge : context.AllScaleMatchingBridgeAt model)
    (targetActive :
      model.foundation.TargetPredictionActiveAt
        model.target model.regime model.sector) :
    context.RenormalizationRouteApplicableAt model :=
  ⟨selectedSetup.1, selectedSetup.2, flowCalculation, matchingCalculation,
    flowBridge, matchingBridge, targetActive⟩

theorem applicable_route_establishes_renormalized_prediction
    {model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter}
    (applicable : context.RenormalizationRouteApplicableAt model) :
    context.EstablishedRenormalizedPredictionAt model := by
  have flow :=
    applicable.2.2.2.2.1 applicable.2.2.1
  have matched :=
    applicable.2.2.2.2.2.1 applicable.2.2.2.1
  have invariant :=
    matching_at_every_scale_implies_prediction_agreement_across_scales
      model.foundation model.target model.regime model.sector matched
  have distinctScales :
      ∃ leftScale rightScale : Scale, leftScale ≠ rightScale := by
    obtain ⟨leftScale, rightScale, parametersDiffer⟩ := flow
    refine ⟨leftScale, rightScale, ?_⟩
    intro scalesEqual
    subst rightScale
    exact parametersDiffer rfl
  have nonvacuousPrediction :=
    all_scale_matching_and_active_target_establish_nonvacuous_scale_independent_predictions
      model.foundation model.target model.regime model.sector
      distinctScales applicable.2.2.2.2.2.2 matched
  exact
    ⟨applicable.1,
      ⟨applicable.2.1.1, applicable.2.1.2.1,
        applicable.2.1.2.2.1, applicable.2.1.2.2.2,
        applicable.2.2.1, applicable.2.2.2.1,
        applicable.2.2.2.2.2.2, flow, matched,
        nonvacuousPrediction⟩,
      invariant⟩

/--
The raw running-plus-matching route structurally explains the selected
nonvacuous cross-scale prediction without consuming the output-led endpoint.
-/
theorem applicable_route_realizes_structural_renormalized_prediction_explanation
    {model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter}
    (applicable : context.RenormalizationRouteApplicableAt model) :
    context.DirectStructuralRenormalizedPredictionExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model)
    model model.selectedRenormalizedPredictionConstraint
      model.selectedRenormalizedPredictionPhenomenon ()
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with ⟨rfl, _constraint, _scope, candidateRoute⟩
    have established :=
      context.applicable_route_establishes_renormalized_prediction
        candidateRoute
    exact ⟨rfl, rfl, rfl, established.2.1, established.2.2⟩

/--
A realized typed paper derivation and raw renormalization route explain the
selected prediction without consuming the established endpoint or ordinary
explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_renormalized_prediction_explanation
    {model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable : context.RenormalizationRouteApplicableAt model) :
    context.DirectSourceStructuralRenormalizedPredictionExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedRenormalizedPredictionDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedRenormalizedPredictionPhenomenon ()
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, applicable⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceScope, _sourceRealized,
        _sameCandidate, _ordinaryConstraint, _ordinaryScope, candidateRoute⟩
    have established :=
      context.applicable_route_establishes_renormalized_prediction
        candidateRoute
    exact ⟨rfl, rfl, rfl, established.2.1, established.2.2⟩

/-- Source-sensitive explanation exposes its typed paper derivation. -/
theorem
    source_structural_renormalized_prediction_explanation_exposes_derivation
    {model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralRenormalizedPredictionExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary structural explanation. -/
theorem
    source_structural_renormalized_prediction_explanation_entails_ordinary_explanation
    {model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralRenormalizedPredictionExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralRenormalizedPredictionExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context
      |>.applicable_route_realizes_structural_renormalized_prediction_explanation
        satisfies.2.2.2.2.2.2.2

/-- Structural explanation entails the selected output-led prediction. -/
theorem
    structural_renormalized_prediction_explanation_entails_established_prediction
    {model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter}
    (explanation :
      context.DirectStructuralRenormalizedPredictionExplanationAt model) :
    context.EstablishedRenormalizedPredictionAt model := by
  rcases explanation with ⟨_constraint, satisfies, necessitates⟩
  have obtains := necessitates model satisfies
  exact
    ⟨satisfies.2.2.2.1, obtains.2.2.2.1, obtains.2.2.2.2⟩

theorem established_prediction_iff_selected_nonvacuous_and_agreement
    {model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter} :
    context.EstablishedRenormalizedPredictionAt model ↔
      context.SelectedRenormalizedPredictionSemanticsAt model ∧
        model.NonvacuousRenormalizedPredictionAt ∧
          model.foundation.PredictionsAgreeAcrossScalesAt
            model.regime model.sector :=
  Iff.rfl

/--
An established renormalized prediction exhibits direct nonvacuous content at
its selected model. Parameter running supplies two distinct scales, while the
active target prediction and all-scale matching supply one common effective
prediction at those scales.
-/
theorem established_prediction_exhibits_nonvacuous_renormalized_prediction
    {model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter}
    (established : context.EstablishedRenormalizedPredictionAt model) :
    model.NonvacuousRenormalizedPredictionAt :=
  established.2.1

theorem setup_target_adequacy_and_effective_representation_make_empirical_route_applicable
    (interpretation :
      RenormalizedPredictionInterpretation
        System Target Effective Regime Observable Value)
    {model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter}
    (selectedSetup :
      context.SelectedRenormalizedPredictionSetupAt model)
    (targetAdequate :
      context.TargetEmpiricallyAdequateAt interpretation model)
    (effectiveRepresentations :
      context.EveryEffectiveScaleRepresentsAt interpretation model) :
    context.EmpiricalGroundingRouteApplicableAt interpretation model :=
  ⟨selectedSetup.1, selectedSetup.2,
    targetAdequate, effectiveRepresentations⟩

/--
All-scale matching becomes substantive empirical equivalence only when the
target has an actual prediction in the selected sector.
-/
theorem matching_realizes_target_effective_prediction_equivalence
    (interpretation :
      RenormalizedPredictionInterpretation
        System Target Effective Regime Observable Value)
    {model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter}
    {scale : Scale}
    (targetActive :
      (context.toEmpiricalContext model interpretation).toPredictionContext
        |>.ActivePredictionSectorAt
          (.target model.target) model.regime model.sector)
    (matched :
      model.foundation.MatchedAt
        model.target scale model.regime model.sector) :
    (context.toEmpiricalContext model interpretation).toPredictionContext
      |>.EmpiricallyEquivalent
        (.target model.target)
        (.effective (model.foundation.effectiveAt scale))
        model.regime model.sector := by
  refine ⟨?_, ?_⟩
  · obtain ⟨observable, value, inSector, observableIn, targetPrediction⟩ :=
      targetActive
    exact
      ⟨observable, value, inSector, observableIn, targetPrediction,
        (matched observable inSector observableIn value).2 targetPrediction⟩
  intro observable inSector observableIn value
  exact (matched observable inSector observableIn value).symm

theorem applicable_routes_establish_empirically_grounded_prediction
    (interpretation :
      RenormalizedPredictionInterpretation
        System Target Effective Regime Observable Value)
    {model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter}
    (technical : context.RenormalizationRouteApplicableAt model)
    (empirical :
      context.EmpiricalGroundingRouteApplicableAt interpretation model) :
    context.EmpiricallyGroundedRenormalizedPredictionAt
      interpretation model := by
  have established :=
    context.applicable_route_establishes_renormalized_prediction technical
  have direct :=
    context.established_prediction_exhibits_nonvacuous_renormalized_prediction
      established
  have matched := direct.2.2.2.2.2.2.2.2.1
  have everyEffectiveAdequate :
      ∀ scale,
        context.EffectiveEmpiricallyAdequateAt
          interpretation model scale := by
    intro scale
    exact
      empirical_adequacy_transfers_across_prediction_equivalence
        (context.toEmpiricalContext model interpretation)
        (.target model.target)
        (.effective (model.foundation.effectiveAt scale))
        model.system model.regime model.sector
        empirical.2.2.1
        (empirical.2.2.2 scale)
        (context.matching_realizes_target_effective_prediction_equivalence
          interpretation empirical.2.2.1.2.1
            (matched scale))
  have nonvacuousScaleIndependentPredictions :
      model.foundation.NonvacuousScaleIndependentPredictionsAt
        model.regime model.sector :=
    direct.2.2.2.2.2.2.2.2.2
  have physicallyGroundedScaleIndependence :
      context.PhysicallyGroundedScaleIndependenceAt
        interpretation model :=
    ⟨empirical.2.2.1, empirical.2.2.2,
      nonvacuousScaleIndependentPredictions, everyEffectiveAdequate⟩
  exact
    ⟨established, empirical, everyEffectiveAdequate,
      physicallyGroundedScaleIndependence⟩

theorem empirically_grounded_prediction_realizes_every_shared_claim
    (interpretation :
      RenormalizedPredictionInterpretation
        System Target Effective Regime Observable Value)
    {model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter}
    (grounded :
      context.EmpiricallyGroundedRenormalizedPredictionAt
        interpretation model) :
    ∀ claim,
      context.RenormalizedPredictionClaimHoldsAt
        interpretation model claim := by
  rcases grounded with
    ⟨⟨selected, direct, agreement⟩, empirical, everyAdequate,
      physicalIndependence⟩
  rcases direct with
    ⟨physicalSystem, target, regime, sector, flowCalculation,
      matchingCalculation, targetActive, parametersRun, matched,
      nonvacuousPrediction⟩
  let setup : context.RenormalizationSetupAt model :=
    ⟨physicalSystem, target, regime, sector⟩
  let flowBridge : context.ParameterFlowBridgeAt model :=
    fun _calculation => parametersRun
  let matchingBridge : context.AllScaleMatchingBridgeAt model :=
    fun _calculation => matched
  let route : context.RenormalizationRouteApplicableAt model :=
    ⟨selected, setup, flowCalculation, matchingCalculation,
      flowBridge, matchingBridge, targetActive⟩
  let directResult : model.NonvacuousRenormalizedPredictionAt :=
    ⟨physicalSystem, target, regime, sector, flowCalculation,
      matchingCalculation, targetActive, parametersRun, matched,
      nonvacuousPrediction⟩
  let established : context.EstablishedRenormalizedPredictionAt model :=
    ⟨selected, directResult, agreement⟩
  intro claim
  cases claim with
  | selectedRenormalizedPredictionSemantics => exact selected
  | renormalizationSetup => exact setup
  | parameterFlowCalculation => exact flowCalculation
  | allScaleMatchingCalculation => exact matchingCalculation
  | parameterFlowBridge => exact flowBridge
  | allScaleMatchingBridge => exact matchingBridge
  | renormalizationRouteApplicable => exact route
  | targetPredictionActive => exact targetActive
  | parametersRun => exact parametersRun
  | allScaleMatching => exact matched
  | crossScalePredictionAgreement => exact agreement
  | nonvacuousRenormalizedPrediction => exact directResult
  | physicalScaleIndependence => exact physicalIndependence
  | targetEmpiricalAdequacy => exact empirical.2.2.1
  | everyEffectiveScaleRepresents => exact empirical.2.2.2
  | empiricalGroundingRouteApplicable => exact empirical
  | everyEffectiveScaleEmpiricallyAdequate => exact everyAdequate
  | empiricallyGroundedRenormalizedPrediction =>
      change
        context.EmpiricallyGroundedRenormalizedPredictionAt
          interpretation model
      exact
        ⟨established, empirical, everyAdequate, physicalIndependence⟩

/--
Ground the exact selected model from setup, theory use, world representation,
and explicit claim-transfer bridges. Neither calculation nor either completed
route is a grounding premise.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      RenormalizedPredictionTheoryModelInterpretation
        Theory World System Target Effective Scale Regime Observable
          Value Parameter)
    (theory : Theory) (world : World)
    (model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter)
    (selectedSetup :
      context.SelectedRenormalizedPredictionSetupAt model)
    (theoryUses :
      interpretation.theoryUsesRenormalizedPredictionModel theory model)
    (represents :
      interpretation.renormalizedPredictionModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.RenormalizedPredictionClaimHoldsAt
            interpretation.empiricalInterpretation model claim →
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.RenormalizedPredictionClaimHoldsAt
            interpretation.empiricalInterpretation model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (context.renormalizedPredictionTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (context.renormalizedPredictionWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selectedSetup, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion.2⟩

theorem theory_model_grounding_exposes_selected_setup
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      RenormalizedPredictionTheoryModelInterpretation
        Theory World System Target Effective Scale Regime Observable
          Value Parameter}
    {theory : Theory} {world : World}
    {model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedRenormalizedPredictionSetupAt model :=
  grounding.1.1.2.1

theorem established_prediction_exposes_selected_semantics
    {model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter}
    (established : context.EstablishedRenormalizedPredictionAt model) :
    context.SelectedRenormalizedPredictionSemanticsAt model :=
  established.1

theorem established_prediction_exposes_parameter_flow
    {model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter}
    (established : context.EstablishedRenormalizedPredictionAt model) :
    model.foundation.ParametersRun :=
  established.2.1.2.2.2.2.2.2.2.1

theorem established_prediction_exposes_complete_setup
    {model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter}
    (established : context.EstablishedRenormalizedPredictionAt model) :
    context.RenormalizationSetupAt model :=
  ⟨established.2.1.1, established.2.1.2.1,
    established.2.1.2.2.1, established.2.1.2.2.2.1⟩

theorem established_prediction_exposes_paper_calculations
    {model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter}
    (established : context.EstablishedRenormalizedPredictionAt model) :
    context.ParameterFlowCalculationAt model ∧
      context.AllScaleMatchingCalculationAt model :=
  ⟨established.2.1.2.2.2.2.1,
    established.2.1.2.2.2.2.2.1⟩

theorem established_prediction_exposes_route_bridges
    {model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter}
    (established : context.EstablishedRenormalizedPredictionAt model) :
    context.ParameterFlowBridgeAt model ∧
      context.AllScaleMatchingBridgeAt model :=
  ⟨(fun _calculation =>
      context.established_prediction_exposes_parameter_flow established),
    (fun _calculation =>
      established.2.1.2.2.2.2.2.2.2.2.1)⟩

theorem established_prediction_exposes_active_target_prediction
    {model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter}
    (established : context.EstablishedRenormalizedPredictionAt model) :
    model.foundation.TargetPredictionActiveAt
      model.target model.regime model.sector :=
  established.2.1.2.2.2.2.2.2.1

theorem established_prediction_exposes_all_scale_matching
    {model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter}
    (established : context.EstablishedRenormalizedPredictionAt model) :
    ∀ scale,
      model.foundation.MatchedAt
        model.target scale model.regime model.sector :=
  established.2.1.2.2.2.2.2.2.2.2.1

theorem established_prediction_exposes_cross_scale_prediction_agreement
    {model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter}
    (established : context.EstablishedRenormalizedPredictionAt model) :
    model.foundation.PredictionsAgreeAcrossScalesAt
      model.regime model.sector :=
  established.2.2

theorem established_prediction_exposes_complete_route
    {model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter}
    (established : context.EstablishedRenormalizedPredictionAt model) :
    context.RenormalizationRouteApplicableAt model :=
  ⟨established.1,
    context.established_prediction_exposes_complete_setup established,
    (context.established_prediction_exposes_paper_calculations established).1,
    (context.established_prediction_exposes_paper_calculations established).2,
    (context.established_prediction_exposes_route_bridges established).1,
    (context.established_prediction_exposes_route_bridges established).2,
    context.established_prediction_exposes_active_target_prediction
      established⟩

theorem grounded_prediction_exposes_complete_technical_route
    (interpretation :
      RenormalizedPredictionInterpretation
        System Target Effective Regime Observable Value)
    {model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter}
    (grounded :
      context.EmpiricallyGroundedRenormalizedPredictionAt
        interpretation model) :
    context.RenormalizationRouteApplicableAt model :=
  context.established_prediction_exposes_complete_route grounded.1

theorem grounded_prediction_exposes_empirical_grounding_route
    (interpretation :
      RenormalizedPredictionInterpretation
        System Target Effective Regime Observable Value)
    {model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter}
    (grounded :
      context.EmpiricallyGroundedRenormalizedPredictionAt
        interpretation model) :
    context.EmpiricalGroundingRouteApplicableAt interpretation model :=
  grounded.2.1

theorem grounded_prediction_is_empirically_adequate_at_every_scale
    (interpretation :
      RenormalizedPredictionInterpretation
        System Target Effective Regime Observable Value)
    {model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter}
    (grounded :
      context.EmpiricallyGroundedRenormalizedPredictionAt
        interpretation model) :
    ∀ scale,
      context.EffectiveEmpiricallyAdequateAt
        interpretation model scale :=
  grounded.2.2.1

theorem grounded_prediction_exposes_physical_scale_independence
    (interpretation :
      RenormalizedPredictionInterpretation
        System Target Effective Regime Observable Value)
    {model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter}
    (grounded :
      context.EmpiricallyGroundedRenormalizedPredictionAt
        interpretation model) :
    context.PhysicallyGroundedScaleIndependenceAt
      interpretation model :=
  grounded.2.2.2

theorem physically_grounded_scale_independence_exhibits_shared_physical_outcome
    (interpretation :
      RenormalizedPredictionInterpretation
        System Target Effective Regime Observable Value)
    {model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter}
    (physical :
      context.PhysicallyGroundedScaleIndependenceAt
        interpretation model) :
    ∃ leftScale rightScale observable value,
      leftScale ≠ rightScale ∧
        model.sector observable ∧
          model.foundation.observableIn observable model.regime ∧
            model.foundation.effectivePredicts
                (model.foundation.effectiveAt leftScale) observable value ∧
              model.foundation.effectivePredicts
                  (model.foundation.effectiveAt rightScale)
                  observable value ∧
                interpretation.physicalObtains
                  model.system observable value := by
  obtain
    ⟨leftScale, rightScale, observable, value, distinct,
      inSector, observableIn, leftPrediction, rightPrediction⟩ :=
      physical.2.2.1.1
  have physicalOutcome :=
    ((physical.2.2.2 leftScale).2.2
      observable inSector observableIn value).1 leftPrediction
  exact
    ⟨leftScale, rightScale, observable, value, distinct,
      inSector, observableIn, leftPrediction, rightPrediction,
      physicalOutcome⟩

theorem grounded_effective_prediction_agrees_with_physical_outcome
    (interpretation :
      RenormalizedPredictionInterpretation
        System Target Effective Regime Observable Value)
    {model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter}
    (grounded :
      context.EmpiricallyGroundedRenormalizedPredictionAt
        interpretation model)
    {scale : Scale} {observable : Observable}
    (inSector : model.sector observable)
    (observableIn :
      model.foundation.observableIn observable model.regime)
    (value : Value) :
    model.foundation.effectivePredicts
        (model.foundation.effectiveAt scale) observable value ↔
      interpretation.physicalObtains model.system observable value :=
  (grounded.2.2.1 scale).2.2
    observable inSector observableIn value

theorem empirically_grounded_prediction_and_theory_model_grounding_establish_grounded_prediction
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      RenormalizedPredictionTheoryModelInterpretation
        Theory World System Target Effective Scale Regime Observable
          Value Parameter}
    {theory : Theory} {world : World}
    {model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter}
    (established :
      context.EmpiricallyGroundedRenormalizedPredictionAt
        interpretation.empiricalInterpretation model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedRenormalizedPredictionAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem theory_model_grounded_prediction_exposes_complete_technical_route
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      RenormalizedPredictionTheoryModelInterpretation
        Theory World System Target Effective Scale Regime Observable
          Value Parameter}
    {theory : Theory} {world : World}
    {model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter}
    (grounded :
      context.TheoryModelGroundedRenormalizedPredictionAt
        interpretation theory world model) :
    context.RenormalizationRouteApplicableAt model :=
  context.established_prediction_exposes_complete_route grounded.1.1

theorem theory_model_grounded_prediction_exposes_empirical_route
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      RenormalizedPredictionTheoryModelInterpretation
        Theory World System Target Effective Scale Regime Observable
          Value Parameter}
    {theory : Theory} {world : World}
    {model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter}
    (grounded :
      context.TheoryModelGroundedRenormalizedPredictionAt
        interpretation theory world model) :
    context.EmpiricalGroundingRouteApplicableAt
      interpretation.empiricalInterpretation model :=
  grounded.1.2.1

theorem theory_model_grounded_prediction_exposes_theory_and_world_bridges
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      RenormalizedPredictionTheoryModelInterpretation
        Theory World System Target Effective Scale Regime Observable
          Value Parameter}
    {theory : Theory} {world : World}
    {model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter}
    (grounded :
      context.TheoryModelGroundedRenormalizedPredictionAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem theory_model_grounded_prediction_is_empirically_adequate_at_every_scale
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      RenormalizedPredictionTheoryModelInterpretation
        Theory World System Target Effective Scale Regime Observable
          Value Parameter}
    {theory : Theory} {world : World}
    {model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter}
    (grounded :
      context.TheoryModelGroundedRenormalizedPredictionAt
        interpretation theory world model) :
    ∀ scale,
      context.EffectiveEmpiricallyAdequateAt
        interpretation.empiricalInterpretation model scale :=
  grounded.1.2.2.1

theorem theory_model_grounded_prediction_exposes_physical_scale_independence
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      RenormalizedPredictionTheoryModelInterpretation
        Theory World System Target Effective Scale Regime Observable
          Value Parameter}
    {theory : Theory} {world : World}
    {model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter}
    (grounded :
      context.TheoryModelGroundedRenormalizedPredictionAt
        interpretation theory world model) :
    context.PhysicallyGroundedScaleIndependenceAt
      interpretation.empiricalInterpretation model :=
  grounded.1.2.2.2

theorem theory_model_grounded_prediction_transfers_all_claims
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      RenormalizedPredictionTheoryModelInterpretation
        Theory World System Target Effective Scale Regime Observable
          Value Parameter}
    {theory : Theory} {world : World}
    {model :
      RenormalizedPredictionCalculationModel
        System Target Effective Scale Regime Observable Value Parameter}
    (grounded :
      context.TheoryModelGroundedRenormalizedPredictionAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails
          (context.renormalizedPredictionTheoryAt theory model)
          claim ()) ∧
        (context.toTheoryModelContext interpretation
          |>.trueIn
            (context.renormalizedPredictionWorldAt world model)
            claim ()) := by
  intro claim
  have modelConclusion :
      context.toTheoryModelContext interpretation
        |>.modelEntails model claim () :=
    ⟨grounded.1.1.1,
      context.empirically_grounded_prediction_realizes_every_shared_claim
        interpretation.empiricalInterpretation grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (context.renormalizedPredictionTheoryAt theory model)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (context.renormalizedPredictionWorldAt world model)
        claim () modelConclusion grounded.2.2⟩

namespace Countermodels

def setupWithoutFlowCalculation :
    RenormalizedPredictionContext
      Unit Unit Unit Bool Unit Unit Unit Bool where
  selectedSystem := ()
  selectedTargetDescription := ()
  selectedRegimeValue := ()
  selectedObservableSector := fun _ => True
  foundation :=
    { effectiveAt := fun _ => ()
      parameterAt := id
      observableIn := fun _ _ => True
      targetPredicts := fun _ _ _ => True
      effectivePredicts := fun _ _ _ => True }
  selectedPhysicalSystem := fun _ => True
  selectedTarget := fun _ _ => True
  selectedRegime := fun _ _ => True
  selectedSector := fun _ _ => True
  parameterFlowCalculation := fun _ => False
  allScaleMatchingCalculation := fun _ => True

def setupWithoutFlowCalculationModel :=
  setupWithoutFlowCalculation.calculationModel

theorem selected_setup_does_not_supply_parameter_flow_calculation :
    setupWithoutFlowCalculation.RenormalizationSetupAt
        setupWithoutFlowCalculationModel ∧
      ¬setupWithoutFlowCalculation.ParameterFlowCalculationAt
        setupWithoutFlowCalculationModel :=
  ⟨⟨trivial, trivial, trivial, trivial⟩, id⟩

def flowCalculationWithoutBridge :
    RenormalizedPredictionContext
      Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedSystem := ()
  selectedTargetDescription := ()
  selectedRegimeValue := ()
  selectedObservableSector := fun _ => True
  foundation :=
    { effectiveAt := fun _ => ()
      parameterAt := fun _ => ()
      observableIn := fun _ _ => True
      targetPredicts := fun _ _ _ => True
      effectivePredicts := fun _ _ _ => True }
  selectedPhysicalSystem := fun _ => True
  selectedTarget := fun _ _ => True
  selectedRegime := fun _ _ => True
  selectedSector := fun _ _ => True
  parameterFlowCalculation := fun _ => True
  allScaleMatchingCalculation := fun _ => True

def flowCalculationWithoutBridgeModel :=
  flowCalculationWithoutBridge.calculationModel

theorem flow_calculation_without_bridge_does_not_establish_parameter_run :
    flowCalculationWithoutBridge.ParameterFlowCalculationAt
        flowCalculationWithoutBridgeModel ∧
      ¬flowCalculationWithoutBridgeModel.foundation.ParametersRun := by
  refine ⟨trivial, ?_⟩
  intro running
  rcases running with ⟨leftScale, rightScale, unequal⟩
  exact unequal rfl

def matchingAtOnlyOneScale :
    ScaleMatchingContext Unit Bool Bool Unit Unit Bool Unit where
  effectiveAt := id
  parameterAt := fun _ => ()
  observableIn := fun _ _ => True
  targetPredicts := fun _ _ value => value = false
  effectivePredicts := fun scale _ value => value = scale

theorem matching_at_one_scale_does_not_supply_all_scale_matching :
    matchingAtOnlyOneScale.MatchedAt
        () false () (fun _ => True) ∧
      ¬∀ scale,
        matchingAtOnlyOneScale.MatchedAt
          () scale () (fun _ => True) := by
  constructor
  · intro observable inSector observableIn value
    rfl
  · intro allMatched
    have atTrue := allMatched true () trivial trivial false
    exact Bool.false_ne_true (atTrue.mpr rfl)

def runningWithScaleDependentPredictions :
    ScaleMatchingContext Unit Bool Bool Unit Unit Bool Bool where
  effectiveAt := id
  parameterAt := id
  observableIn := fun _ _ => True
  targetPredicts := fun _ _ value => value = false
  effectivePredicts := fun scale _ value => value = scale

theorem parameter_flow_does_not_supply_prediction_invariance :
    runningWithScaleDependentPredictions.ParametersRun ∧
      ¬runningWithScaleDependentPredictions.NonvacuousScaleIndependentPredictionsAt
        () (fun _ => True) := by
  constructor
  · exact ⟨false, true, by intro equality; cases equality⟩
  · intro invariant
    have comparison := invariant.2 false true () trivial trivial false
    exact Bool.false_ne_true (comparison.mp rfl)

def invariantWithoutParameterFlow :
    ScaleMatchingContext Unit Unit Bool Unit Unit Unit Unit where
  effectiveAt := fun _ => ()
  parameterAt := fun _ => ()
  observableIn := fun _ _ => True
  targetPredicts := fun _ _ _ => True
  effectivePredicts := fun _ _ _ => True

theorem invariant_predictions_do_not_supply_parameter_flow :
    invariantWithoutParameterFlow.NonvacuousScaleIndependentPredictionsAt
        () (fun _ => True) ∧
      ¬invariantWithoutParameterFlow.ParametersRun := by
  constructor
  · refine
      ⟨⟨false, true, (), (), ?_, trivial, trivial, trivial, trivial⟩, ?_⟩
    · intro equality
      cases equality
    · intro leftScale rightScale observable inSector observableIn value
      rfl
  · intro running
    rcases running with ⟨leftScale, rightScale, unequal⟩
    exact unequal rfl

def vacuousBridgesWithoutInputs :
    RenormalizedPredictionContext
      Unit Unit Unit Bool Unit Unit Unit Bool where
  selectedSystem := ()
  selectedTargetDescription := ()
  selectedRegimeValue := ()
  selectedObservableSector := fun _ => True
  foundation :=
    { effectiveAt := fun _ => ()
      parameterAt := id
      observableIn := fun _ _ => True
      targetPredicts := fun _ _ _ => True
      effectivePredicts := fun _ _ _ => True }
  selectedPhysicalSystem := fun _ => False
  selectedTarget := fun _ _ => True
  selectedRegime := fun _ _ => True
  selectedSector := fun _ _ => True
  parameterFlowCalculation := fun _ => False
  allScaleMatchingCalculation := fun _ => False

def vacuousBridgesWithoutInputsModel :=
  vacuousBridgesWithoutInputs.calculationModel

theorem implication_valued_bridges_without_setup_or_calculations_are_not_applicable :
    vacuousBridgesWithoutInputs.ParameterFlowBridgeAt
        vacuousBridgesWithoutInputsModel ∧
      vacuousBridgesWithoutInputs.AllScaleMatchingBridgeAt
        vacuousBridgesWithoutInputsModel ∧
      ¬vacuousBridgesWithoutInputs.RenormalizationRouteApplicableAt
        vacuousBridgesWithoutInputsModel ∧
      ¬vacuousBridgesWithoutInputs.EstablishedRenormalizedPredictionAt
        vacuousBridgesWithoutInputsModel := by
  have flowBridge :
      vacuousBridgesWithoutInputs.ParameterFlowBridgeAt
        vacuousBridgesWithoutInputsModel := by
    intro calculation
    exact False.elim calculation
  have matchingBridge :
      vacuousBridgesWithoutInputs.AllScaleMatchingBridgeAt
        vacuousBridgesWithoutInputsModel := by
    intro calculation
    exact False.elim calculation
  have notApplicable :
      ¬vacuousBridgesWithoutInputs.RenormalizationRouteApplicableAt
        vacuousBridgesWithoutInputsModel := by
    intro applicable
    exact applicable.2.1.1
  refine ⟨flowBridge, matchingBridge, notApplicable, ?_⟩
  intro established
  exact established.2.1.1

/--
All calculations, bridges, parameter running, and extensional matching can
hold while the selected target predicts nothing. This is the finite model
blocked by the active-target premise in the technical route.
-/
def predictionlessMatchingContext :
    RenormalizedPredictionContext
      Unit Unit Unit Bool Unit Unit Bool Bool where
  selectedSystem := ()
  selectedTargetDescription := ()
  selectedRegimeValue := ()
  selectedObservableSector := fun _ => True
  foundation :=
    { effectiveAt := fun _ => ()
      parameterAt := id
      observableIn := fun _ _ => True
      targetPredicts := fun _ _ _ => False
      effectivePredicts := fun _ _ _ => False }
  selectedPhysicalSystem := fun _ => True
  selectedTarget := fun _ _ => True
  selectedRegime := fun _ _ => True
  selectedSector := fun _ _ => True
  parameterFlowCalculation := fun _ => True
  allScaleMatchingCalculation := fun _ => True

def predictionlessMatchingModel :=
  predictionlessMatchingContext.calculationModel

theorem predictionless_matching_is_not_a_nonvacuous_renormalized_prediction :
    predictionlessMatchingContext.SelectedRenormalizedPredictionSemanticsAt
        predictionlessMatchingModel ∧
      predictionlessMatchingContext.RenormalizationSetupAt
        predictionlessMatchingModel ∧
      predictionlessMatchingContext.ParameterFlowCalculationAt
        predictionlessMatchingModel ∧
      predictionlessMatchingContext.AllScaleMatchingCalculationAt
        predictionlessMatchingModel ∧
      predictionlessMatchingContext.ParameterFlowBridgeAt
        predictionlessMatchingModel ∧
      predictionlessMatchingContext.AllScaleMatchingBridgeAt
        predictionlessMatchingModel ∧
      predictionlessMatchingModel.foundation.ParametersRun ∧
      (∀ scale,
        predictionlessMatchingModel.foundation.MatchedAt
          predictionlessMatchingModel.target scale
            predictionlessMatchingModel.regime
              predictionlessMatchingModel.sector) ∧
      predictionlessMatchingModel.foundation.PredictionsAgreeAcrossScalesAt
        predictionlessMatchingModel.regime predictionlessMatchingModel.sector ∧
      ¬predictionlessMatchingModel.foundation.TargetPredictionActiveAt
        predictionlessMatchingModel.target predictionlessMatchingModel.regime
          predictionlessMatchingModel.sector ∧
      ¬predictionlessMatchingContext.RenormalizationRouteApplicableAt
        predictionlessMatchingModel ∧
      ¬predictionlessMatchingModel.NonvacuousRenormalizedPredictionAt := by
  have selected :
      predictionlessMatchingContext.SelectedRenormalizedPredictionSemanticsAt
        predictionlessMatchingModel :=
    rfl
  have setup :
      predictionlessMatchingContext.RenormalizationSetupAt
        predictionlessMatchingModel :=
    ⟨trivial, trivial, trivial, trivial⟩
  have flowCalculation :
      predictionlessMatchingContext.ParameterFlowCalculationAt
        predictionlessMatchingModel :=
    trivial
  have matchingCalculation :
      predictionlessMatchingContext.AllScaleMatchingCalculationAt
        predictionlessMatchingModel :=
    trivial
  have flowBridge :
      predictionlessMatchingContext.ParameterFlowBridgeAt
        predictionlessMatchingModel := by
    intro calculation
    exact ⟨false, true, by intro equality; cases equality⟩
  have matchingBridge :
      predictionlessMatchingContext.AllScaleMatchingBridgeAt
        predictionlessMatchingModel := by
    intro calculation scale observable inSector observableIn value
    rfl
  have parametersRun :
      predictionlessMatchingModel.foundation.ParametersRun :=
    ⟨false, true, by intro equality; cases equality⟩
  have matched :
      ∀ scale,
        predictionlessMatchingModel.foundation.MatchedAt
          predictionlessMatchingModel.target scale
            predictionlessMatchingModel.regime
              predictionlessMatchingModel.sector := by
    intro scale observable inSector observableIn value
    rfl
  have agreement :
      predictionlessMatchingModel.foundation.PredictionsAgreeAcrossScalesAt
        predictionlessMatchingModel.regime
          predictionlessMatchingModel.sector := by
    intro leftScale rightScale observable inSector observableIn value
    rfl
  have notActive :
      ¬predictionlessMatchingModel.foundation.TargetPredictionActiveAt
        predictionlessMatchingModel.target predictionlessMatchingModel.regime
          predictionlessMatchingModel.sector := by
    intro active
    rcases active with
      ⟨observable, value, inSector, observableIn, targetPrediction⟩
    exact targetPrediction
  refine
    ⟨selected, setup, flowCalculation, matchingCalculation, flowBridge,
      matchingBridge, parametersRun, matched, agreement, notActive, ?_, ?_⟩
  · intro applicable
    exact notActive applicable.2.2.2.2.2.2
  · intro direct
    exact notActive direct.2.2.2.2.2.2.1

def technicallyMatchedContext :
    RenormalizedPredictionContext
      Unit Unit Unit Bool Unit Unit Bool Bool where
  selectedSystem := ()
  selectedTargetDescription := ()
  selectedRegimeValue := ()
  selectedObservableSector := fun _ => True
  foundation :=
    { effectiveAt := fun _ => ()
      parameterAt := id
      observableIn := fun _ _ => True
      targetPredicts := fun _ _ value => value = false
      effectivePredicts := fun _ _ value => value = false }
  selectedPhysicalSystem := fun _ => True
  selectedTarget := fun _ _ => True
  selectedRegime := fun _ _ => True
  selectedSector := fun _ _ => True
  parameterFlowCalculation := fun _ => True
  allScaleMatchingCalculation := fun _ => True

def technicallyMatchedModel := technicallyMatchedContext.calculationModel

theorem technically_matched_route_is_applicable :
    technicallyMatchedContext.RenormalizationRouteApplicableAt
      technicallyMatchedModel := by
  refine ⟨rfl, ⟨trivial, trivial, trivial, trivial⟩,
    trivial, trivial, ?_, ?_, ?_⟩
  · intro calculation
    exact ⟨false, true, by intro equality; cases equality⟩
  · intro calculation scale observable inSector observableIn value
    rfl
  · exact ⟨(), false, trivial, trivial, rfl⟩

theorem technically_matched_route_exhibits_nonvacuous_renormalized_prediction :
    technicallyMatchedModel.NonvacuousRenormalizedPredictionAt :=
  technicallyMatchedContext
    |>.established_prediction_exhibits_nonvacuous_renormalized_prediction
      (technicallyMatchedContext
        |>.applicable_route_establishes_renormalized_prediction
          technically_matched_route_is_applicable)

theorem
    technically_matched_route_realizes_structural_renormalized_prediction_explanation :
    technicallyMatchedContext.DirectStructuralRenormalizedPredictionExplanationAt
      technicallyMatchedModel :=
  technicallyMatchedContext
    |>.applicable_route_realizes_structural_renormalized_prediction_explanation
      technically_matched_route_is_applicable

/--
The completed prediction and ordinary explanation do not manufacture paper
provenance when the selected source relation is false.
-/
theorem
    completed_prediction_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    technicallyMatchedContext.DirectStructuralRenormalizedPredictionExplanationAt
        technicallyMatchedModel ∧
      ¬(technicallyMatchedContext
        |>.DirectSourceStructuralRenormalizedPredictionExplanationAt
          technicallyMatchedModel () (fun _derivation : Unit => False)) := by
  refine
    ⟨technically_matched_route_realizes_structural_renormalized_prediction_explanation,
      ?_⟩
  intro sourced
  exact
    technicallyMatchedContext
      |>.source_structural_renormalized_prediction_explanation_exposes_derivation
        sourced

def wrongWorldInterpretation :
    RenormalizedPredictionInterpretation
      Unit Unit Unit Unit Unit Bool where
  targetDescribes := fun _ _ _ => True
  effectiveDescribes := fun _ _ _ => True
  physicalObtains := fun _ _ value => value = true

theorem all_scale_matching_does_not_supply_target_empirical_adequacy :
    technicallyMatchedContext.EstablishedRenormalizedPredictionAt
        technicallyMatchedModel ∧
      ¬technicallyMatchedContext.TargetEmpiricallyAdequateAt
        wrongWorldInterpretation technicallyMatchedModel ∧
      ¬technicallyMatchedContext.EmpiricallyGroundedRenormalizedPredictionAt
        wrongWorldInterpretation technicallyMatchedModel := by
  have established :=
    technicallyMatchedContext
      |>.applicable_route_establishes_renormalized_prediction
        technically_matched_route_is_applicable
  have notAdequate :
      ¬technicallyMatchedContext.TargetEmpiricallyAdequateAt
        wrongWorldInterpretation technicallyMatchedModel := by
    intro adequate
    have agreement := adequate.2.2 () trivial trivial false
    exact Bool.false_ne_true (agreement.mp rfl)
  refine ⟨established, notAdequate, ?_⟩
  intro grounded
  exact notAdequate grounded.2.1.2.2.1

theorem technical_cross_scale_agreement_does_not_establish_physically_grounded_scale_independence :
    technicallyMatchedContext.EstablishedRenormalizedPredictionAt
        technicallyMatchedModel ∧
      ¬technicallyMatchedContext.PhysicallyGroundedScaleIndependenceAt
        wrongWorldInterpretation technicallyMatchedModel := by
  have separation :=
    all_scale_matching_does_not_supply_target_empirical_adequacy
  refine ⟨separation.1, ?_⟩
  intro physical
  exact separation.2.1 physical.1

def unrepresentedEffectiveInterpretation :
    RenormalizedPredictionInterpretation
      Unit Unit Unit Unit Unit Bool where
  targetDescribes := fun _ _ _ => True
  effectiveDescribes := fun _ _ _ => False
  physicalObtains := fun _ _ value => value = false

theorem target_adequacy_and_all_scale_matching_do_not_supply_effective_representation :
    technicallyMatchedContext.TargetEmpiricallyAdequateAt
        unrepresentedEffectiveInterpretation technicallyMatchedModel ∧
      technicallyMatchedContext.EstablishedRenormalizedPredictionAt
        technicallyMatchedModel ∧
      ¬technicallyMatchedContext.EmpiricalGroundingRouteApplicableAt
        unrepresentedEffectiveInterpretation technicallyMatchedModel ∧
      ¬technicallyMatchedContext.EmpiricallyGroundedRenormalizedPredictionAt
        unrepresentedEffectiveInterpretation technicallyMatchedModel := by
  have targetAdequate :
      technicallyMatchedContext.TargetEmpiricallyAdequateAt
        unrepresentedEffectiveInterpretation technicallyMatchedModel := by
    refine ⟨trivial, ⟨(), false, trivial, trivial, rfl⟩, ?_⟩
    intro observable inSector observableIn value
    rfl
  have established :=
    technicallyMatchedContext
      |>.applicable_route_establishes_renormalized_prediction
        technically_matched_route_is_applicable
  have notEmpirical :
      ¬technicallyMatchedContext.EmpiricalGroundingRouteApplicableAt
        unrepresentedEffectiveInterpretation technicallyMatchedModel := by
    intro empirical
    exact empirical.2.2.2 false
  refine ⟨targetAdequate, established, notEmpirical, ?_⟩
  intro grounded
  exact notEmpirical grounded.2.1

inductive TestTheory where
  | selected

inductive TestWorld where
  | selected

def correctWorldInterpretation :
    RenormalizedPredictionInterpretation
      Unit Unit Unit Unit Unit Bool where
  targetDescribes := fun _ _ _ => True
  effectiveDescribes := fun _ _ _ => True
  physicalObtains := fun _ _ value => value = false

theorem technically_matched_route_is_empirically_grounded :
    technicallyMatchedContext.EmpiricallyGroundedRenormalizedPredictionAt
      correctWorldInterpretation technicallyMatchedModel := by
  apply
    technicallyMatchedContext
      |>.applicable_routes_establish_empirically_grounded_prediction
        correctWorldInterpretation
        technically_matched_route_is_applicable
  refine
    ⟨rfl, ⟨trivial, trivial, trivial, trivial⟩,
      ⟨trivial, ⟨(), false, trivial, trivial, rfl⟩, ?_⟩,
      fun _ => trivial⟩
  intro observable inSector observableIn value
  change (value = false) ↔ value = false
  rfl

def theoryRejectsGroundedPrediction :
    RenormalizedPredictionTheoryModelInterpretation
      TestTheory TestWorld Unit Unit Unit Bool Unit Unit Bool Bool where
  empiricalInterpretation := correctWorldInterpretation
  theoryUsesRenormalizedPredictionModel := fun _ _ => True
  renormalizedPredictionModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    claim ≠ .empiricallyGroundedRenormalizedPrediction
  physicalClaim := fun _ _ _ => True

theorem empirically_grounded_prediction_does_not_supply_theory_model_grounding :
    technicallyMatchedContext.EmpiricallyGroundedRenormalizedPredictionAt
        correctWorldInterpretation technicallyMatchedModel ∧
      ¬technicallyMatchedContext.TheoryModelGroundingAt
        theoryRejectsGroundedPrediction
        .selected .selected technicallyMatchedModel := by
  refine ⟨technically_matched_route_is_empirically_grounded, ?_⟩
  intro grounding
  have transferred :=
    grounding.1.2
      RenormalizedPredictionClaim.empiricallyGroundedRenormalizedPrediction
      ⟨rfl, by
        change
          technicallyMatchedContext
            |>.EmpiricallyGroundedRenormalizedPredictionAt
              correctWorldInterpretation technicallyMatchedModel
        exact technically_matched_route_is_empirically_grounded⟩
  exact transferred.2 rfl

def allRenormalizedPredictionClaimsTrue :
    RenormalizedPredictionTheoryModelInterpretation
      TestTheory TestWorld Unit Unit Unit Bool Unit Unit Unit Bool where
  empiricalInterpretation :=
    { targetDescribes := fun _ _ _ => True
      effectiveDescribes := fun _ _ _ => True
      physicalObtains := fun _ _ _ => True }
  theoryUsesRenormalizedPredictionModel := fun _ _ => True
  renormalizedPredictionModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem a_false_renormalized_prediction_setup_cannot_be_theory_model_grounded :
    ¬vacuousBridgesWithoutInputs.TheoryModelGroundingAt
      allRenormalizedPredictionClaimsTrue
      TestTheory.selected TestWorld.selected
        vacuousBridgesWithoutInputsModel := by
  intro grounding
  exact grounding.1.1.2.1.2.1

def setupGroundingWithoutRenormalizationRoute :
    setupWithoutFlowCalculation.TheoryModelGroundingAt
      allRenormalizedPredictionClaimsTrue
      TestTheory.selected TestWorld.selected
        setupWithoutFlowCalculationModel := by
  apply
    setupWithoutFlowCalculation.theory_model_inputs_establish_grounding
      allRenormalizedPredictionClaimsTrue
      TestTheory.selected TestWorld.selected
        setupWithoutFlowCalculationModel
  · exact ⟨rfl, trivial, trivial, trivial, trivial⟩
  · trivial
  · trivial
  · intro _claim modelConclusion
    trivial
  · intro _claim modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_renormalization_route :
    setupWithoutFlowCalculation.TheoryModelGroundingAt
        allRenormalizedPredictionClaimsTrue
        TestTheory.selected TestWorld.selected
          setupWithoutFlowCalculationModel ∧
      ¬setupWithoutFlowCalculation.RenormalizationRouteApplicableAt
        setupWithoutFlowCalculationModel := by
  refine ⟨setupGroundingWithoutRenormalizationRoute, ?_⟩
  intro route
  exact route.2.2.1

theorem theory_and_world_claims_do_not_reconstruct_renormalization_route :
    let model := vacuousBridgesWithoutInputsModel
    let semantics :=
      vacuousBridgesWithoutInputs.toTheoryModelContext
        allRenormalizedPredictionClaimsTrue
    semantics.theoryEntails
        (vacuousBridgesWithoutInputs.renormalizedPredictionTheoryAt
          TestTheory.selected model)
        .empiricallyGroundedRenormalizedPrediction () ∧
      semantics.trueIn
          (vacuousBridgesWithoutInputs.renormalizedPredictionWorldAt
            TestWorld.selected model)
          .empiricallyGroundedRenormalizedPrediction () ∧
        ¬vacuousBridgesWithoutInputs.RenormalizationRouteApplicableAt
          model := by
  dsimp
  exact
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩,
      implication_valued_bridges_without_setup_or_calculations_are_not_applicable.2.2.1⟩

/-- A finite audit model whose fifteen retained components can be mutated. -/
def selectedSemanticsContext :
    RenormalizedPredictionContext
      Bool Bool Bool Bool Bool Bool Bool Bool where
  selectedSystem := false
  selectedTargetDescription := false
  selectedRegimeValue := false
  selectedObservableSector := fun observable => observable = false
  foundation :=
    { effectiveAt := id
      parameterAt := id
      observableIn := fun observable regime =>
        observable = false ∧ regime = false
      targetPredicts := fun target observable value =>
        target = false ∧ observable = false ∧ value = false
      effectivePredicts := fun effective observable value =>
        effective = false ∧ observable = false ∧ value = false }
  selectedPhysicalSystem := fun system => system = false
  selectedTarget := fun system target =>
    system = false ∧ target = false
  selectedRegime := fun system regime =>
    system = false ∧ regime = false
  selectedSector := fun system sector =>
    system = false ∧ sector false
  parameterFlowCalculation := fun system => system = false
  allScaleMatchingCalculation := fun system => system = false

def selectedSemanticsModel := selectedSemanticsContext.calculationModel

def changedSystemModel :=
  { selectedSemanticsModel with system := true }

def changedTargetModel :=
  { selectedSemanticsModel with target := true }

def changedRegimeModel :=
  { selectedSemanticsModel with regime := true }

def changedSectorModel :=
  { selectedSemanticsModel with sector := fun _ => True }

def changedEffectiveAtModel :=
  { selectedSemanticsModel with
      foundation :=
        { selectedSemanticsModel.foundation with
          effectiveAt := fun _ => true } }

def changedParameterAtModel :=
  { selectedSemanticsModel with
      foundation :=
        { selectedSemanticsModel.foundation with
          parameterAt := fun _ => true } }

def changedObservableInModel :=
  { selectedSemanticsModel with
      foundation :=
        { selectedSemanticsModel.foundation with
          observableIn := fun _ _ => True } }

def changedTargetPredictsModel :=
  { selectedSemanticsModel with
      foundation :=
        { selectedSemanticsModel.foundation with
          targetPredicts := fun _ _ _ => True } }

def changedEffectivePredictsModel :=
  { selectedSemanticsModel with
      foundation :=
        { selectedSemanticsModel.foundation with
          effectivePredicts := fun _ _ _ => True } }

def changedSelectedPhysicalSystemModel :=
  { selectedSemanticsModel with selectedPhysicalSystem := fun _ => True }

def changedSelectedTargetModel :=
  { selectedSemanticsModel with selectedTarget := fun _ _ => True }

def changedSelectedRegimeModel :=
  { selectedSemanticsModel with selectedRegime := fun _ _ => True }

def changedSelectedSectorModel :=
  { selectedSemanticsModel with selectedSector := fun _ _ => True }

def changedParameterFlowCalculationModel :=
  { selectedSemanticsModel with parameterFlowCalculation := fun _ => True }

def changedAllScaleMatchingCalculationModel :=
  { selectedSemanticsModel with
      allScaleMatchingCalculation := fun _ => True }

theorem selected_renormalized_prediction_indices_maps_and_relations_are_not_semantically_inert :
    selectedSemanticsContext.SelectedRenormalizedPredictionSemanticsAt
        selectedSemanticsModel ∧
      ¬selectedSemanticsContext.SelectedRenormalizedPredictionSemanticsAt
        changedSystemModel ∧
      ¬selectedSemanticsContext.SelectedRenormalizedPredictionSemanticsAt
        changedTargetModel ∧
      ¬selectedSemanticsContext.SelectedRenormalizedPredictionSemanticsAt
        changedRegimeModel ∧
      ¬selectedSemanticsContext.SelectedRenormalizedPredictionSemanticsAt
        changedSectorModel ∧
      ¬selectedSemanticsContext.SelectedRenormalizedPredictionSemanticsAt
        changedEffectiveAtModel ∧
      ¬selectedSemanticsContext.SelectedRenormalizedPredictionSemanticsAt
        changedParameterAtModel ∧
      ¬selectedSemanticsContext.SelectedRenormalizedPredictionSemanticsAt
        changedObservableInModel ∧
      ¬selectedSemanticsContext.SelectedRenormalizedPredictionSemanticsAt
        changedTargetPredictsModel ∧
      ¬selectedSemanticsContext.SelectedRenormalizedPredictionSemanticsAt
        changedEffectivePredictsModel ∧
      ¬selectedSemanticsContext.SelectedRenormalizedPredictionSemanticsAt
        changedSelectedPhysicalSystemModel ∧
      ¬selectedSemanticsContext.SelectedRenormalizedPredictionSemanticsAt
        changedSelectedTargetModel ∧
      ¬selectedSemanticsContext.SelectedRenormalizedPredictionSemanticsAt
        changedSelectedRegimeModel ∧
      ¬selectedSemanticsContext.SelectedRenormalizedPredictionSemanticsAt
        changedSelectedSectorModel ∧
      ¬selectedSemanticsContext.SelectedRenormalizedPredictionSemanticsAt
        changedParameterFlowCalculationModel ∧
      ¬selectedSemanticsContext.SelectedRenormalizedPredictionSemanticsAt
        changedAllScaleMatchingCalculationModel := by
  refine
    ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg (fun model => model.system) selected
    cases changed
  · intro selected
    have changed := congrArg (fun model => model.target) selected
    cases changed
  · intro selected
    have changed := congrArg (fun model => model.regime) selected
    cases changed
  · intro selected
    have changed := congrArg (fun model => model.sector true) selected
    simp [changedSectorModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.foundation.effectiveAt false) selected
    simp [changedEffectiveAtModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.foundation.parameterAt false) selected
    simp [changedParameterAtModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.foundation.observableIn true true) selected
    simp [changedObservableInModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.foundation.targetPredicts true true true)
        selected
    simp [changedTargetPredictsModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.foundation.effectivePredicts true true true)
        selected
    simp [changedEffectivePredictsModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.selectedPhysicalSystem true) selected
    simp [changedSelectedPhysicalSystemModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.selectedTarget true true) selected
    simp [changedSelectedTargetModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.selectedRegime true true) selected
    simp [changedSelectedRegimeModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.selectedSector true (fun _ => False))
        selected
    simp [changedSelectedSectorModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.parameterFlowCalculation true) selected
    simp [changedParameterFlowCalculationModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.allScaleMatchingCalculation true) selected
    simp [changedAllScaleMatchingCalculationModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed

/-- A finite completed model for auditing the direct nonvacuous endpoint. -/
def directPredictionContext :
    RenormalizedPredictionContext
      Bool Bool (Option Bool) Bool Bool Bool Bool Bool where
  selectedSystem := false
  selectedTargetDescription := false
  selectedRegimeValue := false
  selectedObservableSector := fun observable => observable = false
  foundation :=
    { effectiveAt := fun scale => some scale
      parameterAt := id
      observableIn := fun observable regime =>
        observable = false ∧ regime = false
      targetPredicts := fun target observable value =>
        target = false ∧ observable = false ∧ value = false
      effectivePredicts := fun effective observable value =>
        (effective = some false ∨ effective = some true) ∧
          observable = false ∧ value = false }
  selectedPhysicalSystem := fun system => system = false
  selectedTarget := fun system target =>
    system = false ∧ target = false
  selectedRegime := fun system regime =>
    system = false ∧ regime = false
  selectedSector := fun system sector =>
    system = false ∧ sector false
  parameterFlowCalculation := fun system => system = false
  allScaleMatchingCalculation := fun system => system = false

def directPredictionModel := directPredictionContext.calculationModel

theorem direct_prediction_model_realizes_nonvacuous_renormalized_prediction :
    directPredictionModel.NonvacuousRenormalizedPredictionAt := by
  have targetActive :
      directPredictionModel.foundation.TargetPredictionActiveAt
        directPredictionModel.target directPredictionModel.regime
          directPredictionModel.sector :=
    ⟨false, false, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩
  have parametersRun :
      directPredictionModel.foundation.ParametersRun :=
    ⟨false, true, by intro equality; cases equality⟩
  have matched :
      ∀ scale,
        directPredictionModel.foundation.MatchedAt
          directPredictionModel.target scale directPredictionModel.regime
            directPredictionModel.sector := by
    intro scale observable inSector observableIn value
    rcases inSector with rfl
    cases scale <;>
      simp [directPredictionModel, directPredictionContext, calculationModel]
  have nonvacuousPrediction :=
    all_scale_matching_and_active_target_establish_nonvacuous_scale_independent_predictions
      directPredictionModel.foundation directPredictionModel.target
      directPredictionModel.regime directPredictionModel.sector
      ⟨false, true, by intro equality; cases equality⟩
      targetActive matched
  exact
    ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
      rfl, rfl, targetActive, parametersRun, matched,
      nonvacuousPrediction⟩

def directChangedSystemModel :=
  { directPredictionModel with system := true }

def directChangedTargetModel :=
  { directPredictionModel with target := true }

def directChangedRegimeModel :=
  { directPredictionModel with regime := true }

def directChangedSectorModel :=
  { directPredictionModel with sector := fun _ => False }

def directChangedEffectiveAtModel :=
  { directPredictionModel with
      foundation :=
        { directPredictionModel.foundation with
          effectiveAt := fun _ => none } }

def directChangedParameterAtModel :=
  { directPredictionModel with
      foundation :=
        { directPredictionModel.foundation with
          parameterAt := fun _ => false } }

def directChangedObservableInModel :=
  { directPredictionModel with
      foundation :=
        { directPredictionModel.foundation with
          observableIn := fun _ _ => False } }

def directChangedTargetPredictsModel :=
  { directPredictionModel with
      foundation :=
        { directPredictionModel.foundation with
          targetPredicts := fun _ _ _ => False } }

def directChangedEffectivePredictsModel :=
  { directPredictionModel with
      foundation :=
        { directPredictionModel.foundation with
          effectivePredicts := fun _ _ _ => False } }

def directChangedSelectedPhysicalSystemModel :=
  { directPredictionModel with selectedPhysicalSystem := fun _ => False }

def directChangedSelectedTargetModel :=
  { directPredictionModel with selectedTarget := fun _ _ => False }

def directChangedSelectedRegimeModel :=
  { directPredictionModel with selectedRegime := fun _ _ => False }

def directChangedSelectedSectorModel :=
  { directPredictionModel with selectedSector := fun _ _ => False }

def directChangedParameterFlowCalculationModel :=
  { directPredictionModel with parameterFlowCalculation := fun _ => False }

def directChangedAllScaleMatchingCalculationModel :=
  { directPredictionModel with
      allScaleMatchingCalculation := fun _ => False }

theorem all_fifteen_renormalized_prediction_components_directly_change_nonvacuous_prediction :
    directPredictionModel.NonvacuousRenormalizedPredictionAt ∧
      ¬directChangedSystemModel.NonvacuousRenormalizedPredictionAt ∧
      ¬directChangedTargetModel.NonvacuousRenormalizedPredictionAt ∧
      ¬directChangedRegimeModel.NonvacuousRenormalizedPredictionAt ∧
      ¬directChangedSectorModel.NonvacuousRenormalizedPredictionAt ∧
      ¬directChangedEffectiveAtModel.NonvacuousRenormalizedPredictionAt ∧
      ¬directChangedParameterAtModel.NonvacuousRenormalizedPredictionAt ∧
      ¬directChangedObservableInModel.NonvacuousRenormalizedPredictionAt ∧
      ¬directChangedTargetPredictsModel.NonvacuousRenormalizedPredictionAt ∧
      ¬directChangedEffectivePredictsModel.NonvacuousRenormalizedPredictionAt ∧
      ¬directChangedSelectedPhysicalSystemModel.NonvacuousRenormalizedPredictionAt ∧
      ¬directChangedSelectedTargetModel.NonvacuousRenormalizedPredictionAt ∧
      ¬directChangedSelectedRegimeModel.NonvacuousRenormalizedPredictionAt ∧
      ¬directChangedSelectedSectorModel.NonvacuousRenormalizedPredictionAt ∧
      ¬directChangedParameterFlowCalculationModel.NonvacuousRenormalizedPredictionAt ∧
      ¬directChangedAllScaleMatchingCalculationModel.NonvacuousRenormalizedPredictionAt := by
  refine
    ⟨direct_prediction_model_realizes_nonvacuous_renormalized_prediction,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro direct
    cases direct.1
  · intro direct
    cases direct.2.1.2
  · intro direct
    cases direct.2.2.1.2
  · intro direct
    exact direct.2.2.2.1.2
  · intro direct
    have matched := direct.2.2.2.2.2.2.2.2.1
    have atFalse := matched false false rfl ⟨rfl, rfl⟩ false
    simp [directChangedEffectiveAtModel, directPredictionModel,
      directPredictionContext, calculationModel] at atFalse
  · intro direct
    rcases direct.2.2.2.2.2.2.2.1 with
      ⟨leftScale, rightScale, parametersDiffer⟩
    exact parametersDiffer rfl
  · intro direct
    rcases direct.2.2.2.2.2.2.1 with
      ⟨observable, value, inSector, observableIn, targetPrediction⟩
    exact observableIn
  · intro direct
    rcases direct.2.2.2.2.2.2.1 with
      ⟨observable, value, inSector, observableIn, targetPrediction⟩
    exact targetPrediction
  · intro direct
    rcases direct.2.2.2.2.2.2.2.2.2.1 with
      ⟨leftScale, rightScale, observable, value, distinct, inSector,
        observableIn, leftPrediction, rightPrediction⟩
    exact leftPrediction
  · intro direct
    exact direct.1
  · intro direct
    exact direct.2.1
  · intro direct
    exact direct.2.2.1
  · intro direct
    exact direct.2.2.2.1
  · intro direct
    exact direct.2.2.2.2.1
  · intro direct
    exact direct.2.2.2.2.2.1

inductive PhysicalRenormalizationSystem where
  | pionInclusiveTwoNucleonScattering
  | threeBosonParticleDimerScattering
deriving DecidableEq, Repr

inductive PhysicalRenormalizationTarget where
  | twoNucleonOnShellAmplitude
  | threeBosonOnShellAmplitude
deriving DecidableEq, Repr

inductive PhysicalRenormalizationEffectiveDescription where
  | pdsReferenceScaleNuclearAmplitude
  | pdsShiftedScaleNuclearAmplitude
  | referenceCutoffThreeBodyAmplitude
  | shiftedCutoffThreeBodyAmplitude
deriving DecidableEq, Repr

inductive PhysicalRenormalizationScale where
  | referenceScale
  | shiftedScale
deriving DecidableEq, Repr

inductive PhysicalRenormalizationScaleFamily where
  | pdsSubtractionScale
  | threeBodyUltravioletCutoff
deriving DecidableEq, Repr

def physicalRenormalizationScaleFamilyFor :
    PhysicalRenormalizationSystem → PhysicalRenormalizationScaleFamily
  | .pionInclusiveTwoNucleonScattering => .pdsSubtractionScale
  | .threeBosonParticleDimerScattering => .threeBodyUltravioletCutoff

inductive PhysicalRenormalizationRegime where
  | pionInclusiveLowMomentum
  | largeScatteringLengthThreeBodyLowEnergy
deriving DecidableEq, Repr

inductive PhysicalRenormalizationObservable where
  | twoNucleonSingletAmplitude
  | twoNucleonTripletAmplitude
  | particleDimerScatteringAmplitude
deriving DecidableEq, Repr

inductive PhysicalRenormalizationValue where
  | singletPhysicalAmplitude
  | tripletPhysicalAmplitude
  | particleDimerPhysicalAmplitude
deriving DecidableEq, Repr

inductive PhysicalRenormalizationParameter where
  | referencePdsContactCoupling
  | shiftedPdsContactCoupling
  | referenceThreeBodyCounterterm
  | shiftedThreeBodyCounterterm
deriving DecidableEq, Repr

def physicalPdsNuclearRenormalizationContext :
    RenormalizedPredictionContext
      PhysicalRenormalizationSystem PhysicalRenormalizationTarget
      PhysicalRenormalizationEffectiveDescription PhysicalRenormalizationScale
      PhysicalRenormalizationRegime PhysicalRenormalizationObservable
      PhysicalRenormalizationValue PhysicalRenormalizationParameter where
  selectedSystem := .pionInclusiveTwoNucleonScattering
  selectedTargetDescription := .twoNucleonOnShellAmplitude
  selectedRegimeValue := .pionInclusiveLowMomentum
  selectedObservableSector := fun observable =>
    match observable with
    | .twoNucleonSingletAmplitude | .twoNucleonTripletAmplitude => True
    | .particleDimerScatteringAmplitude => False
  foundation :=
    { effectiveAt := fun scale =>
        match scale with
        | .referenceScale => .pdsReferenceScaleNuclearAmplitude
        | .shiftedScale => .pdsShiftedScaleNuclearAmplitude
      parameterAt := fun scale =>
        match scale with
        | .referenceScale => .referencePdsContactCoupling
        | .shiftedScale => .shiftedPdsContactCoupling
      observableIn := fun observable regime =>
        match observable, regime with
        | .twoNucleonSingletAmplitude, .pionInclusiveLowMomentum => True
        | .twoNucleonTripletAmplitude, .pionInclusiveLowMomentum => True
        | .particleDimerScatteringAmplitude,
            .largeScatteringLengthThreeBodyLowEnergy => True
        | _, _ => False
      targetPredicts := fun target observable value =>
        match target, observable, value with
        | .twoNucleonOnShellAmplitude, .twoNucleonSingletAmplitude,
            .singletPhysicalAmplitude => True
        | .twoNucleonOnShellAmplitude, .twoNucleonTripletAmplitude,
            .tripletPhysicalAmplitude => True
        | .threeBosonOnShellAmplitude,
            .particleDimerScatteringAmplitude,
            .particleDimerPhysicalAmplitude => True
        | _, _, _ => False
      effectivePredicts := fun effective observable value =>
        match effective, observable, value with
        | .pdsReferenceScaleNuclearAmplitude,
            .twoNucleonSingletAmplitude, .singletPhysicalAmplitude => True
        | .pdsReferenceScaleNuclearAmplitude,
            .twoNucleonTripletAmplitude, .tripletPhysicalAmplitude => True
        | .pdsShiftedScaleNuclearAmplitude,
            .twoNucleonSingletAmplitude, .singletPhysicalAmplitude => True
        | .pdsShiftedScaleNuclearAmplitude,
            .twoNucleonTripletAmplitude, .tripletPhysicalAmplitude => True
        | .referenceCutoffThreeBodyAmplitude,
            .particleDimerScatteringAmplitude,
            .particleDimerPhysicalAmplitude => True
        | .shiftedCutoffThreeBodyAmplitude,
            .particleDimerScatteringAmplitude,
            .particleDimerPhysicalAmplitude => True
        | _, _, _ => False }
  selectedPhysicalSystem := fun _ => True
  selectedTarget := fun system target =>
    match system, target with
    | .pionInclusiveTwoNucleonScattering,
        .twoNucleonOnShellAmplitude => True
    | .threeBosonParticleDimerScattering,
        .threeBosonOnShellAmplitude => True
    | _, _ => False
  selectedRegime := fun system regime =>
    match system, regime with
    | .pionInclusiveTwoNucleonScattering,
        .pionInclusiveLowMomentum => True
    | .threeBosonParticleDimerScattering,
        .largeScatteringLengthThreeBodyLowEnergy => True
    | _, _ => False
  selectedSector := fun system sector =>
    match system with
    | .pionInclusiveTwoNucleonScattering =>
        sector .twoNucleonSingletAmplitude ∧
          sector .twoNucleonTripletAmplitude ∧
            ¬sector .particleDimerScatteringAmplitude
    | .threeBosonParticleDimerScattering =>
        sector .particleDimerScatteringAmplitude ∧
          ¬sector .twoNucleonSingletAmplitude ∧
            ¬sector .twoNucleonTripletAmplitude
  parameterFlowCalculation := fun _ => True
  allScaleMatchingCalculation := fun _ => True

def physicalPdsNuclearRenormalizationModel :=
  physicalPdsNuclearRenormalizationContext.calculationModel

def physicalPdsWithoutRunningCalculationContext :
    RenormalizedPredictionContext
      PhysicalRenormalizationSystem PhysicalRenormalizationTarget
      PhysicalRenormalizationEffectiveDescription PhysicalRenormalizationScale
      PhysicalRenormalizationRegime PhysicalRenormalizationObservable
      PhysicalRenormalizationValue PhysicalRenormalizationParameter :=
  { physicalPdsNuclearRenormalizationContext with
    parameterFlowCalculation := fun system =>
      match system with
      | .pionInclusiveTwoNucleonScattering => False
      | .threeBosonParticleDimerScattering => True }

def physicalPdsWithoutRunningCalculationModel :=
  physicalPdsWithoutRunningCalculationContext.calculationModel

def physicalPdsWithFrozenContactCouplingContext :
    RenormalizedPredictionContext
      PhysicalRenormalizationSystem PhysicalRenormalizationTarget
      PhysicalRenormalizationEffectiveDescription PhysicalRenormalizationScale
      PhysicalRenormalizationRegime PhysicalRenormalizationObservable
      PhysicalRenormalizationValue PhysicalRenormalizationParameter :=
  { physicalPdsNuclearRenormalizationContext with
    foundation :=
      { physicalPdsNuclearRenormalizationContext.foundation with
        parameterAt := fun _ => .referencePdsContactCoupling } }

def physicalPdsWithFrozenContactCouplingModel :=
  physicalPdsWithFrozenContactCouplingContext.calculationModel

def physicalPdsWithoutActiveAmplitudeContext :
    RenormalizedPredictionContext
      PhysicalRenormalizationSystem PhysicalRenormalizationTarget
      PhysicalRenormalizationEffectiveDescription PhysicalRenormalizationScale
      PhysicalRenormalizationRegime PhysicalRenormalizationObservable
      PhysicalRenormalizationValue PhysicalRenormalizationParameter :=
  { physicalPdsNuclearRenormalizationContext with
    foundation :=
      { physicalPdsNuclearRenormalizationContext.foundation with
        targetPredicts := fun target observable value =>
          match target, observable, value with
          | .threeBosonOnShellAmplitude,
              .particleDimerScatteringAmplitude,
              .particleDimerPhysicalAmplitude => True
          | _, _, _ => False } }

def physicalPdsWithoutActiveAmplitudeModel :=
  physicalPdsWithoutActiveAmplitudeContext.calculationModel

def physicalThreeBosonRenormalizationControlContext :
    RenormalizedPredictionContext
      PhysicalRenormalizationSystem PhysicalRenormalizationTarget
      PhysicalRenormalizationEffectiveDescription PhysicalRenormalizationScale
      PhysicalRenormalizationRegime PhysicalRenormalizationObservable
      PhysicalRenormalizationValue PhysicalRenormalizationParameter :=
  { physicalPdsNuclearRenormalizationContext with
    selectedSystem := .threeBosonParticleDimerScattering
    selectedTargetDescription := .threeBosonOnShellAmplitude
    selectedRegimeValue := .largeScatteringLengthThreeBodyLowEnergy
    selectedObservableSector := fun observable =>
      match observable with
      | .particleDimerScatteringAmplitude => True
      | _ => False
    foundation :=
      { physicalPdsNuclearRenormalizationContext.foundation with
        effectiveAt := fun scale =>
          match scale with
          | .referenceScale => .referenceCutoffThreeBodyAmplitude
          | .shiftedScale => .shiftedCutoffThreeBodyAmplitude
        parameterAt := fun scale =>
          match scale with
          | .referenceScale => .referenceThreeBodyCounterterm
          | .shiftedScale => .shiftedThreeBodyCounterterm } }

def physicalThreeBosonRenormalizationControlModel :=
  physicalThreeBosonRenormalizationControlContext.calculationModel

def physicalThreeBosonWithoutCutoffCancellationContext :
    RenormalizedPredictionContext
      PhysicalRenormalizationSystem PhysicalRenormalizationTarget
      PhysicalRenormalizationEffectiveDescription PhysicalRenormalizationScale
      PhysicalRenormalizationRegime PhysicalRenormalizationObservable
      PhysicalRenormalizationValue PhysicalRenormalizationParameter :=
  { physicalThreeBosonRenormalizationControlContext with
    foundation :=
      { physicalThreeBosonRenormalizationControlContext.foundation with
        effectivePredicts := fun effective observable value =>
          match effective, observable, value with
          | .referenceCutoffThreeBodyAmplitude,
              .particleDimerScatteringAmplitude,
              .particleDimerPhysicalAmplitude => True
          | _, _, _ => False } }

def physicalThreeBosonWithoutCutoffCancellationModel :=
  physicalThreeBosonWithoutCutoffCancellationContext.calculationModel

theorem
    renormalized_predictions_distinguish_pds_channels_three_body_cutoffs_running_and_matching :
    physicalPdsNuclearRenormalizationModel.system ≠
        physicalThreeBosonRenormalizationControlModel.system ∧
      physicalPdsNuclearRenormalizationModel.target ≠
          physicalThreeBosonRenormalizationControlModel.target ∧
        physicalPdsNuclearRenormalizationModel.regime ≠
            physicalThreeBosonRenormalizationControlModel.regime ∧
          physicalRenormalizationScaleFamilyFor
              physicalPdsNuclearRenormalizationModel.system ≠
                physicalRenormalizationScaleFamilyFor
                  physicalThreeBosonRenormalizationControlModel.system ∧
            physicalPdsNuclearRenormalizationModel.foundation.effectiveAt
                .referenceScale ≠
                  physicalThreeBosonRenormalizationControlModel.foundation.effectiveAt
                    .referenceScale ∧
              physicalPdsNuclearRenormalizationModel.foundation.parameterAt
                  .referenceScale ≠
                    physicalPdsNuclearRenormalizationModel.foundation.parameterAt
                      .shiftedScale ∧
                physicalThreeBosonRenormalizationControlModel.foundation.parameterAt
                    .referenceScale ≠
                      physicalThreeBosonRenormalizationControlModel.foundation.parameterAt
                        .shiftedScale ∧
                  physicalPdsNuclearRenormalizationModel.sector
                      .twoNucleonSingletAmplitude ∧
                    physicalPdsNuclearRenormalizationModel.sector
                        .twoNucleonTripletAmplitude ∧
                      ¬physicalPdsNuclearRenormalizationModel.sector
                          .particleDimerScatteringAmplitude ∧
                        physicalThreeBosonRenormalizationControlModel.sector
                            .particleDimerScatteringAmplitude ∧
                          ¬physicalThreeBosonRenormalizationControlModel.sector
                              .twoNucleonSingletAmplitude ∧
                            ¬physicalPdsWithoutRunningCalculationModel.parameterFlowCalculation
                                .pionInclusiveTwoNucleonScattering ∧
                              ¬physicalPdsWithoutRunningCalculationModel.NonvacuousRenormalizedPredictionAt ∧
                                physicalPdsWithFrozenContactCouplingModel.parameterFlowCalculation
                                    .pionInclusiveTwoNucleonScattering ∧
                                  ¬physicalPdsWithFrozenContactCouplingModel.foundation.ParametersRun ∧
                                    ¬physicalPdsWithFrozenContactCouplingModel.NonvacuousRenormalizedPredictionAt ∧
                                      ¬physicalPdsWithoutActiveAmplitudeModel.foundation.TargetPredictionActiveAt
                                          .twoNucleonOnShellAmplitude
                                            .pionInclusiveLowMomentum
                                              physicalPdsWithoutActiveAmplitudeModel.sector ∧
                                        ¬physicalPdsWithoutActiveAmplitudeModel.NonvacuousRenormalizedPredictionAt ∧
                                          ¬physicalThreeBosonWithoutCutoffCancellationModel.foundation.MatchedAt
                                              .threeBosonOnShellAmplitude
                                                .shiftedScale
                                                  .largeScatteringLengthThreeBodyLowEnergy
                                                    physicalThreeBosonWithoutCutoffCancellationModel.sector ∧
                                            ¬physicalThreeBosonWithoutCutoffCancellationModel.NonvacuousRenormalizedPredictionAt ∧
                                              physicalPdsNuclearRenormalizationContext.EstablishedRenormalizedPredictionAt
                                                  physicalPdsNuclearRenormalizationModel ∧
                                                physicalThreeBosonRenormalizationControlContext.EstablishedRenormalizedPredictionAt
                                                    physicalThreeBosonRenormalizationControlModel := by
  have pdsTargetActive :
      physicalPdsNuclearRenormalizationModel.foundation.TargetPredictionActiveAt
        .twoNucleonOnShellAmplitude .pionInclusiveLowMomentum
          physicalPdsNuclearRenormalizationModel.sector :=
    ⟨.twoNucleonSingletAmplitude, .singletPhysicalAmplitude,
      trivial, trivial, trivial⟩
  have pdsParametersRun :
      physicalPdsNuclearRenormalizationModel.foundation.ParametersRun :=
    ⟨.referenceScale, .shiftedScale, by decide⟩
  have pdsAllScaleMatching :
      ∀ scale,
        physicalPdsNuclearRenormalizationModel.foundation.MatchedAt
          .twoNucleonOnShellAmplitude scale .pionInclusiveLowMomentum
            physicalPdsNuclearRenormalizationModel.sector := by
    intro scale observable inSector observableIn value
    cases scale <;> cases observable <;> cases value <;>
      simp_all [physicalPdsNuclearRenormalizationModel,
        physicalPdsNuclearRenormalizationContext, calculationModel]
  have pdsScaleIndependence :=
    all_scale_matching_and_active_target_establish_nonvacuous_scale_independent_predictions
      physicalPdsNuclearRenormalizationModel.foundation
        .twoNucleonOnShellAmplitude .pionInclusiveLowMomentum
          physicalPdsNuclearRenormalizationModel.sector
            ⟨.referenceScale, .shiftedScale, by decide⟩
              pdsTargetActive pdsAllScaleMatching
  have pdsNonvacuous :
      physicalPdsNuclearRenormalizationModel.NonvacuousRenormalizedPredictionAt := by
    refine ⟨trivial, trivial, trivial, ?_, trivial, trivial,
      pdsTargetActive, pdsParametersRun,
      pdsAllScaleMatching, pdsScaleIndependence⟩
    simp [physicalPdsNuclearRenormalizationModel,
      physicalPdsNuclearRenormalizationContext, calculationModel]
  have pdsEstablished :
      physicalPdsNuclearRenormalizationContext.EstablishedRenormalizedPredictionAt
        physicalPdsNuclearRenormalizationModel :=
    ⟨rfl, pdsNonvacuous,
      matching_at_every_scale_implies_prediction_agreement_across_scales
        physicalPdsNuclearRenormalizationModel.foundation
          .twoNucleonOnShellAmplitude .pionInclusiveLowMomentum
            physicalPdsNuclearRenormalizationModel.sector pdsAllScaleMatching⟩
  have threeBodyTargetActive :
      physicalThreeBosonRenormalizationControlModel.foundation.TargetPredictionActiveAt
        .threeBosonOnShellAmplitude
          .largeScatteringLengthThreeBodyLowEnergy
            physicalThreeBosonRenormalizationControlModel.sector :=
    ⟨.particleDimerScatteringAmplitude, .particleDimerPhysicalAmplitude,
      trivial, trivial, trivial⟩
  have threeBodyParametersRun :
      physicalThreeBosonRenormalizationControlModel.foundation.ParametersRun :=
    ⟨.referenceScale, .shiftedScale, by decide⟩
  have threeBodyAllScaleMatching :
      ∀ scale,
        physicalThreeBosonRenormalizationControlModel.foundation.MatchedAt
          .threeBosonOnShellAmplitude scale
            .largeScatteringLengthThreeBodyLowEnergy
              physicalThreeBosonRenormalizationControlModel.sector := by
    intro scale observable inSector observableIn value
    cases scale <;> cases observable <;> cases value <;>
      simp_all [physicalThreeBosonRenormalizationControlModel,
        physicalThreeBosonRenormalizationControlContext,
        physicalPdsNuclearRenormalizationContext, calculationModel]
  have threeBodyScaleIndependence :=
    all_scale_matching_and_active_target_establish_nonvacuous_scale_independent_predictions
      physicalThreeBosonRenormalizationControlModel.foundation
        .threeBosonOnShellAmplitude
          .largeScatteringLengthThreeBodyLowEnergy
            physicalThreeBosonRenormalizationControlModel.sector
              ⟨.referenceScale, .shiftedScale, by decide⟩
                threeBodyTargetActive threeBodyAllScaleMatching
  have threeBodyNonvacuous :
      physicalThreeBosonRenormalizationControlModel.NonvacuousRenormalizedPredictionAt := by
    refine ⟨trivial, trivial, trivial, ?_, trivial, trivial,
      threeBodyTargetActive, threeBodyParametersRun,
      threeBodyAllScaleMatching, threeBodyScaleIndependence⟩
    simp [physicalThreeBosonRenormalizationControlModel,
      physicalThreeBosonRenormalizationControlContext,
      physicalPdsNuclearRenormalizationContext, calculationModel]
  have threeBodyEstablished :
      physicalThreeBosonRenormalizationControlContext.EstablishedRenormalizedPredictionAt
        physicalThreeBosonRenormalizationControlModel :=
    ⟨rfl, threeBodyNonvacuous,
      matching_at_every_scale_implies_prediction_agreement_across_scales
        physicalThreeBosonRenormalizationControlModel.foundation
          .threeBosonOnShellAmplitude
            .largeScatteringLengthThreeBodyLowEnergy
              physicalThreeBosonRenormalizationControlModel.sector
                threeBodyAllScaleMatching⟩
  have noFrozenFlow :
      ¬physicalPdsWithFrozenContactCouplingModel.foundation.ParametersRun := by
    intro running
    obtain ⟨left, right, distinct⟩ := running
    exact distinct rfl
  have noActivePdsAmplitude :
      ¬physicalPdsWithoutActiveAmplitudeModel.foundation.TargetPredictionActiveAt
        .twoNucleonOnShellAmplitude .pionInclusiveLowMomentum
          physicalPdsWithoutActiveAmplitudeModel.sector := by
    intro active
    obtain ⟨observable, value, _inSector, _inRegime, prediction⟩ := active
    cases observable <;> cases value <;>
      simp [physicalPdsWithoutActiveAmplitudeModel,
        physicalPdsWithoutActiveAmplitudeContext,
        physicalPdsNuclearRenormalizationContext, calculationModel]
        at prediction
  have noCutoffMatching :
      ¬physicalThreeBosonWithoutCutoffCancellationModel.foundation.MatchedAt
        .threeBosonOnShellAmplitude .shiftedScale
          .largeScatteringLengthThreeBodyLowEnergy
            physicalThreeBosonWithoutCutoffCancellationModel.sector := by
    intro matching
    have prediction :=
      matching .particleDimerScatteringAmplitude trivial trivial
        .particleDimerPhysicalAmplitude
    simp [physicalThreeBosonWithoutCutoffCancellationModel,
      physicalThreeBosonWithoutCutoffCancellationContext,
      physicalThreeBosonRenormalizationControlContext,
      physicalPdsNuclearRenormalizationContext, calculationModel]
      at prediction
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, trivial, trivial, id, trivial, id,
    id, ?_, trivial, noFrozenFlow, ?_, noActivePdsAmplitude, ?_,
    noCutoffMatching, ?_, pdsEstablished, threeBodyEstablished⟩
  · intro nonvacuous
    exact nonvacuous.2.2.2.2.1
  · intro nonvacuous
    exact noFrozenFlow nonvacuous.2.2.2.2.2.2.2.1
  · intro nonvacuous
    exact noActivePdsAmplitude nonvacuous.2.2.2.2.2.2.1
  · intro nonvacuous
    exact noCutoffMatching
      (nonvacuous.2.2.2.2.2.2.2.2.1 .shiftedScale)

open PhysicsLogic.Philosophy.EpistemicStatus

noncomputable section

inductive PhysicalNuclearRenormalizationSource where
  | kaplanSavageWise1998
  | bedaqueHammerVanKolck1998
deriving DecidableEq, Repr

inductive PhysicalNuclearRenormalizationDerivation where
  | powerDivergenceSubtractedTwoNucleonLoop
  | resummedPionlessContactAmplitude
  | exactRunningContactCouplingsAndBetaFunctions
  | lowMomentumEffectiveRangeMatching
  | perturbativePionExchangeCountertermCancellation
  | pairwiseThreeBodyUltravioletObstruction
  | oneDatumLogPeriodicThreeBodyForce
  | phaseLockedLowEnergyParticleDimerPrediction
deriving DecidableEq, Repr

inductive PhysicalNuclearRenormalizationBranch where
  | pdsComplexLoopAtDistinctSubtractionScales
  | scaleIndependentResummedOnShellAmplitude
  | runningCZeroCTwoAndBetaFunctions
  | physicalSingletDataAndEffectiveRangeExpansion
  | boundStatePoleExcludedFromFiniteAmplitude
  | perturbativePionLogarithmAndCounterterm
  | pairwiseOnlyCutoffDependentThreeBodyAmplitude
  | explicitLogPeriodicSineRatioForce
  | oneDatumPhaseLockedCutoffIndependentPrediction
deriving DecidableEq, Repr

inductive PhysicalNuclearRenormalizationScopeClaim where
  | pdsLoopRetainsSubtractionScaleAndImaginaryMomentum
  | runningContactsCancelPDSScaleInTheOnShellAmplitude
  | effectiveRangeDataAndBoundStatePoleAreSeparate
  | perturbativePionLogRequiresItsOwnCounterterm
  | individuallyFiniteThreeBodyDiagramsCanHaveCutoffSensitiveResummation
  | oneThreeBodyDatumFixesTheLogPeriodicRunningForce
  | phaseLockingGivesOnlyLowMomentumCutoffAgreement
  | frozenContactCouplingGivesScaleIndependentPDSAmplitudes
  | twoBodyDataAloneDetermineTheThreeBodyLimitCyclePhase
  | theLimitCycleRunningLawIsFiniteAtEveryCutoff
  | oneDatumControlsAllEnergiesWithoutCutoffCorrections
  | perturbativePionTreatmentIsAnAllOrdersNonperturbativeProof
deriving DecidableEq, Repr

structure PhysicalNuclearRenormalizationReadout where
  source : PhysicalNuclearRenormalizationSource
  derivation : PhysicalNuclearRenormalizationDerivation
  branch : PhysicalNuclearRenormalizationBranch
  model :
    RenormalizedPredictionCalculationModel
      PhysicalRenormalizationSystem PhysicalRenormalizationTarget
      PhysicalRenormalizationEffectiveDescription PhysicalRenormalizationScale
      PhysicalRenormalizationRegime PhysicalRenormalizationObservable
      PhysicalRenormalizationValue PhysicalRenormalizationParameter
  nucleonMassValue : Real
  referenceSubtractionScaleValue : Real
  shiftedSubtractionScaleValue : Real
  onShellMomentumValue : Real
  centerOfMassEnergyValue : Real
  referencePDSLoopValue : Complex
  shiftedPDSLoopValue : Complex
  scatteringLengthValue : Real
  effectiveRangeValue : Real
  referenceContactCZeroValue : Real
  shiftedContactCZeroValue : Real
  referenceContactCTwoValue : Real
  shiftedContactCTwoValue : Real
  referenceCZeroDerivativeValue : Real
  referenceCTwoDerivativeValue : Real
  referenceCZeroBetaValue : Real
  referenceCTwoBetaValue : Real
  referenceBubbleDenominatorValue : Complex
  shiftedBubbleDenominatorValue : Complex
  referencePhysicalAmplitudeValue : Complex
  shiftedPhysicalAmplitudeValue : Complex
  effectiveRangeMomentumValue : Real
  phaseShiftCotangentValue : Real
  physicalSingletScatteringLengthValue : Real
  physicalSingletEffectiveRangeValue : Real
  boundStateImaginaryMomentumValue : Complex
  boundStateDenominatorValue : Complex
  pionLoopLogarithmValue : Real
  pionCountertermValue : Real
  pionMatchedPredictionValue : Real
  scalingExponentValue : Real
  referenceThreeBodyCutoffValue : Real
  shiftedThreeBodyCutoffValue : Real
  limitCycleReferenceScaleValue : Real
  referenceLogarithmicPhaseValue : Real
  shiftedLogarithmicPhaseValue : Real
  arctangentPhaseShiftValue : Real
  referenceDimensionlessThreeBodyForceValue : Real
  shiftedDimensionlessThreeBodyForceValue : Real
  threeBodyBosonMassValue : Real
  threeBodyPairCouplingValue : Real
  referenceDimensionfulThreeBodyForceValue : Real
  pairwiseOnlyReferenceAmplitudeValue : Real
  pairwiseOnlyShiftedAmplitudeValue : Real
  phaseLockedReferencePredictionValue : Real
  phaseLockedShiftedPredictionValue : Real
  externalLowMomentumValue : Real
  calibrationDatumCountValue : Nat
  lowMomentumRemainderUpperBoundValue : Real
  bubbleAmplitudeDefinedOnlyAwayFromPoles : Bool
  pionsTreatedPerturbatively : Bool
  eachFiniteThreeBodyDiagramUVFinite : Bool
  infinitePairwiseResummationCutoffSensitive : Bool
  threeBodyPhaseFixedByIndependentDatum : Bool
  sineRatioPoleExplicitlyExcluded : Bool
  allEnergyCutoffIndependenceEstablished : Bool

def PhysicalKSWComplexPDSLoopAt
    (readout : PhysicalNuclearRenormalizationReadout) : Prop :=
  readout.source = .kaplanSavageWise1998 ∧
    readout.derivation = .powerDivergenceSubtractedTwoNucleonLoop ∧
      readout.branch = .pdsComplexLoopAtDistinctSubtractionScales ∧
        readout.model = physicalPdsNuclearRenormalizationModel ∧
          0 < readout.nucleonMassValue ∧
            readout.referenceSubtractionScaleValue <
                readout.shiftedSubtractionScaleValue ∧
              readout.nucleonMassValue * readout.centerOfMassEnergyValue =
                  readout.onShellMomentumValue ^ 2 ∧
                readout.referencePDSLoopValue =
                    -(Complex.ofReal (readout.nucleonMassValue / (4 * Real.pi)) *
                      (Complex.ofReal readout.referenceSubtractionScaleValue +
                        Complex.I * Complex.ofReal readout.onShellMomentumValue)) ∧
                  readout.shiftedPDSLoopValue =
                    -(Complex.ofReal (readout.nucleonMassValue / (4 * Real.pi)) *
                      (Complex.ofReal readout.shiftedSubtractionScaleValue +
                        Complex.I * Complex.ofReal readout.onShellMomentumValue))

def PhysicalKSWScaleIndependentResummedAmplitudeAt
    (readout : PhysicalNuclearRenormalizationReadout) : Prop :=
  readout.source = .kaplanSavageWise1998 ∧
    readout.derivation = .resummedPionlessContactAmplitude ∧
      readout.branch = .scaleIndependentResummedOnShellAmplitude ∧
        readout.model = physicalPdsNuclearRenormalizationModel ∧
          readout.referenceBubbleDenominatorValue =
              1 + Complex.ofReal
                    (readout.nucleonMassValue *
                      readout.referenceContactCZeroValue / (4 * Real.pi)) *
                  (Complex.ofReal readout.referenceSubtractionScaleValue +
                    Complex.I * Complex.ofReal readout.onShellMomentumValue) ∧
            readout.shiftedBubbleDenominatorValue =
                1 + Complex.ofReal
                      (readout.nucleonMassValue *
                        readout.shiftedContactCZeroValue / (4 * Real.pi)) *
                    (Complex.ofReal readout.shiftedSubtractionScaleValue +
                      Complex.I * Complex.ofReal readout.onShellMomentumValue) ∧
              readout.referenceBubbleDenominatorValue ≠ 0 ∧
                readout.shiftedBubbleDenominatorValue ≠ 0 ∧
                  readout.referencePhysicalAmplitudeValue =
                      -Complex.ofReal readout.referenceContactCZeroValue /
                        readout.referenceBubbleDenominatorValue ∧
                    readout.shiftedPhysicalAmplitudeValue =
                        -Complex.ofReal readout.shiftedContactCZeroValue /
                          readout.shiftedBubbleDenominatorValue ∧
                      readout.referencePhysicalAmplitudeValue =
                        readout.shiftedPhysicalAmplitudeValue

def PhysicalKSWRunningContactsAndBetaFunctionsAt
    (readout : PhysicalNuclearRenormalizationReadout) : Prop :=
  readout.source = .kaplanSavageWise1998 ∧
    readout.derivation = .exactRunningContactCouplingsAndBetaFunctions ∧
      readout.branch = .runningCZeroCTwoAndBetaFunctions ∧
        readout.model = physicalPdsNuclearRenormalizationModel ∧
          readout.referenceContactCZeroValue =
              (4 * Real.pi / readout.nucleonMassValue) /
                (-readout.referenceSubtractionScaleValue +
                  1 / readout.scatteringLengthValue) ∧
            readout.shiftedContactCZeroValue =
                (4 * Real.pi / readout.nucleonMassValue) /
                  (-readout.shiftedSubtractionScaleValue +
                    1 / readout.scatteringLengthValue) ∧
              readout.referenceContactCTwoValue =
                  (2 * Real.pi / readout.nucleonMassValue) *
                    (1 / (-readout.referenceSubtractionScaleValue +
                      1 / readout.scatteringLengthValue)) ^ 2 *
                      readout.effectiveRangeValue ∧
                readout.referenceCZeroBetaValue =
                    readout.referenceSubtractionScaleValue *
                      readout.referenceCZeroDerivativeValue ∧
                  readout.referenceCZeroBetaValue =
                      readout.nucleonMassValue / (4 * Real.pi) *
                        readout.referenceContactCZeroValue ^ 2 *
                          readout.referenceSubtractionScaleValue ∧
                    readout.referenceCTwoBetaValue =
                        readout.referenceSubtractionScaleValue *
                          readout.referenceCTwoDerivativeValue ∧
                      readout.referenceCTwoBetaValue =
                        readout.nucleonMassValue / (2 * Real.pi) *
                          readout.referenceContactCZeroValue *
                            readout.referenceContactCTwoValue *
                              readout.referenceSubtractionScaleValue

def PhysicalKSWEffectiveRangeAndObservedSingletAt
    (readout : PhysicalNuclearRenormalizationReadout) : Prop :=
  readout.source = .kaplanSavageWise1998 ∧
    readout.derivation = .lowMomentumEffectiveRangeMatching ∧
      readout.branch = .physicalSingletDataAndEffectiveRangeExpansion ∧
        readout.model = physicalPdsNuclearRenormalizationModel ∧
          readout.phaseShiftCotangentValue =
              -1 / readout.scatteringLengthValue +
                (1 / 2 : Real) * readout.effectiveRangeValue *
                  readout.effectiveRangeMomentumValue ^ 2 ∧
            readout.physicalSingletScatteringLengthValue = -23714 / 1000 ∧
              readout.physicalSingletEffectiveRangeValue = 273 / 100 ∧
                readout.physicalSingletScatteringLengthValue < 0

def PhysicalKSWBothContactOrdersRunAt
    (readout : PhysicalNuclearRenormalizationReadout) : Prop :=
  PhysicalKSWRunningContactsAndBetaFunctionsAt readout ∧
    readout.shiftedContactCTwoValue =
        (2 * Real.pi / readout.nucleonMassValue) *
          (1 / (-readout.shiftedSubtractionScaleValue +
            1 / readout.scatteringLengthValue)) ^ 2 *
            readout.effectiveRangeValue ∧
      readout.referenceContactCTwoValue ≠ readout.shiftedContactCTwoValue

def PhysicalKSWBoundStatePoleIsNotAFiniteAmplitudeAt
    (readout : PhysicalNuclearRenormalizationReadout) : Prop :=
  readout.source = .kaplanSavageWise1998 ∧
    readout.derivation = .resummedPionlessContactAmplitude ∧
      readout.branch = .boundStatePoleExcludedFromFiniteAmplitude ∧
        readout.model = physicalPdsNuclearRenormalizationModel ∧
          readout.boundStateImaginaryMomentumValue =
              Complex.I / Complex.ofReal readout.scatteringLengthValue ∧
            readout.boundStateDenominatorValue =
                1 + Complex.ofReal
                      (readout.nucleonMassValue *
                        readout.referenceContactCZeroValue / (4 * Real.pi)) *
                    (Complex.ofReal readout.referenceSubtractionScaleValue +
                      Complex.I * readout.boundStateImaginaryMomentumValue) ∧
              readout.boundStateDenominatorValue = 0 ∧
                readout.bubbleAmplitudeDefinedOnlyAwayFromPoles = true

def PhysicalKSWPerturbativePionLogCancellationAt
    (readout : PhysicalNuclearRenormalizationReadout) : Prop :=
  readout.source = .kaplanSavageWise1998 ∧
    readout.derivation = .perturbativePionExchangeCountertermCancellation ∧
      readout.branch = .perturbativePionLogarithmAndCounterterm ∧
        readout.model = physicalPdsNuclearRenormalizationModel ∧
          0 < readout.pionLoopLogarithmValue ∧
            readout.pionLoopLogarithmValue + readout.pionCountertermValue = 0 ∧
              readout.pionMatchedPredictionValue = 1 ∧
                readout.pionsTreatedPerturbatively = true

def PhysicalBHvKPairwiseOnlyCutoffObstructionAt
    (readout : PhysicalNuclearRenormalizationReadout) : Prop :=
  readout.source = .bedaqueHammerVanKolck1998 ∧
    readout.derivation = .pairwiseThreeBodyUltravioletObstruction ∧
      readout.branch = .pairwiseOnlyCutoffDependentThreeBodyAmplitude ∧
        readout.model = physicalThreeBosonRenormalizationControlModel ∧
          readout.eachFiniteThreeBodyDiagramUVFinite = true ∧
            readout.infinitePairwiseResummationCutoffSensitive = true ∧
              readout.pairwiseOnlyReferenceAmplitudeValue ≠
                readout.pairwiseOnlyShiftedAmplitudeValue

def PhysicalBHvKLogPeriodicThreeBodyForceAt
    (readout : PhysicalNuclearRenormalizationReadout) : Prop :=
  readout.source = .bedaqueHammerVanKolck1998 ∧
    readout.derivation = .oneDatumLogPeriodicThreeBodyForce ∧
      readout.branch = .explicitLogPeriodicSineRatioForce ∧
        readout.model = physicalThreeBosonRenormalizationControlModel ∧
          0 < readout.scalingExponentValue ∧
            0 < readout.referenceThreeBodyCutoffValue ∧
              0 < readout.limitCycleReferenceScaleValue ∧
                readout.referenceLogarithmicPhaseValue =
                    readout.scalingExponentValue *
                      Real.log (readout.referenceThreeBodyCutoffValue /
                        readout.limitCycleReferenceScaleValue) ∧
                  readout.arctangentPhaseShiftValue =
                      Real.arctan (1 / readout.scalingExponentValue) ∧
                    Real.sin
                        (readout.referenceLogarithmicPhaseValue +
                          readout.arctangentPhaseShiftValue) ≠ 0 ∧
                      readout.referenceDimensionlessThreeBodyForceValue =
                          -Real.sin
                            (readout.referenceLogarithmicPhaseValue -
                              readout.arctangentPhaseShiftValue) /
                            Real.sin
                              (readout.referenceLogarithmicPhaseValue +
                                readout.arctangentPhaseShiftValue) ∧
                        readout.referenceDimensionfulThreeBodyForceValue =
                            2 * readout.threeBodyBosonMassValue *
                              readout.threeBodyPairCouplingValue ^ 2 *
                                readout.referenceDimensionlessThreeBodyForceValue /
                                  readout.referenceThreeBodyCutoffValue ^ 2 ∧
                          readout.sineRatioPoleExplicitlyExcluded = true

def PhysicalBHvKOneDatumPhaseLockedPredictionAt
    (readout : PhysicalNuclearRenormalizationReadout) : Prop :=
  readout.source = .bedaqueHammerVanKolck1998 ∧
    readout.derivation = .phaseLockedLowEnergyParticleDimerPrediction ∧
      readout.branch = .oneDatumPhaseLockedCutoffIndependentPrediction ∧
        readout.model = physicalThreeBosonRenormalizationControlModel ∧
          readout.calibrationDatumCountValue = 1 ∧
            readout.threeBodyPhaseFixedByIndependentDatum = true ∧
              readout.phaseLockedReferencePredictionValue =
                  readout.phaseLockedShiftedPredictionValue ∧
                0 < readout.externalLowMomentumValue ∧
                  readout.externalLowMomentumValue <
                      readout.referenceThreeBodyCutoffValue ∧
                    readout.lowMomentumRemainderUpperBoundValue =
                        readout.externalLowMomentumValue /
                          readout.referenceThreeBodyCutoffValue ∧
                      readout.allEnergyCutoffIndependenceEstablished = false

def PhysicalBHvKShiftedCutoffLimitCycleAt
    (readout : PhysicalNuclearRenormalizationReadout) : Prop :=
  PhysicalBHvKLogPeriodicThreeBodyForceAt readout ∧
    readout.referenceThreeBodyCutoffValue <
        readout.shiftedThreeBodyCutoffValue ∧
      readout.shiftedLogarithmicPhaseValue =
          readout.scalingExponentValue *
            Real.log (readout.shiftedThreeBodyCutoffValue /
              readout.limitCycleReferenceScaleValue) ∧
        Real.sin
            (readout.shiftedLogarithmicPhaseValue +
              readout.arctangentPhaseShiftValue) ≠ 0 ∧
          readout.shiftedDimensionlessThreeBodyForceValue =
            -Real.sin
                (readout.shiftedLogarithmicPhaseValue -
                  readout.arctangentPhaseShiftValue) /
              Real.sin
                (readout.shiftedLogarithmicPhaseValue +
                  readout.arctangentPhaseShiftValue)

def physicalKSWReferencePDSLoopReadout :
    PhysicalNuclearRenormalizationReadout where
  source := .kaplanSavageWise1998
  derivation := .powerDivergenceSubtractedTwoNucleonLoop
  branch := .pdsComplexLoopAtDistinctSubtractionScales
  model := physicalPdsNuclearRenormalizationModel
  nucleonMassValue := 4 * Real.pi
  referenceSubtractionScaleValue := 1
  shiftedSubtractionScaleValue := 3 / 2
  onShellMomentumValue := 1
  centerOfMassEnergyValue := 1 / (4 * Real.pi)
  referencePDSLoopValue := -((1 : Complex) + Complex.I)
  shiftedPDSLoopValue := -((3 / 2 : Complex) + Complex.I)
  scatteringLengthValue := 1 / 2
  effectiveRangeValue := 2
  referenceContactCZeroValue := 1
  shiftedContactCZeroValue := 2
  referenceContactCTwoValue := 1
  shiftedContactCTwoValue := 4
  referenceCZeroDerivativeValue := 1
  referenceCTwoDerivativeValue := 2
  referenceCZeroBetaValue := 1
  referenceCTwoBetaValue := 2
  referenceBubbleDenominatorValue := (2 : Complex) + Complex.I
  shiftedBubbleDenominatorValue := (4 : Complex) + 2 * Complex.I
  referencePhysicalAmplitudeValue := -(1 : Complex) / (2 + Complex.I)
  shiftedPhysicalAmplitudeValue := -(1 : Complex) / (2 + Complex.I)
  effectiveRangeMomentumValue := 1 / 2
  phaseShiftCotangentValue := -7 / 4
  physicalSingletScatteringLengthValue := -23714 / 1000
  physicalSingletEffectiveRangeValue := 273 / 100
  boundStateImaginaryMomentumValue := 2 * Complex.I
  boundStateDenominatorValue := 0
  pionLoopLogarithmValue := Real.log 2
  pionCountertermValue := -Real.log 2
  pionMatchedPredictionValue := 1
  scalingExponentValue := 629 / 625
  referenceThreeBodyCutoffValue := 1
  shiftedThreeBodyCutoffValue := 2
  limitCycleReferenceScaleValue := 1
  referenceLogarithmicPhaseValue := 0
  shiftedLogarithmicPhaseValue := 629 / 625 * Real.log 2
  arctangentPhaseShiftValue := Real.arctan (625 / 629)
  referenceDimensionlessThreeBodyForceValue := 1
  shiftedDimensionlessThreeBodyForceValue :=
    -Real.sin
        ((629 / 625 : Real) * Real.log 2 -
          Real.arctan (625 / 629)) /
      Real.sin
        ((629 / 625 : Real) * Real.log 2 +
          Real.arctan (625 / 629))
  threeBodyBosonMassValue := 2
  threeBodyPairCouplingValue := 1
  referenceDimensionfulThreeBodyForceValue := 4
  pairwiseOnlyReferenceAmplitudeValue := 1
  pairwiseOnlyShiftedAmplitudeValue := 2
  phaseLockedReferencePredictionValue := 7 / 5
  phaseLockedShiftedPredictionValue := 7 / 5
  externalLowMomentumValue := 1 / 10
  calibrationDatumCountValue := 1
  lowMomentumRemainderUpperBoundValue := 1 / 10
  bubbleAmplitudeDefinedOnlyAwayFromPoles := true
  pionsTreatedPerturbatively := true
  eachFiniteThreeBodyDiagramUVFinite := true
  infinitePairwiseResummationCutoffSensitive := true
  threeBodyPhaseFixedByIndependentDatum := true
  sineRatioPoleExplicitlyExcluded := true
  allEnergyCutoffIndependenceEstablished := false

def physicalKSWResummedAmplitudeReadout :=
  { physicalKSWReferencePDSLoopReadout with
    derivation := .resummedPionlessContactAmplitude
    branch := .scaleIndependentResummedOnShellAmplitude }

def physicalKSWRunningContactsReadout :=
  { physicalKSWReferencePDSLoopReadout with
    derivation := .exactRunningContactCouplingsAndBetaFunctions
    branch := .runningCZeroCTwoAndBetaFunctions }

def physicalKSWEffectiveRangeReadout :=
  { physicalKSWReferencePDSLoopReadout with
    derivation := .lowMomentumEffectiveRangeMatching
    branch := .physicalSingletDataAndEffectiveRangeExpansion }

def physicalKSWBoundStatePoleReadout :=
  { physicalKSWReferencePDSLoopReadout with
    derivation := .resummedPionlessContactAmplitude
    branch := .boundStatePoleExcludedFromFiniteAmplitude }

def physicalKSWPionCountertermReadout :=
  { physicalKSWReferencePDSLoopReadout with
    derivation := .perturbativePionExchangeCountertermCancellation
    branch := .perturbativePionLogarithmAndCounterterm }

def physicalBHvKPairwiseCutoffObstructionReadout :=
  { physicalKSWReferencePDSLoopReadout with
    source := .bedaqueHammerVanKolck1998
    derivation := .pairwiseThreeBodyUltravioletObstruction
    branch := .pairwiseOnlyCutoffDependentThreeBodyAmplitude
    model := physicalThreeBosonRenormalizationControlModel }

def physicalBHvKLimitCycleForceReadout :=
  { physicalBHvKPairwiseCutoffObstructionReadout with
    derivation := .oneDatumLogPeriodicThreeBodyForce
    branch := .explicitLogPeriodicSineRatioForce }

def physicalBHvKPhaseLockedPredictionReadout :=
  { physicalBHvKPairwiseCutoffObstructionReadout with
    derivation := .phaseLockedLowEnergyParticleDimerPrediction
    branch := .oneDatumPhaseLockedCutoffIndependentPrediction }

def physicalKSWErasedImaginaryLoopControl :=
  { physicalKSWReferencePDSLoopReadout with
    referencePDSLoopValue := -(1 : Complex) }

def physicalKSWFrozenShiftedContactControl :=
  { physicalKSWRunningContactsReadout with
    shiftedContactCZeroValue := 1 }

def physicalKSWFrozenShiftedCTwoControl :=
  { physicalKSWRunningContactsReadout with
    shiftedContactCTwoValue := 1 }

def physicalKSWScaleDependentAmplitudeControl :=
  { physicalKSWResummedAmplitudeReadout with
    shiftedPhysicalAmplitudeValue := -(2 : Complex) / (2 + Complex.I) }

def physicalKSWWrongCTwoBetaControl :=
  { physicalKSWRunningContactsReadout with
    referenceCTwoBetaValue := 1 }

def physicalKSWWrongEffectiveRangeSignControl :=
  { physicalKSWEffectiveRangeReadout with
    phaseShiftCotangentValue := -9 / 4 }

def physicalKSWBoundStatePoleDeclaredFiniteControl :=
  { physicalKSWBoundStatePoleReadout with
    bubbleAmplitudeDefinedOnlyAwayFromPoles := false }

def physicalKSWErasedPionCountertermControl :=
  { physicalKSWPionCountertermReadout with
    pionCountertermValue := 0 }

def physicalBHvKPairwiseResummationDeclaredCutoffIndependentControl :=
  { physicalBHvKPairwiseCutoffObstructionReadout with
    infinitePairwiseResummationCutoffSensitive := false }

def physicalBHvKWrongSineRatioForceControl :=
  { physicalBHvKLimitCycleForceReadout with
    referenceDimensionlessThreeBodyForceValue := 0 }

def physicalBHvKWrongShiftedSineRatioForceControl :=
  { physicalBHvKLimitCycleForceReadout with
    shiftedDimensionlessThreeBodyForceValue :=
      physicalBHvKLimitCycleForceReadout.shiftedDimensionlessThreeBodyForceValue +
        1 }

def physicalBHvKLimitCyclePoleDeclaredFiniteControl :=
  { physicalBHvKLimitCycleForceReadout with
    sineRatioPoleExplicitlyExcluded := false }

def physicalBHvKMissingIndependentDatumControl :=
  { physicalBHvKPhaseLockedPredictionReadout with
    threeBodyPhaseFixedByIndependentDatum := false }

def physicalBHvKAllEnergyAgreementOverclaimControl :=
  { physicalBHvKPhaseLockedPredictionReadout with
    allEnergyCutoffIndependenceEstablished := true }

def physicalNuclearRenormalizationPossibility :
    PossibilityStatusContext
      PhysicalNuclearRenormalizationScopeClaim
      PhysicalNuclearRenormalizationSource where
  consideredPossibleAt
    | .oneDatumControlsAllEnergiesWithoutCutoffCorrections,
        .bedaqueHammerVanKolck1998 => True
    | _, _ => False

def physicalNuclearRenormalizationEstablishment :
    EstablishmentStatusContext
      PhysicalNuclearRenormalizationScopeClaim
      PhysicalNuclearRenormalizationSource where
  establishedAt
    | .pdsLoopRetainsSubtractionScaleAndImaginaryMomentum,
        .kaplanSavageWise1998 => True
    | .runningContactsCancelPDSScaleInTheOnShellAmplitude,
        .kaplanSavageWise1998 => True
    | .effectiveRangeDataAndBoundStatePoleAreSeparate,
        .kaplanSavageWise1998 => True
    | .perturbativePionLogRequiresItsOwnCounterterm,
        .kaplanSavageWise1998 => True
    | .individuallyFiniteThreeBodyDiagramsCanHaveCutoffSensitiveResummation,
        .bedaqueHammerVanKolck1998 => True
    | .oneThreeBodyDatumFixesTheLogPeriodicRunningForce,
        .bedaqueHammerVanKolck1998 => True
    | .phaseLockingGivesOnlyLowMomentumCutoffAgreement,
        .bedaqueHammerVanKolck1998 => True
    | _, _ => False

theorem physical_ksw_pds_loop_retains_scale_and_imaginary_on_shell_momentum :
    PhysicalKSWComplexPDSLoopAt physicalKSWReferencePDSLoopReadout ∧
      physicalKSWReferencePDSLoopReadout.referencePDSLoopValue ≠
        physicalKSWReferencePDSLoopReadout.shiftedPDSLoopValue := by
  have piPositive : 0 < Real.pi := Real.pi_pos
  have piNonzero : Real.pi ≠ 0 := ne_of_gt piPositive
  constructor
  · refine ⟨rfl, rfl, rfl, rfl, ?_,
      by change (1 : Real) < 3 / 2; norm_num, ?_, ?_, ?_⟩
    · change (0 : Real) < 4 * Real.pi
      positivity
    · change (4 * Real.pi) * (1 / (4 * Real.pi)) = (1 : Real) ^ 2
      field_simp
    · change -((1 : Complex) + Complex.I) =
        -(Complex.ofReal ((4 * Real.pi) / (4 * Real.pi)) *
          (Complex.ofReal (1 : Real) + Complex.I * Complex.ofReal (1 : Real)))
      simp [piNonzero]
    · change -((3 / 2 : Complex) + Complex.I) =
        -(Complex.ofReal ((4 * Real.pi) / (4 * Real.pi)) *
          (Complex.ofReal (3 / 2 : Real) + Complex.I * Complex.ofReal (1 : Real)))
      simp [piNonzero]
  · intro equal
    have realParts := congrArg Complex.re equal
    norm_num [physicalKSWReferencePDSLoopReadout] at realParts

theorem physical_ksw_running_contacts_have_the_original_exact_beta_functions :
    PhysicalKSWRunningContactsAndBetaFunctionsAt physicalKSWRunningContactsReadout ∧
      physicalKSWRunningContactsReadout.referenceContactCZeroValue = 1 ∧
        physicalKSWRunningContactsReadout.shiftedContactCZeroValue = 2 ∧
          physicalKSWRunningContactsReadout.referenceCTwoBetaValue = 2 := by
  have piPositive : 0 < Real.pi := Real.pi_pos
  have piNonzero : Real.pi ≠ 0 := ne_of_gt piPositive
  norm_num [PhysicalKSWRunningContactsAndBetaFunctionsAt,
    physicalKSWRunningContactsReadout, physicalKSWReferencePDSLoopReadout,
    piNonzero]
  refine ⟨?_, ?_, ?_⟩
  · change (1 : Real) = (1 : Real)⁻¹
    norm_num
  · field_simp [piNonzero] <;> norm_num [one_pow, inv_one, div_one]
    change (4 : Real) = 4 / (1 : Real) ^ 2
    norm_num
  · field_simp
    norm_num

theorem physical_ksw_resummed_amplitude_is_equal_at_two_distinct_pds_scales :
    PhysicalKSWScaleIndependentResummedAmplitudeAt
        physicalKSWResummedAmplitudeReadout ∧
      physicalKSWResummedAmplitudeReadout.referencePhysicalAmplitudeValue =
        physicalKSWResummedAmplitudeReadout.shiftedPhysicalAmplitudeValue := by
  have piPositive : 0 < Real.pi := Real.pi_pos
  have piNonzero : Real.pi ≠ 0 := ne_of_gt piPositive
  constructor
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · simp [physicalKSWResummedAmplitudeReadout,
        physicalKSWReferencePDSLoopReadout, piNonzero]
      ring
    · simp [physicalKSWResummedAmplitudeReadout,
        physicalKSWReferencePDSLoopReadout, piNonzero]
      ring
    · intro zero
      have realPart := congrArg Complex.re zero
      norm_num [physicalKSWResummedAmplitudeReadout,
        physicalKSWReferencePDSLoopReadout] at realPart
    · intro zero
      have realPart := congrArg Complex.re zero
      norm_num [physicalKSWResummedAmplitudeReadout,
        physicalKSWReferencePDSLoopReadout] at realPart
    · rfl
    · change -(1 : Complex) / (2 + Complex.I) =
        -(2 : Complex) / (4 + 2 * Complex.I)
      have denom : (2 : Complex) + Complex.I ≠ 0 := by
        intro zero
        have realPart := congrArg Complex.re zero
        norm_num at realPart
      have shifted : (4 : Complex) + 2 * Complex.I ≠ 0 := by
        intro zero
        have realPart := congrArg Complex.re zero
        norm_num at realPart
      field_simp
      ring
  · rfl

theorem physical_ksw_c_two_runs_independently_at_both_pds_subtraction_scales :
    PhysicalKSWBothContactOrdersRunAt physicalKSWRunningContactsReadout ∧
      physicalKSWRunningContactsReadout.referenceContactCTwoValue = 1 ∧
        physicalKSWRunningContactsReadout.shiftedContactCTwoValue = 4 ∧
          ¬PhysicalKSWBothContactOrdersRunAt
            physicalKSWFrozenShiftedCTwoControl := by
  have piNonzero : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have twoPiRatio :
      2 * Real.pi / (4 * Real.pi) = (1 / 2 : Real) := by
    field_simp [piNonzero]
    norm_num
  refine ⟨?_, rfl, rfl, ?_⟩
  · refine ⟨physical_ksw_running_contacts_have_the_original_exact_beta_functions.1,
      ?_, ?_⟩
    · change (4 : Real) =
        (2 * Real.pi / (4 * Real.pi)) *
          (1 / (-(3 / 2 : Real) + 1 / (1 / 2 : Real))) ^ 2 * 2
      rw [twoPiRatio]
      norm_num
    · norm_num [physicalKSWRunningContactsReadout,
        physicalKSWReferencePDSLoopReadout]
  · intro accepted
    have shifted := accepted.2.1
    change (1 : Real) =
      (2 * Real.pi / (4 * Real.pi)) *
        (1 / (-(3 / 2 : Real) + 1 / (1 / 2 : Real))) ^ 2 * 2 at shifted
    rw [twoPiRatio] at shifted
    norm_num at shifted

theorem physical_ksw_effective_range_retains_the_measured_negative_singlet_length :
    PhysicalKSWEffectiveRangeAndObservedSingletAt physicalKSWEffectiveRangeReadout ∧
      physicalKSWEffectiveRangeReadout.phaseShiftCotangentValue = -7 / 4 := by
  norm_num [PhysicalKSWEffectiveRangeAndObservedSingletAt,
    physicalKSWEffectiveRangeReadout, physicalKSWReferencePDSLoopReadout]

theorem physical_ksw_bound_state_pole_is_not_misread_as_a_finite_amplitude :
    PhysicalKSWBoundStatePoleIsNotAFiniteAmplitudeAt physicalKSWBoundStatePoleReadout ∧
      physicalKSWBoundStatePoleReadout.boundStateDenominatorValue = 0 := by
  have piPositive : 0 < Real.pi := Real.pi_pos
  have piNonzero : Real.pi ≠ 0 := ne_of_gt piPositive
  constructor
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, rfl, rfl⟩
    · norm_num [physicalKSWBoundStatePoleReadout,
        physicalKSWReferencePDSLoopReadout]
      ring
    ·
      have imaginarySquare :
          Complex.I * (2 * Complex.I) = -(2 : Complex) := by
        calc
          Complex.I * (2 * Complex.I) =
              (2 : Complex) * (Complex.I * Complex.I) := by ring
          _ = -(2 : Complex) := by rw [Complex.I_mul_I]; norm_num
      simp [physicalKSWBoundStatePoleReadout,
        physicalKSWReferencePDSLoopReadout, piNonzero, imaginarySquare]
      norm_num
  · rfl

theorem physical_ksw_perturbative_pion_log_requires_a_cancelling_counterterm :
    PhysicalKSWPerturbativePionLogCancellationAt physicalKSWPionCountertermReadout ∧
      0 < physicalKSWPionCountertermReadout.pionLoopLogarithmValue := by
  have logPositive : 0 < Real.log (2 : Real) := Real.log_pos (by norm_num)
  norm_num [PhysicalKSWPerturbativePionLogCancellationAt,
    physicalKSWPionCountertermReadout, physicalKSWReferencePDSLoopReadout,
    logPositive]

theorem physical_bhvk_finite_pairwise_diagrams_can_have_cutoff_sensitive_resummation :
    PhysicalBHvKPairwiseOnlyCutoffObstructionAt
        physicalBHvKPairwiseCutoffObstructionReadout ∧
      physicalBHvKPairwiseCutoffObstructionReadout.pairwiseOnlyReferenceAmplitudeValue ≠
        physicalBHvKPairwiseCutoffObstructionReadout.pairwiseOnlyShiftedAmplitudeValue := by
  norm_num [PhysicalBHvKPairwiseOnlyCutoffObstructionAt,
    physicalBHvKPairwiseCutoffObstructionReadout,
    physicalKSWReferencePDSLoopReadout]

theorem physical_bhvk_limit_cycle_retains_the_original_arctangent_shifted_sine_ratio :
    PhysicalBHvKLogPeriodicThreeBodyForceAt physicalBHvKLimitCycleForceReadout ∧
      physicalBHvKLimitCycleForceReadout.scalingExponentValue = 629 / 625 ∧
        physicalBHvKLimitCycleForceReadout.referenceDimensionfulThreeBodyForceValue = 4 := by
  have shiftPositive : 0 < Real.arctan (625 / 629 : Real) :=
    Real.arctan_pos.mpr (by norm_num)
  have shiftBelowPi :
      Real.arctan (625 / 629 : Real) < Real.pi :=
    (Real.arctan_lt_pi_div_two _).trans
      (by linarith [Real.pi_pos])
  have sinePositive : 0 < Real.sin (Real.arctan (625 / 629 : Real)) :=
    Real.sin_pos_of_pos_of_lt_pi shiftPositive shiftBelowPi
  constructor
  · refine ⟨rfl, rfl, rfl, rfl,
      by change (0 : Real) < 629 / 625; norm_num,
      by change (0 : Real) < 1; norm_num,
      by change (0 : Real) < 1; norm_num, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · simp [physicalBHvKLimitCycleForceReadout,
        physicalBHvKPairwiseCutoffObstructionReadout,
        physicalKSWReferencePDSLoopReadout]
    · change Real.arctan (625 / 629 : Real) =
        Real.arctan (1 / (629 / 625 : Real))
      congr 1
      norm_num
    · change Real.sin (0 + Real.arctan (625 / 629 : Real)) ≠ 0
      simpa using ne_of_gt sinePositive
    · change (1 : Real) =
        -Real.sin (0 - Real.arctan (625 / 629 : Real)) /
          Real.sin (0 + Real.arctan (625 / 629 : Real))
      rw [zero_sub, zero_add, Real.sin_neg]
      field_simp
    · norm_num [physicalBHvKLimitCycleForceReadout,
        physicalBHvKPairwiseCutoffObstructionReadout,
        physicalKSWReferencePDSLoopReadout]
  · norm_num [physicalBHvKLimitCycleForceReadout,
      physicalBHvKPairwiseCutoffObstructionReadout,
      physicalKSWReferencePDSLoopReadout]

theorem physical_bhvk_one_independent_datum_locks_only_the_low_energy_prediction :
    PhysicalBHvKOneDatumPhaseLockedPredictionAt
        physicalBHvKPhaseLockedPredictionReadout ∧
      physicalBHvKPhaseLockedPredictionReadout.phaseLockedReferencePredictionValue =
        7 / 5 := by
  norm_num [PhysicalBHvKOneDatumPhaseLockedPredictionAt,
    physicalBHvKPhaseLockedPredictionReadout,
    physicalBHvKPairwiseCutoffObstructionReadout,
    physicalKSWReferencePDSLoopReadout]

theorem physical_bhvk_limit_cycle_running_holds_at_both_distinct_cutoffs :
    PhysicalBHvKShiftedCutoffLimitCycleAt physicalBHvKLimitCycleForceReadout ∧
      physicalBHvKLimitCycleForceReadout.referenceThreeBodyCutoffValue = 1 ∧
        physicalBHvKLimitCycleForceReadout.shiftedThreeBodyCutoffValue = 2 ∧
          ¬PhysicalBHvKShiftedCutoffLimitCycleAt
            physicalBHvKWrongShiftedSineRatioForceControl := by
  have logTwoPositive : 0 < Real.log (2 : Real) :=
    Real.log_pos (by norm_num)
  have logTwoBelowOne : Real.log (2 : Real) < 1 := by
    have bound :=
      Real.log_lt_sub_one_of_pos (x := (2 : Real))
        (by norm_num) (by norm_num)
    linarith
  have exponentPositive : (0 : Real) < 629 / 625 := by norm_num
  have shiftedPhasePositive :
      0 < (629 / 625 : Real) * Real.log 2 :=
    mul_pos exponentPositive logTwoPositive
  have shiftedPhaseBound :
      (629 / 625 : Real) * Real.log 2 < (629 / 625 : Real) := by
    nlinarith
  have shiftedPhaseBelowHalfPi :
      (629 / 625 : Real) * Real.log 2 < Real.pi / 2 := by
    nlinarith [Real.pi_gt_three]
  have arctangentPositive : 0 < Real.arctan (625 / 629 : Real) :=
    Real.arctan_pos.mpr (by norm_num)
  have shiftedAnglePositive :
      0 < (629 / 625 : Real) * Real.log 2 +
        Real.arctan (625 / 629 : Real) :=
    add_pos shiftedPhasePositive arctangentPositive
  have shiftedAngleBelowPi :
      (629 / 625 : Real) * Real.log 2 +
        Real.arctan (625 / 629 : Real) < Real.pi := by
    linarith [Real.arctan_lt_pi_div_two (625 / 629 : Real)]
  have shiftedSinePositive :
      0 < Real.sin
        ((629 / 625 : Real) * Real.log 2 +
          Real.arctan (625 / 629 : Real)) :=
    Real.sin_pos_of_pos_of_lt_pi shiftedAnglePositive shiftedAngleBelowPi
  refine ⟨?_, rfl, rfl, ?_⟩
  · refine
      ⟨physical_bhvk_limit_cycle_retains_the_original_arctangent_shifted_sine_ratio.1,
        by change (1 : Real) < 2; norm_num, ?_, ?_, ?_⟩
    · norm_num [physicalBHvKLimitCycleForceReadout,
        physicalBHvKPairwiseCutoffObstructionReadout,
        physicalKSWReferencePDSLoopReadout]
    · change
        Real.sin
          ((629 / 625 : Real) * Real.log 2 +
            Real.arctan (625 / 629 : Real)) ≠ 0
      exact ne_of_gt shiftedSinePositive
    · rfl
  · intro accepted
    have shifted := accepted.2.2.2.2
    dsimp [physicalBHvKWrongShiftedSineRatioForceControl,
      physicalBHvKLimitCycleForceReadout,
      physicalBHvKPairwiseCutoffObstructionReadout,
      physicalKSWReferencePDSLoopReadout] at shifted
    linarith

theorem nuclear_renormalization_source_mutations_are_independently_falsifiable :
    ¬PhysicalKSWComplexPDSLoopAt physicalKSWErasedImaginaryLoopControl ∧
      ¬PhysicalKSWRunningContactsAndBetaFunctionsAt
          physicalKSWFrozenShiftedContactControl ∧
        ¬PhysicalKSWScaleIndependentResummedAmplitudeAt
            physicalKSWScaleDependentAmplitudeControl ∧
          ¬PhysicalKSWRunningContactsAndBetaFunctionsAt
              physicalKSWWrongCTwoBetaControl ∧
            ¬PhysicalKSWEffectiveRangeAndObservedSingletAt
                physicalKSWWrongEffectiveRangeSignControl ∧
              ¬PhysicalKSWBoundStatePoleIsNotAFiniteAmplitudeAt
                  physicalKSWBoundStatePoleDeclaredFiniteControl ∧
                ¬PhysicalKSWPerturbativePionLogCancellationAt
                    physicalKSWErasedPionCountertermControl ∧
                  ¬PhysicalBHvKPairwiseOnlyCutoffObstructionAt
                      physicalBHvKPairwiseResummationDeclaredCutoffIndependentControl ∧
                    ¬PhysicalBHvKLogPeriodicThreeBodyForceAt
                        physicalBHvKWrongSineRatioForceControl ∧
                      ¬PhysicalBHvKLogPeriodicThreeBodyForceAt
                          physicalBHvKLimitCyclePoleDeclaredFiniteControl ∧
                        ¬PhysicalBHvKOneDatumPhaseLockedPredictionAt
                            physicalBHvKMissingIndependentDatumControl ∧
                          ¬PhysicalBHvKOneDatumPhaseLockedPredictionAt
                              physicalBHvKAllEnergyAgreementOverclaimControl ∧
                            ¬PhysicalKSWBothContactOrdersRunAt
                                physicalKSWFrozenShiftedCTwoControl ∧
                              ¬PhysicalBHvKShiftedCutoffLimitCycleAt
                                physicalBHvKWrongShiftedSineRatioForceControl := by
  have piPositive : 0 < Real.pi := Real.pi_pos
  have piNonzero : Real.pi ≠ 0 := ne_of_gt piPositive
  have logPositive : 0 < Real.log (2 : Real) := Real.log_pos (by norm_num)
  constructor
  · intro accepted
    have loop := accepted.2.2.2.2.2.2.2.1
    change -(1 : Complex) =
      -(Complex.ofReal ((4 * Real.pi) / (4 * Real.pi)) *
        (Complex.ofReal (1 : Real) + Complex.I * Complex.ofReal (1 : Real))) at loop
    simp [piNonzero] at loop
  constructor
  · norm_num [PhysicalKSWRunningContactsAndBetaFunctionsAt,
      physicalKSWFrozenShiftedContactControl,
      physicalKSWRunningContactsReadout,
      physicalKSWReferencePDSLoopReadout, piNonzero]
  constructor
  · intro accepted
    rcases accepted with ⟨_, _, _, _, _, _, _, _, _, _, equality⟩
    change -(1 : Complex) / (2 + Complex.I) =
      -(2 : Complex) / (2 + Complex.I) at equality
    have denom : (2 : Complex) + Complex.I ≠ 0 := by
      intro zero
      have realPart := congrArg Complex.re zero
      norm_num at realPart
    field_simp at equality
    have realPart := congrArg Complex.re equality
    norm_num at realPart
  constructor
  · norm_num [PhysicalKSWRunningContactsAndBetaFunctionsAt,
      physicalKSWWrongCTwoBetaControl,
      physicalKSWRunningContactsReadout,
      physicalKSWReferencePDSLoopReadout, piNonzero]
  constructor
  · norm_num [PhysicalKSWEffectiveRangeAndObservedSingletAt,
      physicalKSWWrongEffectiveRangeSignControl,
      physicalKSWEffectiveRangeReadout,
      physicalKSWReferencePDSLoopReadout]
  constructor
  · simp [PhysicalKSWBoundStatePoleIsNotAFiniteAmplitudeAt,
      physicalKSWBoundStatePoleDeclaredFiniteControl,
      physicalKSWBoundStatePoleReadout,
      physicalKSWReferencePDSLoopReadout]
  constructor
  · norm_num [PhysicalKSWPerturbativePionLogCancellationAt,
      physicalKSWErasedPionCountertermControl,
      physicalKSWPionCountertermReadout,
      physicalKSWReferencePDSLoopReadout, logPositive]
  constructor
  · simp [PhysicalBHvKPairwiseOnlyCutoffObstructionAt,
      physicalBHvKPairwiseResummationDeclaredCutoffIndependentControl,
      physicalBHvKPairwiseCutoffObstructionReadout,
      physicalKSWReferencePDSLoopReadout]
  constructor
  · intro accepted
    rcases accepted with ⟨_, _, _, _, _, _, _, _, _, _, force, _, _⟩
    have shiftPositive : 0 < Real.arctan (625 / 629 : Real) :=
      Real.arctan_pos.mpr (by norm_num)
    have shiftBelowPi :
        Real.arctan (625 / 629 : Real) < Real.pi :=
      (Real.arctan_lt_pi_div_two _).trans
        (by linarith [Real.pi_pos])
    have sinePositive : 0 < Real.sin (Real.arctan (625 / 629 : Real)) :=
      Real.sin_pos_of_pos_of_lt_pi shiftPositive shiftBelowPi
    change (0 : Real) =
      -Real.sin (0 - Real.arctan (625 / 629 : Real)) /
        Real.sin (0 + Real.arctan (625 / 629 : Real)) at force
    rw [zero_sub, zero_add, Real.sin_neg] at force
    field_simp at force
    linarith
  constructor
  · simp [PhysicalBHvKLogPeriodicThreeBodyForceAt,
      physicalBHvKLimitCyclePoleDeclaredFiniteControl,
      physicalBHvKLimitCycleForceReadout,
      physicalBHvKPairwiseCutoffObstructionReadout,
      physicalKSWReferencePDSLoopReadout]
  constructor
  · simp [PhysicalBHvKOneDatumPhaseLockedPredictionAt,
      physicalBHvKMissingIndependentDatumControl,
      physicalBHvKPhaseLockedPredictionReadout,
      physicalBHvKPairwiseCutoffObstructionReadout,
      physicalKSWReferencePDSLoopReadout]
  constructor
  · simp [PhysicalBHvKOneDatumPhaseLockedPredictionAt,
      physicalBHvKAllEnergyAgreementOverclaimControl,
      physicalBHvKPhaseLockedPredictionReadout,
      physicalBHvKPairwiseCutoffObstructionReadout,
      physicalKSWReferencePDSLoopReadout]
  exact
    ⟨physical_ksw_c_two_runs_independently_at_both_pds_subtraction_scales.2.2.2,
      physical_bhvk_limit_cycle_running_holds_at_both_distinct_cutoffs.2.2.2⟩

theorem nuclear_renormalization_source_overclaims_remain_epistemically_unestablished :
    physicalNuclearRenormalizationPossibility.consideredPossibleAt
        .oneDatumControlsAllEnergiesWithoutCutoffCorrections
          .bedaqueHammerVanKolck1998 ∧
      ¬physicalNuclearRenormalizationEstablishment.establishedAt
          .oneDatumControlsAllEnergiesWithoutCutoffCorrections
            .bedaqueHammerVanKolck1998 ∧
        ¬physicalNuclearRenormalizationEstablishment.establishedAt
            .twoBodyDataAloneDetermineTheThreeBodyLimitCyclePhase
              .bedaqueHammerVanKolck1998 ∧
          ¬physicalNuclearRenormalizationEstablishment.establishedAt
              .theLimitCycleRunningLawIsFiniteAtEveryCutoff
                .bedaqueHammerVanKolck1998 ∧
            ¬physicalNuclearRenormalizationEstablishment.establishedAt
                .frozenContactCouplingGivesScaleIndependentPDSAmplitudes
                  .kaplanSavageWise1998 ∧
              ¬physicalNuclearRenormalizationEstablishment.establishedAt
                .perturbativePionTreatmentIsAnAllOrdersNonperturbativeProof
                  .kaplanSavageWise1998 := by
  simp [physicalNuclearRenormalizationPossibility,
    physicalNuclearRenormalizationEstablishment]

theorem
    nuclear_renormalization_sources_distinguish_pds_loops_contact_running_poles_and_three_body_limit_cycles :
    PhysicalKSWComplexPDSLoopAt physicalKSWReferencePDSLoopReadout ∧
      PhysicalKSWScaleIndependentResummedAmplitudeAt
          physicalKSWResummedAmplitudeReadout ∧
        PhysicalKSWRunningContactsAndBetaFunctionsAt
            physicalKSWRunningContactsReadout ∧
          PhysicalKSWBothContactOrdersRunAt
              physicalKSWRunningContactsReadout ∧
            PhysicalKSWEffectiveRangeAndObservedSingletAt
                physicalKSWEffectiveRangeReadout ∧
              PhysicalKSWBoundStatePoleIsNotAFiniteAmplitudeAt
                  physicalKSWBoundStatePoleReadout ∧
                PhysicalKSWPerturbativePionLogCancellationAt
                    physicalKSWPionCountertermReadout ∧
                  PhysicalBHvKPairwiseOnlyCutoffObstructionAt
                      physicalBHvKPairwiseCutoffObstructionReadout ∧
                    PhysicalBHvKLogPeriodicThreeBodyForceAt
                        physicalBHvKLimitCycleForceReadout ∧
                      PhysicalBHvKShiftedCutoffLimitCycleAt
                          physicalBHvKLimitCycleForceReadout ∧
                        PhysicalBHvKOneDatumPhaseLockedPredictionAt
                          physicalBHvKPhaseLockedPredictionReadout :=
  ⟨physical_ksw_pds_loop_retains_scale_and_imaginary_on_shell_momentum.1,
    physical_ksw_resummed_amplitude_is_equal_at_two_distinct_pds_scales.1,
    physical_ksw_running_contacts_have_the_original_exact_beta_functions.1,
    physical_ksw_c_two_runs_independently_at_both_pds_subtraction_scales.1,
    physical_ksw_effective_range_retains_the_measured_negative_singlet_length.1,
    physical_ksw_bound_state_pole_is_not_misread_as_a_finite_amplitude.1,
    physical_ksw_perturbative_pion_log_requires_a_cancelling_counterterm.1,
    physical_bhvk_finite_pairwise_diagrams_can_have_cutoff_sensitive_resummation.1,
    physical_bhvk_limit_cycle_retains_the_original_arctangent_shifted_sine_ratio.1,
    physical_bhvk_limit_cycle_running_holds_at_both_distinct_cutoffs.1,
    physical_bhvk_one_independent_datum_locks_only_the_low_energy_prediction.1⟩

end

end Countermodels

end RenormalizedPredictionContext

namespace ResummedSectorRenormalizedPredictionHandoff

variable
  {ResummationSystem : Type uResummationSystem}
  {Momentum : Type uMomentum}
  {ResummationRegime : Type uResummationRegime}
  {ResummedDescription : Type uResummedDescription}
  {LowEnergyTarget : Type uLowEnergyTarget}
  {System : Type uSystem} {Target : Type uTarget}
  {Effective : Type uEffective} {Scale : Type uScale}
  {Regime : Type uRegime} {Observable : Type uObservable}
  {Value : Type uValue} {Parameter : Type uParameter}

/--
Both exact child contexts retain their independent paper-local source
explanations. A third derivation separately establishes how the obtained
two-body input enters the selected renormalization calculation.
-/
def SourceSensitiveResummedRenormalizationHandoffAt
    (handoff :
      ResummedSectorRenormalizedPredictionHandoff
        ResummationSystem Momentum ResummationRegime ResummedDescription
          LowEnergyTarget System Target Effective Scale Regime Observable
            Value Parameter)
    (resummationContext :
      LargeScatteringLengthResummationContext
        ResummationSystem Momentum ResummationRegime ResummedDescription
          LowEnergyTarget)
    (predictionContext :
      RenormalizedPredictionContext
        System Target Effective Scale Regime Observable Value Parameter)
    {ResummationDerivation PredictionDerivation HandoffDerivation :
      Type uDerivation}
    (resummationSourceDerivation : ResummationDerivation)
    (resummationDerivationObtains : ResummationDerivation -> Prop)
    (predictionSourceDerivation : PredictionDerivation)
    (predictionDerivationObtains : PredictionDerivation -> Prop)
    (handoffSourceDerivation : HandoffDerivation)
    (handoffDerivationObtains : HandoffDerivation -> Prop) : Prop :=
  resummationContext.SelectedLargeScatteringLengthResummationSemanticsAt
      handoff.resummationModel ∧
    predictionContext.SelectedRenormalizedPredictionSemanticsAt
        handoff.predictionModel ∧
      handoff.SelectedResummedRenormalizationHandoffAt ∧
        (resummationContext
          |>.DirectSourceStructuralLargeLengthResummationExplanationAt
            handoff.resummationModel resummationSourceDerivation
              resummationDerivationObtains) ∧
          (predictionContext
            |>.DirectSourceStructuralRenormalizedPredictionExplanationAt
              handoff.predictionModel predictionSourceDerivation
                predictionDerivationObtains) ∧
            handoffDerivationObtains handoffSourceDerivation

/--
The actual two-body and scale-independent results coexist with all three
independent source derivations and exact selection of both child contexts.
-/
def SourceSensitiveResummationGroundedRenormalizedPredictionAt
    (handoff :
      ResummedSectorRenormalizedPredictionHandoff
        ResummationSystem Momentum ResummationRegime ResummedDescription
          LowEnergyTarget System Target Effective Scale Regime Observable
            Value Parameter)
    (resummationContext :
      LargeScatteringLengthResummationContext
        ResummationSystem Momentum ResummationRegime ResummedDescription
          LowEnergyTarget)
    (predictionContext :
      RenormalizedPredictionContext
        System Target Effective Scale Regime Observable Value Parameter)
    {ResummationDerivation PredictionDerivation HandoffDerivation :
      Type uDerivation}
    (resummationSourceDerivation : ResummationDerivation)
    (resummationDerivationObtains : ResummationDerivation -> Prop)
    (predictionSourceDerivation : PredictionDerivation)
    (predictionDerivationObtains : PredictionDerivation -> Prop)
    (handoffSourceDerivation : HandoffDerivation)
    (handoffDerivationObtains : HandoffDerivation -> Prop) : Prop :=
  handoff.NonvacuousResummationGroundedRenormalizedPredictionAt ∧
    handoff.SourceSensitiveResummedRenormalizationHandoffAt
      resummationContext predictionContext
        resummationSourceDerivation resummationDerivationObtains
          predictionSourceDerivation predictionDerivationObtains
            handoffSourceDerivation handoffDerivationObtains

/-- Independent child explanations do not replace the joining derivation. -/
theorem
    source_explanations_and_handoff_derivation_realize_source_sensitive_resummed_prediction_handoff
    (handoff :
      ResummedSectorRenormalizedPredictionHandoff
        ResummationSystem Momentum ResummationRegime ResummedDescription
          LowEnergyTarget System Target Effective Scale Regime Observable
            Value Parameter)
    (resummationContext :
      LargeScatteringLengthResummationContext
        ResummationSystem Momentum ResummationRegime ResummedDescription
          LowEnergyTarget)
    (predictionContext :
      RenormalizedPredictionContext
        System Target Effective Scale Regime Observable Value Parameter)
    {ResummationDerivation PredictionDerivation HandoffDerivation :
      Type uDerivation}
    (resummationSourceDerivation : ResummationDerivation)
    (resummationDerivationObtains : ResummationDerivation -> Prop)
    (predictionSourceDerivation : PredictionDerivation)
    (predictionDerivationObtains : PredictionDerivation -> Prop)
    (handoffSourceDerivation : HandoffDerivation)
    (handoffDerivationObtains : HandoffDerivation -> Prop)
    (resummationSelected :
      resummationContext.SelectedLargeScatteringLengthResummationSemanticsAt
        handoff.resummationModel)
    (predictionSelected :
      predictionContext.SelectedRenormalizedPredictionSemanticsAt
        handoff.predictionModel)
    (calculationHandoff : handoff.SelectedResummedRenormalizationHandoffAt)
    (resummationExplanation :
      resummationContext
        |>.DirectSourceStructuralLargeLengthResummationExplanationAt
          handoff.resummationModel resummationSourceDerivation
            resummationDerivationObtains)
    (predictionExplanation :
      predictionContext
        |>.DirectSourceStructuralRenormalizedPredictionExplanationAt
          handoff.predictionModel predictionSourceDerivation
            predictionDerivationObtains)
    (handoffSourceRealized :
      handoffDerivationObtains handoffSourceDerivation) :
    handoff.SourceSensitiveResummedRenormalizationHandoffAt
      resummationContext predictionContext
        resummationSourceDerivation resummationDerivationObtains
          predictionSourceDerivation predictionDerivationObtains
            handoffSourceDerivation handoffDerivationObtains :=
  ⟨resummationSelected, predictionSelected, calculationHandoff,
    resummationExplanation, predictionExplanation, handoffSourceRealized⟩

/-- Three independent source derivations preserve the ordinary EFT result. -/
theorem
    source_explanations_and_handoff_derivation_realize_source_sensitive_resummed_prediction_composition
    (handoff :
      ResummedSectorRenormalizedPredictionHandoff
        ResummationSystem Momentum ResummationRegime ResummedDescription
          LowEnergyTarget System Target Effective Scale Regime Observable
            Value Parameter)
    (resummationContext :
      LargeScatteringLengthResummationContext
        ResummationSystem Momentum ResummationRegime ResummedDescription
          LowEnergyTarget)
    (predictionContext :
      RenormalizedPredictionContext
        System Target Effective Scale Regime Observable Value Parameter)
    {ResummationDerivation PredictionDerivation HandoffDerivation :
      Type uDerivation}
    (resummationSourceDerivation : ResummationDerivation)
    (resummationDerivationObtains : ResummationDerivation -> Prop)
    (predictionSourceDerivation : PredictionDerivation)
    (predictionDerivationObtains : PredictionDerivation -> Prop)
    (handoffSourceDerivation : HandoffDerivation)
    (handoffDerivationObtains : HandoffDerivation -> Prop)
    (composed :
      handoff.NonvacuousResummationGroundedRenormalizedPredictionAt)
    (resummationSelected :
      resummationContext.SelectedLargeScatteringLengthResummationSemanticsAt
        handoff.resummationModel)
    (predictionSelected :
      predictionContext.SelectedRenormalizedPredictionSemanticsAt
        handoff.predictionModel)
    (resummationExplanation :
      resummationContext
        |>.DirectSourceStructuralLargeLengthResummationExplanationAt
          handoff.resummationModel resummationSourceDerivation
            resummationDerivationObtains)
    (predictionExplanation :
      predictionContext
        |>.DirectSourceStructuralRenormalizedPredictionExplanationAt
          handoff.predictionModel predictionSourceDerivation
            predictionDerivationObtains)
    (handoffSourceRealized :
      handoffDerivationObtains handoffSourceDerivation) :
    handoff.SourceSensitiveResummationGroundedRenormalizedPredictionAt
      resummationContext predictionContext
        resummationSourceDerivation resummationDerivationObtains
          predictionSourceDerivation predictionDerivationObtains
            handoffSourceDerivation handoffDerivationObtains :=
  ⟨composed,
    handoff
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_resummed_prediction_handoff
        resummationContext predictionContext
          resummationSourceDerivation resummationDerivationObtains
            predictionSourceDerivation predictionDerivationObtains
              handoffSourceDerivation handoffDerivationObtains
                resummationSelected predictionSelected composed.2.1
                  resummationExplanation predictionExplanation
                    handoffSourceRealized⟩

/-- Forgetting paper provenance leaves the ordinary nonvacuous result. -/
theorem source_sensitive_resummed_prediction_composition_entails_ordinary_composition
    (handoff :
      ResummedSectorRenormalizedPredictionHandoff
        ResummationSystem Momentum ResummationRegime ResummedDescription
          LowEnergyTarget System Target Effective Scale Regime Observable
            Value Parameter)
    (resummationContext :
      LargeScatteringLengthResummationContext
        ResummationSystem Momentum ResummationRegime ResummedDescription
          LowEnergyTarget)
    (predictionContext :
      RenormalizedPredictionContext
        System Target Effective Scale Regime Observable Value Parameter)
    {ResummationDerivation PredictionDerivation HandoffDerivation :
      Type uDerivation}
    {resummationSourceDerivation : ResummationDerivation}
    {resummationDerivationObtains : ResummationDerivation -> Prop}
    {predictionSourceDerivation : PredictionDerivation}
    {predictionDerivationObtains : PredictionDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (composed :
      handoff.SourceSensitiveResummationGroundedRenormalizedPredictionAt
        resummationContext predictionContext
          resummationSourceDerivation resummationDerivationObtains
            predictionSourceDerivation predictionDerivationObtains
              handoffSourceDerivation handoffDerivationObtains) :
    handoff.NonvacuousResummationGroundedRenormalizedPredictionAt :=
  composed.1

/-- The two-body child retains its own independent source derivation. -/
theorem source_sensitive_resummed_prediction_handoff_exposes_resummation_derivation
    (handoff :
      ResummedSectorRenormalizedPredictionHandoff
        ResummationSystem Momentum ResummationRegime ResummedDescription
          LowEnergyTarget System Target Effective Scale Regime Observable
            Value Parameter)
    (resummationContext :
      LargeScatteringLengthResummationContext
        ResummationSystem Momentum ResummationRegime ResummedDescription
          LowEnergyTarget)
    (predictionContext :
      RenormalizedPredictionContext
        System Target Effective Scale Regime Observable Value Parameter)
    {ResummationDerivation PredictionDerivation HandoffDerivation :
      Type uDerivation}
    {resummationSourceDerivation : ResummationDerivation}
    {resummationDerivationObtains : ResummationDerivation -> Prop}
    {predictionSourceDerivation : PredictionDerivation}
    {predictionDerivationObtains : PredictionDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourced :
      handoff.SourceSensitiveResummedRenormalizationHandoffAt
        resummationContext predictionContext
          resummationSourceDerivation resummationDerivationObtains
            predictionSourceDerivation predictionDerivationObtains
              handoffSourceDerivation handoffDerivationObtains) :
    resummationDerivationObtains resummationSourceDerivation :=
  resummationContext
    |>.source_structural_large_length_resummation_explanation_exposes_derivation
      handoff.resummationModel sourced.2.2.2.1

/-- The selected prediction independently retains its source derivation. -/
theorem source_sensitive_resummed_prediction_handoff_exposes_prediction_derivation
    (handoff :
      ResummedSectorRenormalizedPredictionHandoff
        ResummationSystem Momentum ResummationRegime ResummedDescription
          LowEnergyTarget System Target Effective Scale Regime Observable
            Value Parameter)
    (resummationContext :
      LargeScatteringLengthResummationContext
        ResummationSystem Momentum ResummationRegime ResummedDescription
          LowEnergyTarget)
    (predictionContext :
      RenormalizedPredictionContext
        System Target Effective Scale Regime Observable Value Parameter)
    {ResummationDerivation PredictionDerivation HandoffDerivation :
      Type uDerivation}
    {resummationSourceDerivation : ResummationDerivation}
    {resummationDerivationObtains : ResummationDerivation -> Prop}
    {predictionSourceDerivation : PredictionDerivation}
    {predictionDerivationObtains : PredictionDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourced :
      handoff.SourceSensitiveResummedRenormalizationHandoffAt
        resummationContext predictionContext
          resummationSourceDerivation resummationDerivationObtains
            predictionSourceDerivation predictionDerivationObtains
              handoffSourceDerivation handoffDerivationObtains) :
    predictionDerivationObtains predictionSourceDerivation :=
  predictionContext
    |>.source_structural_renormalized_prediction_explanation_exposes_derivation
      sourced.2.2.2.2.1

/-- Neither complete child derivation manufactures the joining argument. -/
theorem source_sensitive_resummed_prediction_handoff_exposes_handoff_derivation
    (handoff :
      ResummedSectorRenormalizedPredictionHandoff
        ResummationSystem Momentum ResummationRegime ResummedDescription
          LowEnergyTarget System Target Effective Scale Regime Observable
            Value Parameter)
    (resummationContext :
      LargeScatteringLengthResummationContext
        ResummationSystem Momentum ResummationRegime ResummedDescription
          LowEnergyTarget)
    (predictionContext :
      RenormalizedPredictionContext
        System Target Effective Scale Regime Observable Value Parameter)
    {ResummationDerivation PredictionDerivation HandoffDerivation :
      Type uDerivation}
    {resummationSourceDerivation : ResummationDerivation}
    {resummationDerivationObtains : ResummationDerivation -> Prop}
    {predictionSourceDerivation : PredictionDerivation}
    {predictionDerivationObtains : PredictionDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourced :
      handoff.SourceSensitiveResummedRenormalizationHandoffAt
        resummationContext predictionContext
          resummationSourceDerivation resummationDerivationObtains
            predictionSourceDerivation predictionDerivationObtains
              handoffSourceDerivation handoffDerivationObtains) :
    handoffDerivationObtains handoffSourceDerivation :=
  sourced.2.2.2.2.2

/--
The actual resummed two-body result, calculation handoff, and distinct
scale-independent prediction survive after forgetting all provenance.
-/
theorem
    source_sensitive_resummed_prediction_retains_two_body_and_scale_independent_results
    (handoff :
      ResummedSectorRenormalizedPredictionHandoff
        ResummationSystem Momentum ResummationRegime ResummedDescription
          LowEnergyTarget System Target Effective Scale Regime Observable
            Value Parameter)
    (resummationContext :
      LargeScatteringLengthResummationContext
        ResummationSystem Momentum ResummationRegime ResummedDescription
          LowEnergyTarget)
    (predictionContext :
      RenormalizedPredictionContext
        System Target Effective Scale Regime Observable Value Parameter)
    {ResummationDerivation PredictionDerivation HandoffDerivation :
      Type uDerivation}
    {resummationSourceDerivation : ResummationDerivation}
    {resummationDerivationObtains : ResummationDerivation -> Prop}
    {predictionSourceDerivation : PredictionDerivation}
    {predictionDerivationObtains : PredictionDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (composed :
      handoff.SourceSensitiveResummationGroundedRenormalizedPredictionAt
        resummationContext predictionContext
          resummationSourceDerivation resummationDerivationObtains
            predictionSourceDerivation predictionDerivationObtains
              handoffSourceDerivation handoffDerivationObtains) :
    handoff.resummationModel.NonvacuousLargeScatteringLengthResummationAt ∧
      handoff.SelectedResummedRenormalizationHandoffAt ∧
        handoff.predictionModel.NonvacuousRenormalizedPredictionAt :=
  ⟨composed.1.1, composed.1.2.1, composed.1.2.2⟩

end ResummedSectorRenormalizedPredictionHandoff

namespace ResummedSectorRenormalizedPredictionHandoff.Countermodels

def distinctTwoBodyResummationModel :
    LargeScatteringLengthResummationCalculationModel Bool Bool Bool Bool Bool
    where
  system := true
  momentum := false
  regime := true
  resummedDescription := true
  lowEnergyTarget := true
  validAt := fun _ _ => True
  largeTwoBodyScatteringLengthAt := fun _ _ => True
  allOrderTwoBodyResummationRequiredAt := fun _ _ _ _ => True
  resummedDescriptionObtainedAt := fun _ _ _ _ => True
  lowEnergyTargetRecoveredByAt := fun _ _ _ _ _ => True

/-- Exact independently selected context for the finite two-body child. -/
def distinctTwoBodyResummationContext :
    LargeScatteringLengthResummationContext Bool Bool Bool Bool Bool where
  selectedSystem := distinctTwoBodyResummationModel.system
  selectedMomentum := distinctTwoBodyResummationModel.momentum
  selectedRegime := distinctTwoBodyResummationModel.regime
  selectedResummedDescription :=
    distinctTwoBodyResummationModel.resummedDescription
  selectedLowEnergyTarget :=
    distinctTwoBodyResummationModel.lowEnergyTarget
  validity := { validAt := distinctTwoBodyResummationModel.validAt }
  largeTwoBodyScatteringLengthAt :=
    distinctTwoBodyResummationModel.largeTwoBodyScatteringLengthAt
  allOrderTwoBodyResummationRequiredAt :=
    distinctTwoBodyResummationModel.allOrderTwoBodyResummationRequiredAt
  resummedDescriptionObtainedAt :=
    distinctTwoBodyResummationModel.resummedDescriptionObtainedAt
  lowEnergyTargetRecoveredByAt :=
    distinctTwoBodyResummationModel.lowEnergyTargetRecoveredByAt

def distinctSystemHandoff :
    ResummedSectorRenormalizedPredictionHandoff Bool Bool Bool Bool Bool Bool
      Bool (Option Bool) Bool Bool Bool Bool Bool where
  resummationModel := distinctTwoBodyResummationModel
  predictionModel :=
    RenormalizedPredictionContext.Countermodels.directPredictionModel
  resummedSectorMatchesPredictionSystemAt :=
    fun source _ sourceRegime prediction predictionRegime _ =>
      source = true ∧ prediction = false ∧
        sourceRegime = true ∧ predictionRegime = false
  resummedInputSupportsRenormalizationAt :=
    fun description lowEnergy source _ sourceRegime prediction target
        predictionRegime _ =>
      description = true ∧ lowEnergy = true ∧ source = true ∧
        prediction = false ∧ target = false ∧
          sourceRegime = true ∧ predictionRegime = false

/--
A two-body subsystem and its leading amplitude need not equal the later
prediction system, selected regime, or renormalized physical target.
-/
theorem composed_resummation_and_prediction_keep_systems_regimes_and_targets_distinct :
    (distinctSystemHandoff
      |>.NonvacuousResummationGroundedRenormalizedPredictionAt) ∧
      distinctSystemHandoff.resummationModel.system ≠
          distinctSystemHandoff.predictionModel.system ∧
        distinctSystemHandoff.resummationModel.regime ≠
          distinctSystemHandoff.predictionModel.regime ∧
          distinctSystemHandoff.resummationModel.lowEnergyTarget ≠
            distinctSystemHandoff.predictionModel.target := by
  refine ⟨?_, by decide, by decide, by decide⟩
  apply
    distinctSystemHandoff
      |>.resummation_handoff_and_renormalized_prediction_realize_composition
        (by
          simp [LargeScatteringLengthResummationCalculationModel.NonvacuousLargeScatteringLengthResummationAt,
            LargeScatteringLengthResummationCalculationModel.LargeLengthSetup,
            distinctSystemHandoff, distinctTwoBodyResummationModel])
        (by
          simp [SelectedResummedRenormalizationHandoffAt,
            SelectedResummedPredictionSectorAt, distinctSystemHandoff,
            distinctTwoBodyResummationModel,
            RenormalizedPredictionContext.Countermodels.directPredictionModel,
            RenormalizedPredictionContext.Countermodels.directPredictionContext,
            RenormalizedPredictionContext.calculationModel])
  exact
    RenormalizedPredictionContext.Countermodels.direct_prediction_model_realizes_nonvacuous_renormalized_prediction

def systemIdentifyingHandoff :
    ResummedSectorRenormalizedPredictionHandoff Bool Bool Bool Bool Bool Bool
      Bool (Option Bool) Bool Bool Bool Bool Bool :=
  { distinctSystemHandoff with
      resummedInputSupportsRenormalizationAt :=
        fun _ _ source _ _ prediction _ _ _ => source = prediction }

/--
A completed pair of routes and an aligned subsystem do not imply the missing
paper-local handoff; identifying a two-body input with the later prediction
system makes that handoff false.
-/
theorem completed_resummation_and_prediction_do_not_supply_calculation_handoff :
    (systemIdentifyingHandoff.resummationModel
      |>.NonvacuousLargeScatteringLengthResummationAt) ∧
      (systemIdentifyingHandoff.predictionModel
          |>.NonvacuousRenormalizedPredictionAt) ∧
        systemIdentifyingHandoff.SelectedResummedPredictionSectorAt ∧
          ¬(systemIdentifyingHandoff
            |>.NonvacuousResummationGroundedRenormalizedPredictionAt) := by
  have prediction :=
    RenormalizedPredictionContext.Countermodels.direct_prediction_model_realizes_nonvacuous_renormalized_prediction
  constructor
  · simp [LargeScatteringLengthResummationCalculationModel.NonvacuousLargeScatteringLengthResummationAt,
      LargeScatteringLengthResummationCalculationModel.LargeLengthSetup,
      systemIdentifyingHandoff, distinctSystemHandoff,
      distinctTwoBodyResummationModel]
  refine ⟨prediction, ?_, ?_⟩
  · simp [SelectedResummedPredictionSectorAt, systemIdentifyingHandoff,
      distinctSystemHandoff, distinctTwoBodyResummationModel,
      RenormalizedPredictionContext.Countermodels.directPredictionModel,
      RenormalizedPredictionContext.Countermodels.directPredictionContext,
      RenormalizedPredictionContext.calculationModel]
  · intro composed
    have handoff := composed.2.1.2
    simp [systemIdentifyingHandoff, distinctSystemHandoff,
      distinctTwoBodyResummationModel,
      RenormalizedPredictionContext.Countermodels.directPredictionModel,
      RenormalizedPredictionContext.Countermodels.directPredictionContext,
      RenormalizedPredictionContext.calculationModel] at handoff

/-- Both finite children possess realized, independently selected sources. -/
def availableResummedPredictionChildDerivationObtains : Unit -> Prop :=
  fun _ => True

inductive MissingResummedPredictionHandoffDerivation where
  | absent

/-- The additional paper-local joining derivation is deliberately absent. -/
def missingResummedPredictionHandoffDerivationObtains :
    MissingResummedPredictionHandoffDerivation -> Prop :=
  fun _ => False

/--
An inhabited ordinary composition, distinct two-body/prediction systems,
distinct selected regimes, distinct physical targets, and both independently
realized source explanations do not produce a missing joining derivation.
-/
theorem
    completed_resummed_prediction_and_child_sources_without_handoff_derivation_have_no_source_sensitive_composition :
    distinctSystemHandoff.NonvacuousResummationGroundedRenormalizedPredictionAt ∧
      distinctSystemHandoff.resummationModel.system ≠
          distinctSystemHandoff.predictionModel.system ∧
        distinctSystemHandoff.resummationModel.regime ≠
            distinctSystemHandoff.predictionModel.regime ∧
          distinctSystemHandoff.resummationModel.lowEnergyTarget ≠
              distinctSystemHandoff.predictionModel.target ∧
            (distinctTwoBodyResummationContext
              |>.DirectSourceStructuralLargeLengthResummationExplanationAt
                distinctTwoBodyResummationModel ()
                  availableResummedPredictionChildDerivationObtains) ∧
              (RenormalizedPredictionContext.Countermodels.directPredictionContext
                |>.DirectSourceStructuralRenormalizedPredictionExplanationAt
                  RenormalizedPredictionContext.Countermodels.directPredictionModel
                    () availableResummedPredictionChildDerivationObtains) ∧
                ¬(distinctSystemHandoff
                  |>.SourceSensitiveResummationGroundedRenormalizedPredictionAt
                    distinctTwoBodyResummationContext
                    RenormalizedPredictionContext.Countermodels.directPredictionContext
                    () availableResummedPredictionChildDerivationObtains
                    () availableResummedPredictionChildDerivationObtains
                    .absent
                      missingResummedPredictionHandoffDerivationObtains) := by
  have ordinary :=
    composed_resummation_and_prediction_keep_systems_regimes_and_targets_distinct
  have resummationRoute :
      distinctTwoBodyResummationContext
        |>.SelectedLargeLengthResummationRouteApplicableAt
          distinctTwoBodyResummationModel := by
    refine ⟨⟨rfl, ⟨trivial, trivial⟩⟩, ?_, ?_, ?_⟩
    · intro _
      exact trivial
    · intro _ _
      exact trivial
    · intro _
      exact trivial
  have prediction :=
    RenormalizedPredictionContext.Countermodels.direct_prediction_model_realizes_nonvacuous_renormalized_prediction
  have predictionRoute :
      RenormalizedPredictionContext.Countermodels.directPredictionContext
        |>.RenormalizationRouteApplicableAt
          RenormalizedPredictionContext.Countermodels.directPredictionModel := by
    refine
      ⟨rfl, ⟨prediction.1, prediction.2.1, prediction.2.2.1,
        prediction.2.2.2.1⟩, prediction.2.2.2.2.1,
        prediction.2.2.2.2.2.1, ?_, ?_,
        prediction.2.2.2.2.2.2.1⟩
    · intro _
      exact prediction.2.2.2.2.2.2.2.1
    · intro _
      exact prediction.2.2.2.2.2.2.2.2.1
  have resummationExplanation :=
    distinctTwoBodyResummationContext
      |>.source_derivation_and_selected_applicable_route_realize_source_structural_large_length_resummation_explanation
        distinctTwoBodyResummationModel ()
          availableResummedPredictionChildDerivationObtains trivial
            resummationRoute
  have predictionExplanation :=
    RenormalizedPredictionContext.Countermodels.directPredictionContext
      |>.source_derivation_and_applicable_route_realize_source_structural_renormalized_prediction_explanation
        () availableResummedPredictionChildDerivationObtains trivial
          predictionRoute
  refine
    ⟨ordinary.1, ordinary.2.1, ordinary.2.2.1, ordinary.2.2.2,
      resummationExplanation, predictionExplanation, ?_⟩
  intro sourced
  exact
    distinctSystemHandoff
      |>.source_sensitive_resummed_prediction_handoff_exposes_handoff_derivation
        distinctTwoBodyResummationContext
          RenormalizedPredictionContext.Countermodels.directPredictionContext
            sourced.2

open RenormalizedPredictionContext.Countermodels

inductive PhysicalTwoBodyResummationSystem where
  | pionlessTwoNucleonPair
  | shortRangeTwoBosonPair
deriving DecidableEq, Repr

inductive PhysicalTwoBodyResummationMomentum where
  | pdsExternalNucleonMomentum
  | dressedBosonRelativeMomentum
deriving DecidableEq, Repr

inductive PhysicalTwoBodyResummationRegime where
  | pionlessPdsBubbleResummation
  | largeLengthBosonDimerResummation
deriving DecidableEq, Repr

inductive PhysicalTwoBodyResummedDescription where
  | pdsDressedTwoNucleonContactAmplitude
  | dressedTwoBosonPropagator
deriving DecidableEq, Repr

inductive PhysicalTwoBodyLowEnergyTarget where
  | pionlessTwoNucleonAmplitude
  | leadingBosonDimerAmplitude
deriving DecidableEq, Repr

def physicalPdsTwoBodyResummationModel :
    LargeScatteringLengthResummationCalculationModel
      PhysicalTwoBodyResummationSystem PhysicalTwoBodyResummationMomentum
      PhysicalTwoBodyResummationRegime PhysicalTwoBodyResummedDescription
      PhysicalTwoBodyLowEnergyTarget where
  system := .pionlessTwoNucleonPair
  momentum := .pdsExternalNucleonMomentum
  regime := .pionlessPdsBubbleResummation
  resummedDescription := .pdsDressedTwoNucleonContactAmplitude
  lowEnergyTarget := .pionlessTwoNucleonAmplitude
  validAt := fun data regime =>
    match data.1, data.2, regime with
    | .pionlessTwoNucleonPair, .pdsExternalNucleonMomentum,
        .pionlessPdsBubbleResummation => True
    | .shortRangeTwoBosonPair, .dressedBosonRelativeMomentum,
        .largeLengthBosonDimerResummation => True
    | _, _, _ => False
  largeTwoBodyScatteringLengthAt := fun system regime =>
    match system, regime with
    | .pionlessTwoNucleonPair, .pionlessPdsBubbleResummation => True
    | .shortRangeTwoBosonPair, .largeLengthBosonDimerResummation => True
    | _, _ => False
  allOrderTwoBodyResummationRequiredAt :=
    fun description system momentum regime =>
      match description, system, momentum, regime with
      | .pdsDressedTwoNucleonContactAmplitude,
          .pionlessTwoNucleonPair, .pdsExternalNucleonMomentum,
          .pionlessPdsBubbleResummation => True
      | .dressedTwoBosonPropagator,
          .shortRangeTwoBosonPair, .dressedBosonRelativeMomentum,
          .largeLengthBosonDimerResummation => True
      | _, _, _, _ => False
  resummedDescriptionObtainedAt :=
    fun description system momentum regime =>
      match description, system, momentum, regime with
      | .pdsDressedTwoNucleonContactAmplitude,
          .pionlessTwoNucleonPair, .pdsExternalNucleonMomentum,
          .pionlessPdsBubbleResummation => True
      | .dressedTwoBosonPropagator,
          .shortRangeTwoBosonPair, .dressedBosonRelativeMomentum,
          .largeLengthBosonDimerResummation => True
      | _, _, _, _ => False
  lowEnergyTargetRecoveredByAt :=
    fun target description system momentum regime =>
      match target, description, system, momentum, regime with
      | .pionlessTwoNucleonAmplitude,
          .pdsDressedTwoNucleonContactAmplitude,
          .pionlessTwoNucleonPair, .pdsExternalNucleonMomentum,
          .pionlessPdsBubbleResummation => True
      | .leadingBosonDimerAmplitude, .dressedTwoBosonPropagator,
          .shortRangeTwoBosonPair, .dressedBosonRelativeMomentum,
          .largeLengthBosonDimerResummation => True
      | _, _, _, _, _ => False

def physicalDressedTwoBosonResummationControlModel :
    LargeScatteringLengthResummationCalculationModel
      PhysicalTwoBodyResummationSystem PhysicalTwoBodyResummationMomentum
      PhysicalTwoBodyResummationRegime PhysicalTwoBodyResummedDescription
      PhysicalTwoBodyLowEnergyTarget :=
  { physicalPdsTwoBodyResummationModel with
    system := .shortRangeTwoBosonPair
    momentum := .dressedBosonRelativeMomentum
    regime := .largeLengthBosonDimerResummation
    resummedDescription := .dressedTwoBosonPropagator
    lowEnergyTarget := .leadingBosonDimerAmplitude }

def physicalPdsSubsystemRenormalizationHandoff :
    ResummedSectorRenormalizedPredictionHandoff
      PhysicalTwoBodyResummationSystem PhysicalTwoBodyResummationMomentum
      PhysicalTwoBodyResummationRegime PhysicalTwoBodyResummedDescription
      PhysicalTwoBodyLowEnergyTarget PhysicalRenormalizationSystem
      PhysicalRenormalizationTarget PhysicalRenormalizationEffectiveDescription
      PhysicalRenormalizationScale PhysicalRenormalizationRegime
      PhysicalRenormalizationObservable PhysicalRenormalizationValue
      PhysicalRenormalizationParameter where
  resummationModel := physicalPdsTwoBodyResummationModel
  predictionModel := physicalPdsNuclearRenormalizationModel
  resummedSectorMatchesPredictionSystemAt :=
    fun source momentum sourceRegime prediction predictionRegime sector =>
      match source, momentum, sourceRegime, prediction, predictionRegime with
      | .pionlessTwoNucleonPair, .pdsExternalNucleonMomentum,
          .pionlessPdsBubbleResummation,
          .pionInclusiveTwoNucleonScattering,
          .pionInclusiveLowMomentum =>
          sector .twoNucleonSingletAmplitude ∧
            sector .twoNucleonTripletAmplitude
      | .shortRangeTwoBosonPair, .dressedBosonRelativeMomentum,
          .largeLengthBosonDimerResummation,
          .threeBosonParticleDimerScattering,
          .largeScatteringLengthThreeBodyLowEnergy =>
          sector .particleDimerScatteringAmplitude
      | _, _, _, _, _ => False
  resummedInputSupportsRenormalizationAt :=
    fun description target source momentum sourceRegime prediction
        predictionTarget predictionRegime sector =>
      match description, target, source, momentum, sourceRegime,
          prediction, predictionTarget, predictionRegime with
      | .pdsDressedTwoNucleonContactAmplitude,
          .pionlessTwoNucleonAmplitude,
          .pionlessTwoNucleonPair, .pdsExternalNucleonMomentum,
          .pionlessPdsBubbleResummation,
          .pionInclusiveTwoNucleonScattering,
          .twoNucleonOnShellAmplitude,
          .pionInclusiveLowMomentum =>
          sector .twoNucleonSingletAmplitude ∧
            sector .twoNucleonTripletAmplitude
      | .dressedTwoBosonPropagator,
          .leadingBosonDimerAmplitude,
          .shortRangeTwoBosonPair, .dressedBosonRelativeMomentum,
          .largeLengthBosonDimerResummation,
          .threeBosonParticleDimerScattering,
          .threeBosonOnShellAmplitude,
          .largeScatteringLengthThreeBodyLowEnergy =>
          sector .particleDimerScatteringAmplitude
      | _, _, _, _, _, _, _, _ => False

def physicalThreeBosonSubsystemRenormalizationControlHandoff :
    ResummedSectorRenormalizedPredictionHandoff
      PhysicalTwoBodyResummationSystem PhysicalTwoBodyResummationMomentum
      PhysicalTwoBodyResummationRegime PhysicalTwoBodyResummedDescription
      PhysicalTwoBodyLowEnergyTarget PhysicalRenormalizationSystem
      PhysicalRenormalizationTarget PhysicalRenormalizationEffectiveDescription
      PhysicalRenormalizationScale PhysicalRenormalizationRegime
      PhysicalRenormalizationObservable PhysicalRenormalizationValue
      PhysicalRenormalizationParameter :=
  { physicalPdsSubsystemRenormalizationHandoff with
    resummationModel := physicalDressedTwoBosonResummationControlModel
    predictionModel := physicalThreeBosonRenormalizationControlModel }

def physicalThreeBosonWithoutSubsystemHandoff :
    ResummedSectorRenormalizedPredictionHandoff
      PhysicalTwoBodyResummationSystem PhysicalTwoBodyResummationMomentum
      PhysicalTwoBodyResummationRegime PhysicalTwoBodyResummedDescription
      PhysicalTwoBodyLowEnergyTarget PhysicalRenormalizationSystem
      PhysicalRenormalizationTarget PhysicalRenormalizationEffectiveDescription
      PhysicalRenormalizationScale PhysicalRenormalizationRegime
      PhysicalRenormalizationObservable PhysicalRenormalizationValue
      PhysicalRenormalizationParameter :=
  { physicalThreeBosonSubsystemRenormalizationControlHandoff with
    resummedInputSupportsRenormalizationAt :=
      fun description target source momentum sourceRegime prediction
          predictionTarget predictionRegime sector =>
        match description, target, source, momentum, sourceRegime,
            prediction, predictionTarget, predictionRegime with
        | .pdsDressedTwoNucleonContactAmplitude,
            .pionlessTwoNucleonAmplitude,
            .pionlessTwoNucleonPair, .pdsExternalNucleonMomentum,
            .pionlessPdsBubbleResummation,
            .pionInclusiveTwoNucleonScattering,
            .twoNucleonOnShellAmplitude,
            .pionInclusiveLowMomentum =>
            sector .twoNucleonSingletAmplitude
        | _, _, _, _, _, _, _, _ => False }

theorem
    renormalized_eft_distinguishes_two_body_subsystems_three_body_targets_and_missing_handoffs :
    physicalPdsSubsystemRenormalizationHandoff.resummationModel.system ≠
        physicalThreeBosonSubsystemRenormalizationControlHandoff.resummationModel.system ∧
      physicalPdsSubsystemRenormalizationHandoff.resummationModel.momentum ≠
          physicalThreeBosonSubsystemRenormalizationControlHandoff.resummationModel.momentum ∧
        physicalPdsSubsystemRenormalizationHandoff.resummationModel.regime ≠
            physicalThreeBosonSubsystemRenormalizationControlHandoff.resummationModel.regime ∧
          physicalPdsSubsystemRenormalizationHandoff.resummationModel.resummedDescription ≠
              physicalThreeBosonSubsystemRenormalizationControlHandoff.resummationModel.resummedDescription ∧
            physicalPdsSubsystemRenormalizationHandoff.resummationModel.lowEnergyTarget ≠
                physicalThreeBosonSubsystemRenormalizationControlHandoff.resummationModel.lowEnergyTarget ∧
              physicalPdsSubsystemRenormalizationHandoff.predictionModel.system ≠
                  physicalThreeBosonSubsystemRenormalizationControlHandoff.predictionModel.system ∧
                physicalThreeBosonSubsystemRenormalizationControlHandoff.resummationModel.system =
                    .shortRangeTwoBosonPair ∧
                  physicalThreeBosonSubsystemRenormalizationControlHandoff.predictionModel.system =
                      .threeBosonParticleDimerScattering ∧
                    physicalPdsSubsystemRenormalizationHandoff.SelectedResummedRenormalizationHandoffAt ∧
                      physicalThreeBosonSubsystemRenormalizationControlHandoff.SelectedResummedRenormalizationHandoffAt ∧
                        physicalThreeBosonWithoutSubsystemHandoff.SelectedResummedPredictionSectorAt ∧
                          ¬physicalThreeBosonWithoutSubsystemHandoff.SelectedResummedRenormalizationHandoffAt ∧
                            ¬physicalThreeBosonWithoutSubsystemHandoff.NonvacuousResummationGroundedRenormalizedPredictionAt ∧
                              physicalPdsSubsystemRenormalizationHandoff.NonvacuousResummationGroundedRenormalizedPredictionAt ∧
                                physicalThreeBosonSubsystemRenormalizationControlHandoff.NonvacuousResummationGroundedRenormalizedPredictionAt := by
  obtain ⟨_distinctSystems, _distinctTargets, _distinctRegimes,
      _distinctScaleFamilies, _distinctEffectiveDescriptions,
      _runningPdsCoupling, _runningThreeBodyCounterterm,
      _singlet, _triplet, _pdsExcludesDimer,
      _dimer, _threeBodyExcludesSinglet,
      _missingRunningCalculation, _noMissingRunningPrediction,
      _frozenCalculation, _noFrozenRunning, _noFrozenPrediction,
      _noTargetPrediction, _noTargetResult,
      _noCutoffMatching, _noCutoffResult,
      pdsEstablished, threeBodyEstablished⟩ :=
    renormalized_predictions_distinguish_pds_channels_three_body_cutoffs_running_and_matching
  have pdsResummation :
      physicalPdsTwoBodyResummationModel.NonvacuousLargeScatteringLengthResummationAt := by
    simp [LargeScatteringLengthResummationCalculationModel.NonvacuousLargeScatteringLengthResummationAt,
      LargeScatteringLengthResummationCalculationModel.LargeLengthSetup,
      physicalPdsTwoBodyResummationModel]
  have twoBosonResummation :
      physicalDressedTwoBosonResummationControlModel.NonvacuousLargeScatteringLengthResummationAt := by
    simp [LargeScatteringLengthResummationCalculationModel.NonvacuousLargeScatteringLengthResummationAt,
      LargeScatteringLengthResummationCalculationModel.LargeLengthSetup,
      physicalDressedTwoBosonResummationControlModel,
      physicalPdsTwoBodyResummationModel]
  have pdsHandoff :
      physicalPdsSubsystemRenormalizationHandoff.SelectedResummedRenormalizationHandoffAt := by
    simp [SelectedResummedRenormalizationHandoffAt,
      SelectedResummedPredictionSectorAt,
      physicalPdsSubsystemRenormalizationHandoff,
      physicalPdsTwoBodyResummationModel,
      physicalPdsNuclearRenormalizationModel,
      physicalPdsNuclearRenormalizationContext,
      RenormalizedPredictionContext.calculationModel]
  have threeBodyHandoff :
      physicalThreeBosonSubsystemRenormalizationControlHandoff.SelectedResummedRenormalizationHandoffAt := by
    simp [SelectedResummedRenormalizationHandoffAt,
      SelectedResummedPredictionSectorAt,
      physicalThreeBosonSubsystemRenormalizationControlHandoff,
      physicalPdsSubsystemRenormalizationHandoff,
      physicalDressedTwoBosonResummationControlModel,
      physicalPdsTwoBodyResummationModel,
      physicalThreeBosonRenormalizationControlModel,
      physicalThreeBosonRenormalizationControlContext,
      physicalPdsNuclearRenormalizationContext,
      RenormalizedPredictionContext.calculationModel]
  have missingHandoff :
      ¬physicalThreeBosonWithoutSubsystemHandoff.SelectedResummedRenormalizationHandoffAt := by
    intro handoff
    have support := handoff.2
    simp [physicalThreeBosonWithoutSubsystemHandoff,
      physicalThreeBosonSubsystemRenormalizationControlHandoff,
      physicalPdsSubsystemRenormalizationHandoff,
      physicalDressedTwoBosonResummationControlModel,
      physicalPdsTwoBodyResummationModel,
      physicalThreeBosonRenormalizationControlModel,
      physicalThreeBosonRenormalizationControlContext,
      physicalPdsNuclearRenormalizationContext,
      RenormalizedPredictionContext.calculationModel] at support
  have pdsComposed :=
    physicalPdsSubsystemRenormalizationHandoff
      |>.resummation_handoff_and_renormalized_prediction_realize_composition
        pdsResummation pdsHandoff pdsEstablished.2.1
  have threeBodyComposed :=
    physicalThreeBosonSubsystemRenormalizationControlHandoff
      |>.resummation_handoff_and_renormalized_prediction_realize_composition
        twoBosonResummation threeBodyHandoff threeBodyEstablished.2.1
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, rfl, rfl, pdsHandoff, threeBodyHandoff, ?_,
    missingHandoff, ?_, pdsComposed, threeBodyComposed⟩
  · simp [SelectedResummedPredictionSectorAt,
      physicalThreeBosonWithoutSubsystemHandoff,
      physicalThreeBosonSubsystemRenormalizationControlHandoff,
      physicalPdsSubsystemRenormalizationHandoff,
      physicalDressedTwoBosonResummationControlModel,
      physicalPdsTwoBodyResummationModel,
      physicalThreeBosonRenormalizationControlModel,
      physicalThreeBosonRenormalizationControlContext,
      physicalPdsNuclearRenormalizationContext,
      RenormalizedPredictionContext.calculationModel]
  · intro composed
    exact missingHandoff composed.2.1

end ResummedSectorRenormalizedPredictionHandoff.Countermodels

end PhysicsLogic.Framework
