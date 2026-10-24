import PhysicsLogic.Philosophy.Representation

/-!
# Scale Matching and Renormalization

Scale-dependent parameters and scale-dependent physical predictions are
different notions.  Comparisons across scales may also require an explicit
reexpression of observables and their values; equality of raw symbols is not
the physical matching criterion. Exact infinitesimal generators and integrated
finite scale flows are also distinct unless paper-local conditions and a
bridge connect them. A specified flow with topology in two distinct sectors
is a third, narrower claim and does not by itself establish either prediction
matching or integrated evolution.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.RenormalizationGroup

open PhysicsLogic.Philosophy.Representation

universe u v w x y z p

structure ScaleMatchingContext
    (Target : Type u) (Effective : Type v) (Scale : Type w)
    (Regime : Type x) (Observable : Type y) (Value : Type z)
    (Parameter : Type p) where
  effectiveAt : Scale → Effective
  parameterAt : Scale → Parameter
  observableIn : Observable → Regime → Prop
  targetPredicts : Target → Observable → Value → Prop
  effectivePredicts : Effective → Observable → Value → Prop

def ScaleMatchingContext.MatchedAt
    {Target : Type u} {Effective : Type v} {Scale : Type w}
    {Regime : Type x} {Observable : Type y} {Value : Type z}
    {Parameter : Type p}
    (context :
      ScaleMatchingContext
        Target Effective Scale Regime Observable Value Parameter)
    (target : Target) (scale : Scale) (regime : Regime)
    (sector : ObservableSector Observable) : Prop :=
  ∀ observable,
    sector observable →
      context.observableIn observable regime →
        ∀ value,
          context.effectivePredicts
              (context.effectiveAt scale) observable value ↔
            context.targetPredicts target observable value

/--
Extensional prediction agreement across scales. This low-level law may hold
when the selected sector has no prediction or when there is only one scale;
`NonvacuousScaleIndependentPredictionsAt` adds a witnessed comparison.
-/
def ScaleMatchingContext.PredictionsAgreeAcrossScalesAt
    {Target : Type u} {Effective : Type v} {Scale : Type w}
    {Regime : Type x} {Observable : Type y} {Value : Type z}
    {Parameter : Type p}
    (context :
      ScaleMatchingContext
        Target Effective Scale Regime Observable Value Parameter)
    (regime : Regime) (sector : ObservableSector Observable) : Prop :=
  ∀ leftScale rightScale observable,
    sector observable →
      context.observableIn observable regime →
        ∀ value,
          context.effectivePredicts
              (context.effectiveAt leftScale) observable value ↔
            context.effectivePredicts
              (context.effectiveAt rightScale) observable value

/-- The target makes at least one prediction in the selected sector. -/
def ScaleMatchingContext.TargetPredictionActiveAt
    {Target : Type u} {Effective : Type v} {Scale : Type w}
    {Regime : Type x} {Observable : Type y} {Value : Type z}
    {Parameter : Type p}
    (context :
      ScaleMatchingContext
        Target Effective Scale Regime Observable Value Parameter)
    (target : Target) (regime : Regime)
    (sector : ObservableSector Observable) : Prop :=
  ∃ observable value,
    sector observable ∧
      context.observableIn observable regime ∧
        context.targetPredicts target observable value

/-- Two distinct scales share one effective prediction in the sector. -/
def ScaleMatchingContext.ActiveScaleComparisonAt
    {Target : Type u} {Effective : Type v} {Scale : Type w}
    {Regime : Type x} {Observable : Type y} {Value : Type z}
    {Parameter : Type p}
    (context :
      ScaleMatchingContext
        Target Effective Scale Regime Observable Value Parameter)
    (regime : Regime) (sector : ObservableSector Observable) : Prop :=
  ∃ leftScale rightScale observable value,
    leftScale ≠ rightScale ∧
      sector observable ∧
        context.observableIn observable regime ∧
          context.effectivePredicts
              (context.effectiveAt leftScale) observable value ∧
            context.effectivePredicts
              (context.effectiveAt rightScale) observable value

/-- Cross-scale agreement with a concrete prediction at two distinct scales. -/
def ScaleMatchingContext.NonvacuousScaleIndependentPredictionsAt
    {Target : Type u} {Effective : Type v} {Scale : Type w}
    {Regime : Type x} {Observable : Type y} {Value : Type z}
    {Parameter : Type p}
    (context :
      ScaleMatchingContext
        Target Effective Scale Regime Observable Value Parameter)
    (regime : Regime) (sector : ObservableSector Observable) : Prop :=
  context.ActiveScaleComparisonAt regime sector ∧
    context.PredictionsAgreeAcrossScalesAt regime sector

/-- Variation of the selected parameter coordinates, not a beta equation or
an assertion that the physical theory is away from an RG fixed point.
Scale-dependent changes of units can change this proposition while leaving
all predictions unchanged. The choice of parameter coordinates is therefore
part of its interpretation. -/
def ScaleMatchingContext.ParametersRun
    {Target : Type u} {Effective : Type v} {Scale : Type w}
    {Regime : Type x} {Observable : Type y} {Value : Type z}
    {Parameter : Type p}
    (context :
      ScaleMatchingContext
        Target Effective Scale Regime Observable Value Parameter) : Prop :=
  ∃ leftScale rightScale,
    context.parameterAt leftScale ≠ context.parameterAt rightScale

theorem matching_at_every_scale_implies_prediction_agreement_across_scales
    {Target : Type u} {Effective : Type v} {Scale : Type w}
    {Regime : Type x} {Observable : Type y} {Value : Type z}
    {Parameter : Type p}
    (context :
      ScaleMatchingContext
        Target Effective Scale Regime Observable Value Parameter)
    (target : Target) (regime : Regime)
    (sector : ObservableSector Observable)
    (matched : ∀ scale, context.MatchedAt target scale regime sector) :
    context.PredictionsAgreeAcrossScalesAt regime sector := by
  intro leftScale rightScale observable inSector observableIn value
  exact
    (matched leftScale observable inSector observableIn value).trans
      (matched rightScale observable inSector observableIn value).symm

theorem all_scale_matching_and_active_target_establish_nonvacuous_scale_independent_predictions
    {Target : Type u} {Effective : Type v} {Scale : Type w}
    {Regime : Type x} {Observable : Type y} {Value : Type z}
    {Parameter : Type p}
    (context :
      ScaleMatchingContext
        Target Effective Scale Regime Observable Value Parameter)
    (target : Target) (regime : Regime)
    (sector : ObservableSector Observable)
    (distinctScales : ∃ leftScale rightScale : Scale, leftScale ≠ rightScale)
    (targetActive : context.TargetPredictionActiveAt target regime sector)
    (matched : ∀ scale, context.MatchedAt target scale regime sector) :
    context.NonvacuousScaleIndependentPredictionsAt regime sector := by
  obtain ⟨leftScale, rightScale, distinct⟩ := distinctScales
  obtain ⟨observable, value, inSector, observableIn, targetPrediction⟩ :=
    targetActive
  have leftPrediction :=
    (matched leftScale observable inSector observableIn value).2
      targetPrediction
  have rightPrediction :=
    (matched rightScale observable inSector observableIn value).2
      targetPrediction
  exact
    ⟨⟨leftScale, rightScale, observable, value, distinct, inSector,
        observableIn, leftPrediction, rightPrediction⟩,
      matching_at_every_scale_implies_prediction_agreement_across_scales
        context target regime sector matched⟩

theorem nonvacuous_scale_independent_predictions_exhibit_common_prediction
    {Target : Type u} {Effective : Type v} {Scale : Type w}
    {Regime : Type x} {Observable : Type y} {Value : Type z}
    {Parameter : Type p}
    (context :
      ScaleMatchingContext
        Target Effective Scale Regime Observable Value Parameter)
    (regime : Regime) (sector : ObservableSector Observable)
    (independent :
      context.NonvacuousScaleIndependentPredictionsAt regime sector) :
    context.ActiveScaleComparisonAt regime sector :=
  independent.1

/--
Prediction matching when the effective description, observable, and value
all depend on the comparison scale.  The target description remains the
reference against which each reexpressed prediction is compared.
-/
structure ReexpressedScaleMatchingContext
    (Target : Type u) (Effective : Type v) (Scale : Type w)
    (Regime : Type x) (Observable : Type y) (Value : Type z) where
  effectiveAt : Scale → Target → Effective
  reexpressObservable : Scale → Observable → Observable
  reexpressValue : Scale → Value → Value
  observableIn : Observable → Regime → Prop
  targetPredicts : Target → Observable → Value → Prop
  effectivePredicts : Effective → Observable → Value → Prop

def ReexpressedScaleMatchingContext.MatchedAt
    {Target : Type u} {Effective : Type v} {Scale : Type w}
    {Regime : Type x} {Observable : Type y} {Value : Type z}
    (context :
      ReexpressedScaleMatchingContext
        Target Effective Scale Regime Observable Value)
    (target : Target) (scale : Scale) (regime : Regime)
    (sector : ObservableSector Observable) : Prop :=
  ∀ observable,
    sector observable →
      context.observableIn observable regime →
        ∀ value,
          context.effectivePredicts
              (context.effectiveAt scale target)
              (context.reexpressObservable scale observable)
              (context.reexpressValue scale value) ↔
            context.targetPredicts target observable value

def ReexpressedScaleMatchingContext.PredictionsAgreeAcrossScalesAt
    {Target : Type u} {Effective : Type v} {Scale : Type w}
    {Regime : Type x} {Observable : Type y} {Value : Type z}
    (context :
      ReexpressedScaleMatchingContext
        Target Effective Scale Regime Observable Value)
    (target : Target) (leftScale rightScale : Scale) (regime : Regime)
    (sector : ObservableSector Observable) : Prop :=
  ∀ observable,
    sector observable →
      context.observableIn observable regime →
        ∀ value,
          context.effectivePredicts
              (context.effectiveAt leftScale target)
              (context.reexpressObservable leftScale observable)
              (context.reexpressValue leftScale value) ↔
            context.effectivePredicts
              (context.effectiveAt rightScale target)
              (context.reexpressObservable rightScale observable)
              (context.reexpressValue rightScale value)

/-- Agreement for every pair of scales, possibly over an empty prediction. -/
def ReexpressedScaleMatchingContext.PredictionAgreementAtEveryScale
    {Target : Type u} {Effective : Type v} {Scale : Type w}
    {Regime : Type x} {Observable : Type y} {Value : Type z}
    (context :
      ReexpressedScaleMatchingContext
        Target Effective Scale Regime Observable Value)
    (target : Target) (regime : Regime)
    (sector : ObservableSector Observable) : Prop :=
  ∀ leftScale rightScale,
    context.PredictionsAgreeAcrossScalesAt
      target leftScale rightScale regime sector

/-- The target makes at least one prediction in the selected sector. -/
def ReexpressedScaleMatchingContext.TargetPredictionActiveAt
    {Target : Type u} {Effective : Type v} {Scale : Type w}
    {Regime : Type x} {Observable : Type y} {Value : Type z}
    (context :
      ReexpressedScaleMatchingContext
        Target Effective Scale Regime Observable Value)
    (target : Target) (regime : Regime)
    (sector : ObservableSector Observable) : Prop :=
  ∃ observable value,
    sector observable ∧
      context.observableIn observable regime ∧
        context.targetPredicts target observable value

/--
Two distinct scales share one prediction after their scale-dependent
observable and value reexpressions.
-/
def ReexpressedScaleMatchingContext.ActiveScaleComparisonAt
    {Target : Type u} {Effective : Type v} {Scale : Type w}
    {Regime : Type x} {Observable : Type y} {Value : Type z}
    (context :
      ReexpressedScaleMatchingContext
        Target Effective Scale Regime Observable Value)
    (target : Target) (regime : Regime)
    (sector : ObservableSector Observable) : Prop :=
  ∃ leftScale rightScale observable value,
    leftScale ≠ rightScale ∧
      sector observable ∧
        context.observableIn observable regime ∧
          context.effectivePredicts
              (context.effectiveAt leftScale target)
              (context.reexpressObservable leftScale observable)
              (context.reexpressValue leftScale value) ∧
            context.effectivePredicts
              (context.effectiveAt rightScale target)
              (context.reexpressObservable rightScale observable)
              (context.reexpressValue rightScale value)

/-- Reexpressed all-scale agreement with a witnessed distinct-scale test. -/
def ReexpressedScaleMatchingContext.NonvacuousScaleIndependentPredictionsAt
    {Target : Type u} {Effective : Type v} {Scale : Type w}
    {Regime : Type x} {Observable : Type y} {Value : Type z}
    (context :
      ReexpressedScaleMatchingContext
        Target Effective Scale Regime Observable Value)
    (target : Target) (regime : Regime)
    (sector : ObservableSector Observable) : Prop :=
  context.ActiveScaleComparisonAt target regime sector ∧
    context.PredictionAgreementAtEveryScale target regime sector

theorem reexpressed_matching_at_two_scales_implies_physical_agreement
    {Target : Type u} {Effective : Type v} {Scale : Type w}
    {Regime : Type x} {Observable : Type y} {Value : Type z}
    (context :
      ReexpressedScaleMatchingContext
        Target Effective Scale Regime Observable Value)
    (target : Target) (leftScale rightScale : Scale) (regime : Regime)
    (sector : ObservableSector Observable)
    (leftMatched : context.MatchedAt target leftScale regime sector)
    (rightMatched : context.MatchedAt target rightScale regime sector) :
    context.PredictionsAgreeAcrossScalesAt
      target leftScale rightScale regime sector := by
  intro observable inSector observableIn value
  exact
    (leftMatched observable inSector observableIn value).trans
      (rightMatched observable inSector observableIn value).symm

theorem reexpressed_matching_at_every_scale_implies_prediction_agreement
    {Target : Type u} {Effective : Type v} {Scale : Type w}
    {Regime : Type x} {Observable : Type y} {Value : Type z}
    (context :
      ReexpressedScaleMatchingContext
        Target Effective Scale Regime Observable Value)
    (target : Target) (regime : Regime)
    (sector : ObservableSector Observable)
    (matched : ∀ scale, context.MatchedAt target scale regime sector) :
    context.PredictionAgreementAtEveryScale target regime sector := by
  intro leftScale rightScale
  exact
    reexpressed_matching_at_two_scales_implies_physical_agreement
      context target leftScale rightScale regime sector
        (matched leftScale) (matched rightScale)

theorem reexpressed_all_scale_matching_and_active_target_establish_nonvacuous_scale_independent_predictions
    {Target : Type u} {Effective : Type v} {Scale : Type w}
    {Regime : Type x} {Observable : Type y} {Value : Type z}
    (context :
      ReexpressedScaleMatchingContext
        Target Effective Scale Regime Observable Value)
    (target : Target) (regime : Regime)
    (sector : ObservableSector Observable)
    (distinctScales : ∃ leftScale rightScale : Scale, leftScale ≠ rightScale)
    (targetActive : context.TargetPredictionActiveAt target regime sector)
    (matched : ∀ scale, context.MatchedAt target scale regime sector) :
    context.NonvacuousScaleIndependentPredictionsAt
      target regime sector := by
  obtain ⟨leftScale, rightScale, distinct⟩ := distinctScales
  obtain ⟨observable, value, inSector, observableIn, targetPrediction⟩ :=
    targetActive
  have leftPrediction :=
    (matched leftScale observable inSector observableIn value).2
      targetPrediction
  have rightPrediction :=
    (matched rightScale observable inSector observableIn value).2
      targetPrediction
  exact
    ⟨⟨leftScale, rightScale, observable, value, distinct, inSector,
        observableIn, leftPrediction, rightPrediction⟩,
      reexpressed_matching_at_every_scale_implies_prediction_agreement
        context target regime sector matched⟩

/-- Ordinary matching is the identity-reexpression special case. -/
def ScaleMatchingContext.toReexpressedScaleMatchingContext
    {Target : Type u} {Effective : Type v} {Scale : Type w}
    {Regime : Type x} {Observable : Type y} {Value : Type z}
    {Parameter : Type p}
    (context :
      ScaleMatchingContext
        Target Effective Scale Regime Observable Value Parameter) :
    ReexpressedScaleMatchingContext
      Target Effective Scale Regime Observable Value where
  effectiveAt := fun scale _target => context.effectiveAt scale
  reexpressObservable := fun _scale observable => observable
  reexpressValue := fun _scale value => value
  observableIn := context.observableIn
  targetPredicts := context.targetPredicts
  effectivePredicts := context.effectivePredicts

theorem identity_reexpression_preserves_matching
    {Target : Type u} {Effective : Type v} {Scale : Type w}
    {Regime : Type x} {Observable : Type y} {Value : Type z}
    {Parameter : Type p}
    (context :
      ScaleMatchingContext
        Target Effective Scale Regime Observable Value Parameter)
    (target : Target) (scale : Scale) (regime : Regime)
    (sector : ObservableSector Observable) :
    context.toReexpressedScaleMatchingContext.MatchedAt
        target scale regime sector ↔
      context.MatchedAt target scale regime sector :=
  Iff.rfl

/-!
## Nonvacuous two-sector flow topology

Some scale arguments establish a flow directly, without comparing predictions
across scales and without integrating an infinitesimal generator.  The common
content is then the topology of one specified flow in two genuinely distinct
sectors: regularity in both sectors, directed flow in one, and an unstable
separator in the other.  The proposition below states exactly that content.
-/

/-- Neutral relations needed to compare one flow in two physical sectors. -/
structure TwoSectorFlowTopologyContext
    (Scale : Type u) (Variable : Type v) (Flow : Type w)
    (Sector : Type x) (Separator : Type y) (Regime : Type z) where
  flowSpecifiedAt : Variable -> Flow -> Scale -> Regime -> Prop
  flowContinuousAt : Flow -> Sector -> Regime -> Prop
  flowMonotoneAt : Flow -> Variable -> Sector -> Regime -> Prop
  directedFlowAt : Flow -> Variable -> Sector -> Regime -> Prop
  unstableSeparatorAt : Flow -> Separator -> Sector -> Regime -> Prop

namespace TwoSectorFlowTopologyContext

def RegularFlowAt
    {Scale : Type u} {Variable : Type v} {Flow : Type w}
    {Sector : Type x} {Separator : Type y} {Regime : Type z}
    (context :
      TwoSectorFlowTopologyContext
        Scale Variable Flow Sector Separator Regime)
    (flow : Flow) (scalingVariable : Variable) (sector : Sector)
    (regime : Regime) : Prop :=
  context.flowContinuousAt flow sector regime /\
    context.flowMonotoneAt flow scalingVariable sector regime

/--
The endpoint is nonvacuous in its sector structure: the directed-flow sector
and unstable-separator sector must be different values, not two labels for the
same selected object.
-/
def NonvacuousTwoSectorFlowTopologyAt
    {Scale : Type u} {Variable : Type v} {Flow : Type w}
    {Sector : Type x} {Separator : Type y} {Regime : Type z}
    (context :
      TwoSectorFlowTopologyContext
        Scale Variable Flow Sector Separator Regime)
    (scale : Scale) (scalingVariable : Variable) (flow : Flow)
    (directedSector separatorSector : Sector) (separator : Separator)
    (regime : Regime) : Prop :=
  directedSector ≠ separatorSector /\
    context.flowSpecifiedAt scalingVariable flow scale regime /\
      context.RegularFlowAt flow scalingVariable directedSector regime /\
        context.RegularFlowAt flow scalingVariable separatorSector regime /\
          context.directedFlowAt flow scalingVariable directedSector regime /\
            context.unstableSeparatorAt
              flow separator separatorSector regime

theorem distinct_regular_sectors_with_direction_and_separator_establish_topology
    {Scale : Type u} {Variable : Type v} {Flow : Type w}
    {Sector : Type x} {Separator : Type y} {Regime : Type z}
    (context :
      TwoSectorFlowTopologyContext
        Scale Variable Flow Sector Separator Regime)
    (scale : Scale) (scalingVariable : Variable) (flow : Flow)
    (directedSector separatorSector : Sector) (separator : Separator)
    (regime : Regime)
    (distinct : directedSector ≠ separatorSector)
    (specified : context.flowSpecifiedAt scalingVariable flow scale regime)
    (directedRegular :
      context.RegularFlowAt flow scalingVariable directedSector regime)
    (separatorRegular :
      context.RegularFlowAt flow scalingVariable separatorSector regime)
    (directed :
      context.directedFlowAt flow scalingVariable directedSector regime)
    (unstable :
      context.unstableSeparatorAt flow separator separatorSector regime) :
    context.NonvacuousTwoSectorFlowTopologyAt
      scale scalingVariable flow directedSector separatorSector separator regime :=
  ⟨distinct, specified, directedRegular, separatorRegular, directed, unstable⟩

theorem nonvacuous_topology_exposes_distinct_sectors
    {Scale : Type u} {Variable : Type v} {Flow : Type w}
    {Sector : Type x} {Separator : Type y} {Regime : Type z}
    (context :
      TwoSectorFlowTopologyContext
        Scale Variable Flow Sector Separator Regime)
    (scale : Scale) (scalingVariable : Variable) (flow : Flow)
    (directedSector separatorSector : Sector) (separator : Separator)
    (regime : Regime)
    (topology :
      context.NonvacuousTwoSectorFlowTopologyAt
        scale scalingVariable flow directedSector separatorSector separator regime) :
    directedSector ≠ separatorSector :=
  topology.1

end TwoSectorFlowTopologyContext

/-!
## Infinitesimal generators and integrated scale flow

An exact infinitesimal scale generator and a solution integrated across a
finite scale range are different semantic claims.  The conditions that make
integration possible remain paper-specific: boundary data, regulator limits,
existence results, or another construction may play that role.  They enter the
shared bridge as an explicit proposition rather than being hidden in the
meaning of an exact generator.
-/

structure ScaleFlowIntegrationContext
    (Family : Type u) (Generator : Type v) where
  exactInfinitesimalGeneratorFor : Generator → Family → Prop
  integratedScaleFlowFor : Generator → Family → Prop

def ScaleFlowIntegrationContext.ExactInfinitesimalGeneratorAt
    {Family : Type u} {Generator : Type v}
    (context : ScaleFlowIntegrationContext Family Generator)
    (generator : Generator) (family : Family) : Prop :=
  context.exactInfinitesimalGeneratorFor generator family

def ScaleFlowIntegrationContext.IntegratedScaleFlowAt
    {Family : Type u} {Generator : Type v}
    (context : ScaleFlowIntegrationContext Family Generator)
    (generator : Generator) (family : Family) : Prop :=
  context.integratedScaleFlowFor generator family

/--
The conditions are an explicit paper-local proposition.  This prevents the
shared paradigm from pretending that every exact generator comes with the
same boundary data or existence theorem.
-/
def ScaleFlowIntegrationContext.IntegrationBridgeAt
    {Family : Type u} {Generator : Type v}
    (context : ScaleFlowIntegrationContext Family Generator)
    (conditions : Prop) (generator : Generator) (family : Family) : Prop :=
  context.ExactInfinitesimalGeneratorAt generator family →
    conditions →
      context.IntegratedScaleFlowAt generator family

def ScaleFlowIntegrationContext.ScaleFlowIntegrationRouteAt
    {Family : Type u} {Generator : Type v}
    (context : ScaleFlowIntegrationContext Family Generator)
    (conditions : Prop) (generator : Generator) (family : Family) : Prop :=
  context.ExactInfinitesimalGeneratorAt generator family ∧
    conditions ∧
      context.IntegrationBridgeAt conditions generator family

def ScaleFlowIntegrationContext.EstablishedIntegratedScaleFlowAt
    {Family : Type u} {Generator : Type v}
    (context : ScaleFlowIntegrationContext Family Generator)
    (conditions : Prop) (generator : Generator) (family : Family) : Prop :=
  context.ScaleFlowIntegrationRouteAt conditions generator family ∧
      context.IntegratedScaleFlowAt generator family

theorem exact_generator_conditions_and_bridge_establish_integrated_scale_flow
    {Family : Type u} {Generator : Type v}
    (context : ScaleFlowIntegrationContext Family Generator)
    (conditions : Prop) (generator : Generator) (family : Family)
    (exactGenerator :
      context.ExactInfinitesimalGeneratorAt generator family)
    (conditionsHold : conditions)
    (bridge : context.IntegrationBridgeAt conditions generator family) :
    context.EstablishedIntegratedScaleFlowAt
      conditions generator family :=
  ⟨⟨exactGenerator, conditionsHold, bridge⟩,
    bridge exactGenerator conditionsHold⟩

namespace Countermodels

inductive TestScale where
  | infrared
  | ultraviolet
deriving DecidableEq

inductive TestEffectiveDescription where
  | infraredTheory
  | ultravioletTheory
deriving DecidableEq

inductive TestRunningParameter where
  | infraredCoupling
  | ultravioletCoupling
deriving DecidableEq

inductive TestObservable where
  | protectedAmplitude
  | excludedAmplitude
deriving DecidableEq

inductive TestPredictionValue where
  | physicalValue
  | alternativeValue
deriving DecidableEq

def effectiveDescriptionAt : TestScale → TestEffectiveDescription
  | .infrared => .infraredTheory
  | .ultraviolet => .ultravioletTheory

def runningParameterAt : TestScale → TestRunningParameter
  | .infrared => .infraredCoupling
  | .ultraviolet => .ultravioletCoupling

def selectedPhysicalPrediction
    (observable : TestObservable) (value : TestPredictionValue) : Prop :=
  observable = .protectedAmplitude /\ value = .physicalValue

def runningButInvariant :
    ScaleMatchingContext
      Unit TestEffectiveDescription TestScale Unit TestObservable
        TestPredictionValue TestRunningParameter where
  effectiveAt := effectiveDescriptionAt
  parameterAt := runningParameterAt
  observableIn := fun observable _ =>
    observable = .protectedAmplitude
  targetPredicts := fun _ observable value =>
    selectedPhysicalPrediction observable value
  effectivePredicts := fun _ observable value =>
    selectedPhysicalPrediction observable value

theorem running_context_distinguishes_scales_couplings_and_predictions :
    runningButInvariant.effectiveAt .infrared = .infraredTheory /\
      runningButInvariant.effectiveAt .ultraviolet = .ultravioletTheory /\
        runningButInvariant.parameterAt .infrared = .infraredCoupling /\
          runningButInvariant.parameterAt .ultraviolet = .ultravioletCoupling /\
            runningButInvariant.targetPredicts
                () .protectedAmplitude .physicalValue /\
              Not (runningButInvariant.targetPredicts
                () .protectedAmplitude .alternativeValue) /\
                Not (runningButInvariant.observableIn
                  .excludedAmplitude ()) := by
  simp [runningButInvariant, effectiveDescriptionAt, runningParameterAt,
    selectedPhysicalPrediction]

theorem parameters_run :
    runningButInvariant.ParametersRun := by
  exact ⟨.infrared, .ultraviolet, by intro equality; cases equality⟩

theorem predictions_are_scale_independent :
    runningButInvariant.NonvacuousScaleIndependentPredictionsAt
      () (fun _ => True) := by
  refine
    ⟨⟨.infrared, .ultraviolet, .protectedAmplitude, .physicalValue,
      ?_, trivial, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ?_⟩
  · intro equality
    cases equality
  · intro leftScale rightScale observable inSector observableIn value
    rfl

theorem running_parameters_do_not_imply_running_predictions :
    runningButInvariant.ParametersRun ∧
      runningButInvariant.NonvacuousScaleIndependentPredictionsAt
        () (fun _ => True) :=
  ⟨parameters_run, predictions_are_scale_independent⟩

inductive ReexpressionTarget where
  | selected
  | control
deriving DecidableEq

inductive ReexpressionScale where
  | infrared
  | ultraviolet
deriving DecidableEq

inductive ReexpressionDescription where
  | infrared
  | ultraviolet
  | control
deriving DecidableEq

inductive ReexpressionRegime where
  | selected
  | control
deriving DecidableEq

inductive ReexpressionObservable where
  | first
  | second
  | control
deriving DecidableEq

inductive ReexpressionValue where
  | first
  | second
  | control
deriving DecidableEq

def selectedReexpressionSector
    (observable : ReexpressionObservable) : Prop :=
  observable = .first ∨ observable = .second

def controlReexpressionSector
    (observable : ReexpressionObservable) : Prop :=
  observable = .control

def reexpressedRunningButInvariant :
    ReexpressedScaleMatchingContext ReexpressionTarget
      ReexpressionDescription ReexpressionScale ReexpressionRegime
        ReexpressionObservable ReexpressionValue where
  effectiveAt
    | .infrared, .selected => .infrared
    | .ultraviolet, .selected => .ultraviolet
    | _, .control => .control
  reexpressObservable
    | .infrared, observable => observable
    | .ultraviolet, .first => .second
    | .ultraviolet, .second => .first
    | .ultraviolet, .control => .control
  reexpressValue := fun _scale value => value
  observableIn
    | .first, .selected => True
    | .second, .selected => True
    | .control, .control => True
    | _, _ => False
  targetPredicts
    | .selected, .first, .first => True
    | .selected, .second, .second => True
    | .control, .control, .control => True
    | _, _, _ => False
  effectivePredicts
    | .infrared, .first, .first => True
    | .infrared, .second, .second => True
    | .ultraviolet, .second, .first => True
    | .ultraviolet, .first, .second => True
    | .control, .control, .control => True
    | _, _, _ => False

theorem reexpressed_predictions_match_at_every_scale :
    ∀ scale,
      reexpressedRunningButInvariant.MatchedAt
        .selected scale .selected selectedReexpressionSector := by
  intro scale observable _inSector _observableIn value
  cases scale <;> cases observable <;> cases value <;>
    simp [reexpressedRunningButInvariant]

theorem reexpressed_predictions_are_scale_independent :
    reexpressedRunningButInvariant.NonvacuousScaleIndependentPredictionsAt
      .selected .selected selectedReexpressionSector :=
  reexpressed_all_scale_matching_and_active_target_establish_nonvacuous_scale_independent_predictions
    reexpressedRunningButInvariant .selected .selected
      selectedReexpressionSector
      ⟨.infrared, .ultraviolet, by intro equality; cases equality⟩
      ⟨.first, .first, Or.inl rfl, trivial, trivial⟩
      reexpressed_predictions_match_at_every_scale

theorem raw_symbols_need_not_have_scale_independent_predictions :
    reexpressedRunningButInvariant.effectivePredicts
        (reexpressedRunningButInvariant.effectiveAt
          .infrared .selected) .first .first ∧
      ¬reexpressedRunningButInvariant.effectivePredicts
        (reexpressedRunningButInvariant.effectiveAt
          .ultraviolet .selected) .first .first := by
  simp [reexpressedRunningButInvariant]

theorem reexpressed_scale_independence_does_not_imply_raw_symbol_agreement :
    reexpressedRunningButInvariant.NonvacuousScaleIndependentPredictionsAt
        .selected .selected selectedReexpressionSector ∧
      reexpressedRunningButInvariant.effectivePredicts
        (reexpressedRunningButInvariant.effectiveAt
          .infrared .selected) .first .first ∧
      ¬reexpressedRunningButInvariant.effectivePredicts
        (reexpressedRunningButInvariant.effectiveAt
          .ultraviolet .selected) .first .first :=
  ⟨reexpressed_predictions_are_scale_independent,
    raw_symbols_need_not_have_scale_independent_predictions⟩

theorem reexpression_roles_distinguish_targets_scales_observables_values_and_controls :
    reexpressedRunningButInvariant.effectiveAt
        .infrared .selected = .infrared ∧
      reexpressedRunningButInvariant.effectiveAt
          .ultraviolet .selected = .ultraviolet ∧
        reexpressedRunningButInvariant.reexpressObservable
            .ultraviolet .first = .second ∧
          ¬reexpressedRunningButInvariant.observableIn
              .control .selected ∧
            reexpressedRunningButInvariant.NonvacuousScaleIndependentPredictionsAt
              .control .control controlReexpressionSector := by
  refine ⟨rfl, rfl, rfl, id, ?_⟩
  apply
    reexpressed_all_scale_matching_and_active_target_establish_nonvacuous_scale_independent_predictions
      reexpressedRunningButInvariant .control .control
        controlReexpressionSector
        ⟨.infrared, .ultraviolet, by decide⟩
        ⟨.control, .control, rfl, trivial, trivial⟩
  intro scale observable inSector observableIn value
  cases scale <;> cases observable <;> cases value <;>
    simp_all [reexpressedRunningButInvariant, controlReexpressionSector]

def predictionlessAgreement :
    ScaleMatchingContext
      Unit TestEffectiveDescription TestScale Unit TestObservable
        TestPredictionValue TestRunningParameter where
  effectiveAt := effectiveDescriptionAt
  parameterAt := runningParameterAt
  observableIn := fun observable _ =>
    observable = .protectedAmplitude
  targetPredicts := fun _ observable value =>
    observable = .excludedAmplitude /\
      value = .alternativeValue
  effectivePredicts := fun _ observable value =>
    observable = .excludedAmplitude /\
      value = .alternativeValue

theorem excluded_prediction_does_not_activate_selected_scale_sector :
    predictionlessAgreement.targetPredicts
        () .excludedAmplitude .alternativeValue /\
      Not (predictionlessAgreement.TargetPredictionActiveAt
        () () (fun _ => True)) := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  rintro ⟨observable, value, _inSector, inRegime, prediction⟩
  exact TestObservable.noConfusion (inRegime.symm.trans prediction.1)

theorem predictionless_cross_scale_agreement_is_not_nonvacuous_scale_independence :
    predictionlessAgreement.PredictionsAgreeAcrossScalesAt
        () (fun _ => True) ∧
      ¬predictionlessAgreement.NonvacuousScaleIndependentPredictionsAt
        () (fun _ => True) := by
  constructor
  · intro leftScale rightScale observable inSector observableIn value
    rfl
  · rintro ⟨⟨leftScale, rightScale, observable, value, distinct,
        inSector, observableIn, leftPrediction, rightPrediction⟩,
      agreement⟩
    exact TestObservable.noConfusion
      (observableIn.symm.trans leftPrediction.1)

def singleScaleAgreement :
    ScaleMatchingContext
      Unit TestEffectiveDescription Unit Unit TestObservable
        TestPredictionValue TestRunningParameter where
  effectiveAt := fun _ => .infraredTheory
  parameterAt := fun _ => .infraredCoupling
  observableIn := fun observable _ =>
    observable = .protectedAmplitude
  targetPredicts := fun _ observable value =>
    selectedPhysicalPrediction observable value
  effectivePredicts := fun _ observable value =>
    selectedPhysicalPrediction observable value

theorem single_scale_has_prediction_but_no_second_comparison :
    singleScaleAgreement.TargetPredictionActiveAt
        () () (fun _ => True) /\
      Not (singleScaleAgreement.ActiveScaleComparisonAt
        () (fun _ => True)) := by
  refine ⟨⟨.protectedAmplitude, .physicalValue,
    trivial, rfl, ⟨rfl, rfl⟩⟩, ?_⟩
  rintro ⟨leftScale, rightScale, observable, value, distinct,
    _inSector, _observableIn, _leftPrediction, _rightPrediction⟩
  exact distinct (Subsingleton.elim leftScale rightScale)

theorem single_scale_agreement_is_not_nonvacuous_scale_independence :
    singleScaleAgreement.PredictionsAgreeAcrossScalesAt
        () (fun _ => True) ∧
      ¬singleScaleAgreement.NonvacuousScaleIndependentPredictionsAt
        () (fun _ => True) := by
  constructor
  · intro leftScale rightScale observable inSector observableIn value
    rfl
  · rintro ⟨⟨leftScale, rightScale, observable, value, distinct,
        inSector, observableIn, leftPrediction, rightPrediction⟩,
      agreement⟩
    exact distinct (Subsingleton.elim leftScale rightScale)

inductive IntegrationFamily where
  | selected
  | control
deriving DecidableEq

inductive IntegrationGenerator where
  | selected
  | control
deriving DecidableEq

def exactGeneratorWithoutIntegratedFlow :
    ScaleFlowIntegrationContext IntegrationFamily IntegrationGenerator where
  exactInfinitesimalGeneratorFor
    | .selected, .selected => True
    | .control, .control => True
    | _, _ => False
  integratedScaleFlowFor
    | .control, .control => True
    | _, _ => False

theorem exact_generator_and_conditions_do_not_supply_integrated_scale_flow :
    exactGeneratorWithoutIntegratedFlow.ExactInfinitesimalGeneratorAt
        .selected .selected ∧
      True ∧
        ¬exactGeneratorWithoutIntegratedFlow.IntegratedScaleFlowAt
            .selected .selected ∧
          ¬exactGeneratorWithoutIntegratedFlow.IntegrationBridgeAt
            True .selected .selected := by
  simp [exactGeneratorWithoutIntegratedFlow,
    ScaleFlowIntegrationContext.ExactInfinitesimalGeneratorAt,
    ScaleFlowIntegrationContext.IntegratedScaleFlowAt,
    ScaleFlowIntegrationContext.IntegrationBridgeAt]

theorem vacuous_integration_bridge_does_not_establish_integrated_scale_flow :
    exactGeneratorWithoutIntegratedFlow.ExactInfinitesimalGeneratorAt
        .selected .selected ∧
      exactGeneratorWithoutIntegratedFlow.IntegrationBridgeAt
          False .selected .selected ∧
        ¬exactGeneratorWithoutIntegratedFlow.EstablishedIntegratedScaleFlowAt
          False .selected .selected := by
  simp [exactGeneratorWithoutIntegratedFlow,
    ScaleFlowIntegrationContext.ExactInfinitesimalGeneratorAt,
    ScaleFlowIntegrationContext.IntegratedScaleFlowAt,
    ScaleFlowIntegrationContext.IntegrationBridgeAt,
    ScaleFlowIntegrationContext.ScaleFlowIntegrationRouteAt,
    ScaleFlowIntegrationContext.EstablishedIntegratedScaleFlowAt]

def integratedFlowWithoutExactGenerator :
    ScaleFlowIntegrationContext IntegrationFamily IntegrationGenerator where
  exactInfinitesimalGeneratorFor
    | .control, .control => True
    | _, _ => False
  integratedScaleFlowFor
    | .selected, .selected => True
    | .control, .control => True
    | _, _ => False

theorem integrated_scale_flow_does_not_reconstruct_infinitesimal_generator :
    integratedFlowWithoutExactGenerator.IntegratedScaleFlowAt
        .selected .selected ∧
      ¬integratedFlowWithoutExactGenerator.ExactInfinitesimalGeneratorAt
        .selected .selected := by
  simp [integratedFlowWithoutExactGenerator,
    ScaleFlowIntegrationContext.ExactInfinitesimalGeneratorAt,
    ScaleFlowIntegrationContext.IntegratedScaleFlowAt]

theorem scale_flow_integration_distinguishes_generators_families_and_control_flows :
    exactGeneratorWithoutIntegratedFlow.ExactInfinitesimalGeneratorAt
        .selected .selected ∧
      ¬exactGeneratorWithoutIntegratedFlow.IntegratedScaleFlowAt
          .selected .selected ∧
        exactGeneratorWithoutIntegratedFlow.ExactInfinitesimalGeneratorAt
            .control .control ∧
          exactGeneratorWithoutIntegratedFlow.IntegratedScaleFlowAt
              .control .control ∧
            ¬integratedFlowWithoutExactGenerator.ExactInfinitesimalGeneratorAt
                .selected .selected ∧
              integratedFlowWithoutExactGenerator.ExactInfinitesimalGeneratorAt
                  .control .control ∧
                integratedFlowWithoutExactGenerator.IntegratedScaleFlowAt
                  .control .control := by
  simp [exactGeneratorWithoutIntegratedFlow, integratedFlowWithoutExactGenerator,
    ScaleFlowIntegrationContext.ExactInfinitesimalGeneratorAt,
    ScaleFlowIntegrationContext.IntegratedScaleFlowAt]

inductive TopologyScale where
  | selected
  | control
deriving DecidableEq

inductive TopologyVariable where
  | selected
  | control
deriving DecidableEq

inductive TopologyFlow where
  | selected
  | control
deriving DecidableEq

inductive TopologySector where
  | directed
  | separator
  | collapsed
  | controlDirected
  | controlSeparator
deriving DecidableEq

inductive TopologySeparator where
  | selected
  | control
deriving DecidableEq

inductive TopologyRegime where
  | selected
  | control
deriving DecidableEq

def collapsedSectorFlowTopology :
    TwoSectorFlowTopologyContext TopologyScale TopologyVariable TopologyFlow
      TopologySector TopologySeparator TopologyRegime where
  flowSpecifiedAt
    | .selected, .selected, .selected, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  flowContinuousAt
    | .selected, .collapsed, .selected => True
    | .control, .controlDirected, .control => True
    | .control, .controlSeparator, .control => True
    | _, _, _ => False
  flowMonotoneAt
    | .selected, .selected, .collapsed, .selected => True
    | .control, .control, .controlDirected, .control => True
    | .control, .control, .controlSeparator, .control => True
    | _, _, _, _ => False
  directedFlowAt
    | .selected, .selected, .collapsed, .selected => True
    | .control, .control, .controlDirected, .control => True
    | _, _, _, _ => False
  unstableSeparatorAt
    | .selected, .selected, .collapsed, .selected => True
    | .control, .control, .controlSeparator, .control => True
    | _, _, _, _ => False

theorem collapsed_sector_labels_do_not_establish_two_sector_flow_topology :
    collapsedSectorFlowTopology.flowSpecifiedAt
        .selected .selected .selected .selected /\
      collapsedSectorFlowTopology.RegularFlowAt
          .selected .selected .collapsed .selected /\
        collapsedSectorFlowTopology.directedFlowAt
            .selected .selected .collapsed .selected /\
          collapsedSectorFlowTopology.unstableSeparatorAt
              .selected .selected .collapsed .selected /\
            ¬collapsedSectorFlowTopology.NonvacuousTwoSectorFlowTopologyAt
              .selected .selected .selected .collapsed .collapsed
                .selected .selected := by
  simp [collapsedSectorFlowTopology,
    TwoSectorFlowTopologyContext.RegularFlowAt,
    TwoSectorFlowTopologyContext.NonvacuousTwoSectorFlowTopologyAt]

def completeTwoSectorFlowTopology :
    TwoSectorFlowTopologyContext TopologyScale TopologyVariable TopologyFlow
      TopologySector TopologySeparator TopologyRegime where
  flowSpecifiedAt
    | .selected, .selected, .selected, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  flowContinuousAt
    | .selected, .directed, .selected => True
    | .selected, .separator, .selected => True
    | .control, .controlDirected, .control => True
    | .control, .controlSeparator, .control => True
    | _, _, _ => False
  flowMonotoneAt
    | .selected, .selected, .directed, .selected => True
    | .selected, .selected, .separator, .selected => True
    | .control, .control, .controlDirected, .control => True
    | .control, .control, .controlSeparator, .control => True
    | _, _, _, _ => False
  directedFlowAt
    | .selected, .selected, .directed, .selected => True
    | .control, .control, .controlDirected, .control => True
    | _, _, _, _ => False
  unstableSeparatorAt
    | .selected, .selected, .separator, .selected => True
    | .control, .control, .controlSeparator, .control => True
    | _, _, _, _ => False

theorem complete_two_sector_flow_topology_is_nonvacuous :
    completeTwoSectorFlowTopology.NonvacuousTwoSectorFlowTopologyAt
      .selected .selected .selected .directed .separator
        .selected .selected := by
  simp [completeTwoSectorFlowTopology,
    TwoSectorFlowTopologyContext.RegularFlowAt,
    TwoSectorFlowTopologyContext.NonvacuousTwoSectorFlowTopologyAt]

theorem two_sector_flow_topology_does_not_supply_scale_independent_predictions :
    completeTwoSectorFlowTopology.NonvacuousTwoSectorFlowTopologyAt
        .selected .selected .selected .directed .separator
          .selected .selected /\
      ¬predictionlessAgreement.NonvacuousScaleIndependentPredictionsAt
        () (fun _ => True) :=
  ⟨complete_two_sector_flow_topology_is_nonvacuous,
    predictionless_cross_scale_agreement_is_not_nonvacuous_scale_independence.2⟩

theorem two_sector_flow_topology_does_not_supply_integrated_scale_flow :
    completeTwoSectorFlowTopology.NonvacuousTwoSectorFlowTopologyAt
        .selected .selected .selected .directed .separator
          .selected .selected /\
      ¬exactGeneratorWithoutIntegratedFlow.IntegratedScaleFlowAt
        .selected .selected := by
  exact
    ⟨complete_two_sector_flow_topology_is_nonvacuous,
      by simp [exactGeneratorWithoutIntegratedFlow,
        ScaleFlowIntegrationContext.IntegratedScaleFlowAt]⟩

def regularFlowWithoutDirection :
    TwoSectorFlowTopologyContext TopologyScale TopologyVariable TopologyFlow
      TopologySector TopologySeparator TopologyRegime :=
  { completeTwoSectorFlowTopology with
      directedFlowAt
        | .control, .control, .controlDirected, .control => True
        | _, _, _, _ => False }

theorem regularity_and_unstable_separator_do_not_supply_directed_flow :
    regularFlowWithoutDirection.RegularFlowAt
        .selected .selected .directed .selected /\
      regularFlowWithoutDirection.RegularFlowAt
          .selected .selected .separator .selected /\
        regularFlowWithoutDirection.unstableSeparatorAt
            .selected .selected .separator .selected /\
          ¬regularFlowWithoutDirection.NonvacuousTwoSectorFlowTopologyAt
            .selected .selected .selected .directed .separator
              .selected .selected := by
  simp [regularFlowWithoutDirection, completeTwoSectorFlowTopology,
    TwoSectorFlowTopologyContext.RegularFlowAt,
    TwoSectorFlowTopologyContext.NonvacuousTwoSectorFlowTopologyAt]

def directedFlowWithoutSeparator :
    TwoSectorFlowTopologyContext TopologyScale TopologyVariable TopologyFlow
      TopologySector TopologySeparator TopologyRegime :=
  { completeTwoSectorFlowTopology with
      unstableSeparatorAt
        | .control, .control, .controlSeparator, .control => True
        | _, _, _, _ => False }

theorem directed_regular_flow_does_not_supply_unstable_separator :
    directedFlowWithoutSeparator.RegularFlowAt
        .selected .selected .directed .selected /\
      directedFlowWithoutSeparator.RegularFlowAt
          .selected .selected .separator .selected /\
        directedFlowWithoutSeparator.directedFlowAt
            .selected .selected .directed .selected /\
          ¬directedFlowWithoutSeparator.NonvacuousTwoSectorFlowTopologyAt
            .selected .selected .selected .directed .separator
              .selected .selected := by
  simp [directedFlowWithoutSeparator, completeTwoSectorFlowTopology,
    TwoSectorFlowTopologyContext.RegularFlowAt,
    TwoSectorFlowTopologyContext.NonvacuousTwoSectorFlowTopologyAt]

theorem renormalization_flow_topology_distinguishes_sectors_flows_and_controls :
    collapsedSectorFlowTopology.NonvacuousTwoSectorFlowTopologyAt
        .control .control .control .controlDirected .controlSeparator
          .control .control ∧
      completeTwoSectorFlowTopology.NonvacuousTwoSectorFlowTopologyAt
          .selected .selected .selected .directed .separator
            .selected .selected ∧
        regularFlowWithoutDirection.NonvacuousTwoSectorFlowTopologyAt
            .control .control .control .controlDirected .controlSeparator
              .control .control ∧
          directedFlowWithoutSeparator.NonvacuousTwoSectorFlowTopologyAt
              .control .control .control .controlDirected .controlSeparator
                .control .control ∧
            ¬completeTwoSectorFlowTopology.flowSpecifiedAt
              .selected .control .selected .selected := by
  simp [collapsedSectorFlowTopology, completeTwoSectorFlowTopology,
    regularFlowWithoutDirection, directedFlowWithoutSeparator,
    TwoSectorFlowTopologyContext.RegularFlowAt,
    TwoSectorFlowTopologyContext.NonvacuousTwoSectorFlowTopologyAt]

end Countermodels

end PhysicsLogic.Paradigm.RenormalizationGroup
