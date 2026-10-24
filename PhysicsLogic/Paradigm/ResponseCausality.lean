/-!
# Retarded Response and Temporal Support

A response is retarded when its declared dependence on a stimulus is
nonvacuous and every dependence is supported at a source time no later than
the response time.  This is a temporal-support condition.  It is not an
interventionist definition of causation, a no-signalling condition, or a
determinism principle.

The context keeps occurrence, dependence, time order, and response-kernel
support separate.  A paper may therefore expose the exact logical output of
an integral or pulse-response calculation without formalizing that integral
locally.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.ResponseCausality

universe uSystem uProtocol uStimulus uResponse uTime uRegime

/--
Proof-free semantics for one selected response problem.  The two time
arguments of `responseDependsOnAt` and `responseKernelSupportsAt` are,
respectively, the source time and response time.
-/
structure ResponseCausalityContext
    (System : Type uSystem) (Protocol : Type uProtocol)
    (Stimulus : Type uStimulus) (Response : Type uResponse)
    (Time : Type uTime) (Regime : Type uRegime) where
  notLaterThan : Time -> Time -> Prop
  stimulusPresentAt :
    Protocol -> Stimulus -> System -> Time -> Regime -> Prop
  responsePresentAt : Response -> System -> Time -> Regime -> Prop
  responseDependsOnAt :
    Response -> Protocol -> Stimulus -> System ->
      Time -> Time -> Regime -> Prop
  responseKernelSupportsAt :
    System -> Time -> Time -> Regime -> Prop

namespace ResponseCausalityContext

variable
  {System : Type uSystem} {Protocol : Type uProtocol}
  {Stimulus : Type uStimulus} {Response : Type uResponse}
  {Time : Type uTime} {Regime : Type uRegime}

/-- Every declared dependence has a source no later than its response. -/
def PastSupportedResponseAt
    (context :
      ResponseCausalityContext System Protocol Stimulus Response Time Regime)
    (protocol : Protocol) (stimulus : Stimulus) (response : Response)
    (system : System) (regime : Regime) : Prop :=
  forall sourceTime responseTime,
    context.responseDependsOnAt
        response protocol stimulus system sourceTime responseTime regime ->
      context.notLaterThan sourceTime responseTime

/--
The selected response relation is physically inhabited by an occurring
stimulus, an occurring response, and a dependence between them.
-/
def ResponseDependenceWitnessAt
    (context :
      ResponseCausalityContext System Protocol Stimulus Response Time Regime)
    (protocol : Protocol) (stimulus : Stimulus) (response : Response)
    (system : System) (regime : Regime) : Prop :=
  exists sourceTime responseTime,
    context.stimulusPresentAt
        protocol stimulus system sourceTime regime /\
      context.responsePresentAt response system responseTime regime /\
        context.responseDependsOnAt
          response protocol stimulus system sourceTime responseTime regime

/--
A nonvacuous retarded response: all response dependence is past-supported and
at least one occurring stimulus-response pair realizes that dependence.
-/
def RetardedResponseAt
    (context :
      ResponseCausalityContext System Protocol Stimulus Response Time Regime)
    (protocol : Protocol) (stimulus : Stimulus) (response : Response)
    (system : System) (regime : Regime) : Prop :=
  context.PastSupportedResponseAt protocol stimulus response system regime /\
    context.ResponseDependenceWitnessAt
      protocol stimulus response system regime

/-- A witnessed response dependence whose source is later than the response. -/
def FutureDependenceAt
    (context :
      ResponseCausalityContext System Protocol Stimulus Response Time Regime)
    (protocol : Protocol) (stimulus : Stimulus) (response : Response)
    (system : System) (regime : Regime) : Prop :=
  exists sourceTime responseTime,
    context.stimulusPresentAt
        protocol stimulus system sourceTime regime /\
      context.responsePresentAt response system responseTime regime /\
        context.responseDependsOnAt
            response protocol stimulus system sourceTime responseTime regime /\
          Not (context.notLaterThan sourceTime responseTime)

/-- The selected response kernel has no support from a later source time. -/
def KernelPastSupportedAt
    (context :
      ResponseCausalityContext System Protocol Stimulus Response Time Regime)
    (system : System) (regime : Regime) : Prop :=
  forall sourceTime responseTime,
    context.responseKernelSupportsAt
        system sourceTime responseTime regime ->
      context.notLaterThan sourceTime responseTime

/--
For the selected problem, dependence holds exactly when stimulus and response
occur and the response kernel connects their times.
-/
def KernelRepresentsResponseAt
    (context :
      ResponseCausalityContext System Protocol Stimulus Response Time Regime)
    (protocol : Protocol) (stimulus : Stimulus) (response : Response)
    (system : System) (regime : Regime) : Prop :=
  forall sourceTime responseTime,
    context.responseDependsOnAt
        response protocol stimulus system sourceTime responseTime regime <->
      context.stimulusPresentAt
          protocol stimulus system sourceTime regime /\
        context.responsePresentAt response system responseTime regime /\
          context.responseKernelSupportsAt
            system sourceTime responseTime regime

/-- The represented response kernel has one occurring source-response pair. -/
def KernelResponseWitnessAt
    (context :
      ResponseCausalityContext System Protocol Stimulus Response Time Regime)
    (protocol : Protocol) (stimulus : Stimulus) (response : Response)
    (system : System) (regime : Regime) : Prop :=
  exists sourceTime responseTime,
    context.stimulusPresentAt
        protocol stimulus system sourceTime regime /\
      context.responsePresentAt response system responseTime regime /\
        context.responseKernelSupportsAt
          system sourceTime responseTime regime

/--
Temporal support does not itself impose a unique response value.  This
separate predicate records uniqueness for a fixed source and response time.
-/
def ResponseDeterministicAt
    (context :
      ResponseCausalityContext System Protocol Stimulus Response Time Regime)
    (protocol : Protocol) (stimulus : Stimulus)
    (system : System) (regime : Regime) : Prop :=
  forall sourceTime responseTime left right,
    context.responseDependsOnAt
        left protocol stimulus system sourceTime responseTime regime ->
      context.responseDependsOnAt
          right protocol stimulus system sourceTime responseTime regime ->
        left = right

theorem retarded_kernel_representation_with_witness_realizes_retarded_response
    (context :
      ResponseCausalityContext System Protocol Stimulus Response Time Regime)
    (protocol : Protocol) (stimulus : Stimulus) (response : Response)
    (system : System) (regime : Regime)
    (pastSupport : context.KernelPastSupportedAt system regime)
    (representation :
      context.KernelRepresentsResponseAt
        protocol stimulus response system regime)
    (witness :
      context.KernelResponseWitnessAt
        protocol stimulus response system regime) :
    context.RetardedResponseAt
      protocol stimulus response system regime := by
  constructor
  · intro sourceTime responseTime dependence
    have represented := (representation sourceTime responseTime).mp dependence
    exact pastSupport sourceTime responseTime represented.2.2
  · obtain
      ⟨sourceTime, responseTime, stimulusPresent, responsePresent,
        kernelSupport⟩ := witness
    exact
      ⟨sourceTime, responseTime, stimulusPresent, responsePresent,
        (representation sourceTime responseTime).mpr
          ⟨stimulusPresent, responsePresent, kernelSupport⟩⟩

theorem retarded_response_excludes_future_dependence
    (context :
      ResponseCausalityContext System Protocol Stimulus Response Time Regime)
    (protocol : Protocol) (stimulus : Stimulus) (response : Response)
    (system : System) (regime : Regime)
    (retarded :
      context.RetardedResponseAt
        protocol stimulus response system regime) :
    Not (context.FutureDependenceAt
      protocol stimulus response system regime) := by
  intro futureDependence
  obtain
    ⟨sourceTime, responseTime, _stimulusPresent, _responsePresent,
      dependence, sourceIsLater⟩ := futureDependence
  exact sourceIsLater (retarded.1 sourceTime responseTime dependence)

theorem future_dependence_excludes_retarded_response
    (context :
      ResponseCausalityContext System Protocol Stimulus Response Time Regime)
    (protocol : Protocol) (stimulus : Stimulus) (response : Response)
    (system : System) (regime : Regime)
    (futureDependence :
      context.FutureDependenceAt
        protocol stimulus response system regime) :
    Not (context.RetardedResponseAt
      protocol stimulus response system regime) := by
  intro retarded
  exact
    context.retarded_response_excludes_future_dependence
      protocol stimulus response system regime retarded futureDependence

namespace Countermodels

inductive TestTime where
  | past
  | future
  | control
deriving DecidableEq

inductive TestSystem where
  | selected
  | control
deriving DecidableEq

inductive TestProtocol where
  | selected
  | control
deriving DecidableEq

inductive TestStimulus where
  | selected
  | control
deriving DecidableEq

inductive TestResponse where
  | left
  | right
  | control
deriving DecidableEq

inductive TestRegime where
  | selected
  | control
deriving DecidableEq

def testNotLaterThan : TestTime -> TestTime -> Prop
  | .past, .past => True
  | .past, .future => True
  | .future, .future => True
  | .control, .control => True
  | _, _ => False

def emptyResponse :
    ResponseCausalityContext TestSystem TestProtocol TestStimulus
      TestResponse TestTime TestRegime where
  notLaterThan := testNotLaterThan
  stimulusPresentAt
    | .control, .control, .control, .control, .control => True
    | _, _, _, _, _ => False
  responsePresentAt
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  responseDependsOnAt
    | .control, .control, .control, .control, .control, .control,
        .control => True
    | _, _, _, _, _, _, _ => False
  responseKernelSupportsAt
    | .control, .control, .control, .control => True
    | _, _, _, _ => False

theorem empty_dependence_is_past_supported_but_not_retarded :
    emptyResponse.PastSupportedResponseAt
        .selected .selected .left .selected .selected /\
      Not (emptyResponse.RetardedResponseAt
        .selected .selected .left .selected .selected) := by
  constructor
  · intro sourceTime responseTime dependence
    exact False.elim dependence
  · intro retarded
    obtain
      ⟨sourceTime, responseTime, stimulusPresent, _responsePresent,
        _dependence⟩ := retarded.2
    exact stimulusPresent

def futureResponse :
    ResponseCausalityContext TestSystem TestProtocol TestStimulus
      TestResponse TestTime TestRegime where
  notLaterThan := testNotLaterThan
  stimulusPresentAt
    | .selected, .selected, .selected, .future, .selected => True
    | .control, .control, .control, .control, .control => True
    | _, _, _, _, _ => False
  responsePresentAt
    | .left, .selected, .past, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  responseDependsOnAt
    | .left, .selected, .selected, .selected, .future, .past,
        .selected => True
    | .control, .control, .control, .control, .control, .control,
        .control => True
    | _, _, _, _, _, _, _ => False
  responseKernelSupportsAt
    | .selected, .future, .past, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False

theorem future_supported_kernel_has_a_witness_but_is_not_retarded :
    futureResponse.KernelResponseWitnessAt
        .selected .selected .left .selected .selected /\
      futureResponse.ResponseDependenceWitnessAt
          .selected .selected .left .selected .selected /\
        Not (futureResponse.RetardedResponseAt
          .selected .selected .left .selected .selected) := by
  have future :
      futureResponse.FutureDependenceAt
        .selected .selected .left .selected .selected := by
    refine ⟨.future, .past, trivial, trivial, trivial, ?_⟩
    simp [futureResponse, testNotLaterThan]
  exact
    ⟨⟨.future, .past, trivial, trivial, trivial⟩,
      ⟨⟨.future, .past, trivial, trivial, trivial⟩,
        futureResponse.future_dependence_excludes_retarded_response
          .selected .selected .left .selected .selected future⟩⟩

def unlinkedOccurrences :
    ResponseCausalityContext TestSystem TestProtocol TestStimulus
      TestResponse TestTime TestRegime where
  notLaterThan := testNotLaterThan
  stimulusPresentAt
    | .selected, .selected, .selected, .past, .selected => True
    | .control, .control, .control, .control, .control => True
    | _, _, _, _, _ => False
  responsePresentAt
    | .left, .selected, .future, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  responseDependsOnAt
    | .control, .control, .control, .control, .control, .control,
        .control => True
    | _, _, _, _, _, _, _ => False
  responseKernelSupportsAt
    | .control, .control, .control, .control => True
    | _, _, _, _ => False

theorem stimulus_and_response_occurrence_do_not_establish_dependence :
    (exists sourceTime responseTime,
        unlinkedOccurrences.stimulusPresentAt
            .selected .selected .selected sourceTime .selected /\
          unlinkedOccurrences.responsePresentAt
            .left .selected responseTime .selected) /\
      Not (unlinkedOccurrences.ResponseDependenceWitnessAt
        .selected .selected .left .selected .selected) := by
  constructor
  · exact ⟨.past, .future, trivial, trivial⟩
  · intro witness
    obtain
      ⟨sourceTime, responseTime, _stimulusPresent, _responsePresent,
        dependence⟩ := witness
    exact dependence

def branchingRetardedResponse :
    ResponseCausalityContext
      TestSystem TestProtocol TestStimulus TestResponse TestTime TestRegime where
  notLaterThan := testNotLaterThan
  stimulusPresentAt
    | .selected, .selected, .selected, .past, .selected => True
    | .control, .control, .control, .control, .control => True
    | _, _, _, _, _ => False
  responsePresentAt
    | .left, .selected, .future, .selected => True
    | .right, .selected, .future, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  responseDependsOnAt
    | .left, .selected, .selected, .selected, .past, .future,
        .selected => True
    | .right, .selected, .selected, .selected, .past, .future,
        .selected => True
    | .control, .control, .control, .control, .control, .control,
        .control => True
    | _, _, _, _, _, _, _ => False
  responseKernelSupportsAt
    | .selected, .past, .future, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False

theorem retarded_response_does_not_imply_deterministic_response :
    branchingRetardedResponse.RetardedResponseAt
        .selected .selected .left .selected .selected /\
      Not (branchingRetardedResponse.ResponseDeterministicAt
        .selected .selected .selected .selected) := by
  constructor
  · constructor
    · intro sourceTime responseTime dependence
      cases sourceTime <;> cases responseTime <;>
        simp_all [branchingRetardedResponse, testNotLaterThan]
    · exact ⟨.past, .future, trivial, trivial, trivial⟩
  · intro deterministic
    have equality :=
      deterministic .past .future .left .right
        trivial trivial
    cases equality

theorem response_roles_distinguish_systems_protocols_stimuli_times_and_controls :
    emptyResponse.RetardedResponseAt
        .control .control .control .control .control /\
      futureResponse.RetardedResponseAt
          .control .control .control .control .control /\
        unlinkedOccurrences.ResponseDependenceWitnessAt
            .control .control .control .control .control /\
          Not (futureResponse.stimulusPresentAt
            .selected .selected .selected .past .selected) /\
            Not (unlinkedOccurrences.responseDependsOnAt
              .left .selected .selected .selected .past .future .selected) := by
  refine ⟨?_, ?_, ⟨.control, .control, trivial, trivial, trivial⟩,
    id, id⟩
  · constructor
    · intro sourceTime responseTime dependence
      cases sourceTime <;> cases responseTime <;>
        simp_all [emptyResponse, testNotLaterThan]
    · exact ⟨.control, .control, trivial, trivial, trivial⟩
  · constructor
    · intro sourceTime responseTime dependence
      cases sourceTime <;> cases responseTime <;>
        simp_all [futureResponse, testNotLaterThan]
    · exact ⟨.control, .control, trivial, trivial, trivial⟩

theorem branching_selected_response_retains_deterministic_control_response :
    branchingRetardedResponse.RetardedResponseAt
        .selected .selected .left .selected .selected /\
      branchingRetardedResponse.ResponseDeterministicAt
        .control .control .control .control := by
  refine ⟨retarded_response_does_not_imply_deterministic_response.1, ?_⟩
  intro sourceTime responseTime leftResponse rightResponse
    leftDependence rightDependence
  cases sourceTime <;> cases responseTime <;>
    cases leftResponse <;> cases rightResponse <;>
      simp_all [branchingRetardedResponse]

end Countermodels

end ResponseCausalityContext

end PhysicsLogic.Paradigm.ResponseCausality
