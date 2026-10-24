/-!
# Clause-Exact Equivalence Principles

Weak free fall, its self-gravitating extension, local nongravitational
invariance, and local gravitational invariance have different physical
subjects. They therefore inhabit separate proof-free contexts. Einstein and
strong equivalence are theorem-level compositions; their component experiment,
frame, place, and result types need not be identified.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.EquivalencePrinciples

universe
  uBody uTrial uFallResult uFallPlace
  uNExperiment uNFrame uNPlace uNResult
  uGExperiment uGFrame uGPlace uGResult

/-- Test-body free-fall semantics used by the weak equivalence principle. -/
structure FreeFallContext
    (Body : Type uBody) (Trial : Type uTrial)
    (FallResult : Type uFallResult) (Place : Type uFallPlace) where
  testBody : Body -> Prop
  trialAt : Trial -> Place -> Prop
  freeFallResult : Body -> Trial -> FallResult

/-- The exact extension needed to compare test and self-gravitating bodies. -/
structure ExtendedFreeFallContext
    (Body : Type uBody) (Trial : Type uTrial)
    (FallResult : Type uFallResult) (Place : Type uFallPlace) where
  freeFall : FreeFallContext Body Trial FallResult Place
  selfGravitatingBody : Body -> Prop

/-- Local nongravitational experiments used by Lorentz and position clauses.
`Frame` labels repeatable laboratory kinematic configurations, including a
selected velocity/orientation convention; it is not a tangent frame confined
to one event. `freelyFallingFrameAt` records where a configuration is available.
`Result` is the same calibrated local readout in each laboratory, not arbitrary
coordinate components. Neither frame matching nor calibration is derived here. -/
structure LocalNongravitationalExperimentContext
    (Experiment : Type uNExperiment) (Frame : Type uNFrame)
    (Place : Type uNPlace) (Result : Type uNResult) where
  nongravitationalExperiment : Experiment -> Prop
  localAt : Experiment -> Place -> Prop
  freelyFallingFrameAt : Frame -> Place -> Prop
  relativelyUniformAt : Frame -> Frame -> Place -> Prop
  experimentResult : Experiment -> Frame -> Place -> Result

/-- Local gravitational experiments used only by the strong extension. -/
structure LocalGravitationalExperimentContext
    (Experiment : Type uGExperiment) (Frame : Type uGFrame)
    (Place : Type uGPlace) (Result : Type uGResult) where
  gravitationalExperiment : Experiment -> Prop
  localAt : Experiment -> Place -> Prop
  freelyFallingFrameAt : Frame -> Place -> Prop
  experimentResult : Experiment -> Frame -> Place -> Result

variable
  {Body : Type uBody} {Trial : Type uTrial}
  {FallResult : Type uFallResult} {FallPlace : Type uFallPlace}
  {NExperiment : Type uNExperiment} {NFrame : Type uNFrame}
  {NPlace : Type uNPlace} {NResult : Type uNResult}
  {GExperiment : Type uGExperiment} {GFrame : Type uGFrame}
  {GPlace : Type uGPlace} {GResult : Type uGResult}

namespace FreeFallContext

def WeakEquivalencePrinciple
    (context : FreeFallContext Body Trial FallResult FallPlace) : Prop :=
  forall first second trial place,
    context.testBody first ->
      context.testBody second ->
        context.trialAt trial place ->
          context.freeFallResult first trial =
            context.freeFallResult second trial

/-- An actual trial compares two distinct test bodies. -/
def WeakEquivalenceScopeInhabited
    (context : FreeFallContext Body Trial FallResult FallPlace) : Prop :=
  exists first second trial place,
    first ≠ second /\
      context.testBody first /\
        context.testBody second /\ context.trialAt trial place

def NonvacuousWeakEquivalencePrinciple
    (context : FreeFallContext Body Trial FallResult FallPlace) : Prop :=
  context.WeakEquivalencePrinciple /\
    context.WeakEquivalenceScopeInhabited

end FreeFallContext

namespace ExtendedFreeFallContext

/-- Forwarding names keep the extension visibly tied to one base context. -/
def testBody
    (context : ExtendedFreeFallContext Body Trial FallResult FallPlace) :
    Body -> Prop :=
  context.freeFall.testBody

def trialAt
    (context : ExtendedFreeFallContext Body Trial FallResult FallPlace) :
    Trial -> FallPlace -> Prop :=
  context.freeFall.trialAt

def freeFallResult
    (context : ExtendedFreeFallContext Body Trial FallResult FallPlace) :
    Body -> Trial -> FallResult :=
  context.freeFall.freeFallResult

def SelfGravitatingFreeFallUniversality
    (context : ExtendedFreeFallContext Body Trial FallResult FallPlace) : Prop :=
  forall first second trial place,
    context.selfGravitatingBody first ->
      context.selfGravitatingBody second ->
        context.trialAt trial place ->
          context.freeFallResult first trial =
            context.freeFallResult second trial

def InExtendedFreeFallScope
    (context : ExtendedFreeFallContext Body Trial FallResult FallPlace)
    (body : Body) : Prop :=
  context.testBody body \/ context.selfGravitatingBody body

def UniversalFreeFallIncludingSelfGravity
    (context : ExtendedFreeFallContext Body Trial FallResult FallPlace) : Prop :=
  forall first second trial place,
    context.InExtendedFreeFallScope first ->
      context.InExtendedFreeFallScope second ->
        context.trialAt trial place ->
          context.freeFallResult first trial =
            context.freeFallResult second trial

/-- One common trial compares a distinct test and self-gravitating body. -/
def ExtendedFreeFallComparisonScope
    (context : ExtendedFreeFallContext Body Trial FallResult FallPlace) : Prop :=
  exists test massive trial place,
    test ≠ massive /\
      context.testBody test /\
        context.selfGravitatingBody massive /\
          context.trialAt trial place

def NonvacuousUniversalFreeFallIncludingSelfGravity
    (context : ExtendedFreeFallContext Body Trial FallResult FallPlace) : Prop :=
  context.UniversalFreeFallIncludingSelfGravity /\
    context.ExtendedFreeFallComparisonScope

/-- A witnessed mismatch across the test and self-gravitating scopes. -/
def ExtendedFreeFallViolation
    (context : ExtendedFreeFallContext Body Trial FallResult FallPlace) : Prop :=
  exists test massive trial place,
    test ≠ massive /\
      context.testBody test /\
        context.selfGravitatingBody massive /\
          context.trialAt trial place /\
            context.freeFallResult test trial ≠
              context.freeFallResult massive trial

end ExtendedFreeFallContext

namespace LocalNongravitationalExperimentContext

def LocalLorentzInvariance
    (context : LocalNongravitationalExperimentContext
      NExperiment NFrame NPlace NResult) : Prop :=
  forall experiment place firstFrame secondFrame,
    context.nongravitationalExperiment experiment ->
      context.localAt experiment place ->
        context.freelyFallingFrameAt firstFrame place ->
          context.freelyFallingFrameAt secondFrame place ->
            context.relativelyUniformAt firstFrame secondFrame place ->
              context.experimentResult experiment firstFrame place =
                context.experimentResult experiment secondFrame place

def LocalLorentzComparisonScope
    (context : LocalNongravitationalExperimentContext
      NExperiment NFrame NPlace NResult) : Prop :=
  exists experiment place firstFrame secondFrame,
    firstFrame ≠ secondFrame /\
      context.nongravitationalExperiment experiment /\
        context.localAt experiment place /\
          context.freelyFallingFrameAt firstFrame place /\
            context.freelyFallingFrameAt secondFrame place /\
              context.relativelyUniformAt firstFrame secondFrame place

def NonvacuousLocalLorentzInvariance
    (context : LocalNongravitationalExperimentContext
      NExperiment NFrame NPlace NResult) : Prop :=
  context.LocalLorentzInvariance /\ context.LocalLorentzComparisonScope

def LocalPositionInvariance
    (context : LocalNongravitationalExperimentContext
      NExperiment NFrame NPlace NResult) : Prop :=
  forall experiment firstPlace secondPlace frame,
    context.nongravitationalExperiment experiment ->
      context.localAt experiment firstPlace ->
        context.localAt experiment secondPlace ->
          context.freelyFallingFrameAt frame firstPlace ->
            context.freelyFallingFrameAt frame secondPlace ->
              context.experimentResult experiment frame firstPlace =
                context.experimentResult experiment frame secondPlace

def LocalPositionComparisonScope
    (context : LocalNongravitationalExperimentContext
      NExperiment NFrame NPlace NResult) : Prop :=
  exists experiment firstPlace secondPlace frame,
    firstPlace ≠ secondPlace /\
      context.nongravitationalExperiment experiment /\
        context.localAt experiment firstPlace /\
          context.localAt experiment secondPlace /\
            context.freelyFallingFrameAt frame firstPlace /\
              context.freelyFallingFrameAt frame secondPlace

def NonvacuousLocalPositionInvariance
    (context : LocalNongravitationalExperimentContext
      NExperiment NFrame NPlace NResult) : Prop :=
  context.LocalPositionInvariance /\ context.LocalPositionComparisonScope

end LocalNongravitationalExperimentContext

/-- Compare configurations at the first place, then move one unchanged
configuration. Its availability at both places is an explicit requirement. -/
theorem local_lorentz_and_position_invariance_transfer_between_available_frames
    (context : LocalNongravitationalExperimentContext
      NExperiment NFrame NPlace NResult)
    (lorentz : context.LocalLorentzInvariance)
    (position : context.LocalPositionInvariance)
    (experiment : NExperiment) (firstPlace secondPlace : NPlace)
    (firstFrame secondFrame : NFrame)
    (nongrav : context.nongravitationalExperiment experiment)
    (firstLocal : context.localAt experiment firstPlace)
    (secondLocal : context.localAt experiment secondPlace)
    (firstFalling : context.freelyFallingFrameAt firstFrame firstPlace)
    (bridgeFalling : context.freelyFallingFrameAt secondFrame firstPlace)
    (secondFalling : context.freelyFallingFrameAt secondFrame secondPlace)
    (uniform : context.relativelyUniformAt firstFrame secondFrame firstPlace) :
    context.experimentResult experiment firstFrame firstPlace =
      context.experimentResult experiment secondFrame secondPlace :=
  (lorentz experiment firstPlace firstFrame secondFrame nongrav firstLocal
    firstFalling bridgeFalling uniform).trans
      (position experiment firstPlace secondPlace secondFrame nongrav
        firstLocal secondLocal bridgeFalling secondFalling)

namespace LocalGravitationalExperimentContext

def LocalGravitationalExperimentInvariance
    (context : LocalGravitationalExperimentContext
      GExperiment GFrame GPlace GResult) : Prop :=
  forall experiment firstPlace secondPlace firstFrame secondFrame,
    context.gravitationalExperiment experiment ->
      context.localAt experiment firstPlace ->
        context.localAt experiment secondPlace ->
          context.freelyFallingFrameAt firstFrame firstPlace ->
            context.freelyFallingFrameAt secondFrame secondPlace ->
              context.experimentResult experiment firstFrame firstPlace =
                context.experimentResult experiment secondFrame secondPlace

def LocalGravitationalExperimentComparisonScope
    (context : LocalGravitationalExperimentContext
      GExperiment GFrame GPlace GResult) : Prop :=
  exists experiment firstPlace secondPlace firstFrame secondFrame,
    firstPlace ≠ secondPlace /\
      context.gravitationalExperiment experiment /\
        context.localAt experiment firstPlace /\
          context.localAt experiment secondPlace /\
            context.freelyFallingFrameAt firstFrame firstPlace /\
              context.freelyFallingFrameAt secondFrame secondPlace

def NonvacuousLocalGravitationalExperimentInvariance
    (context : LocalGravitationalExperimentContext
      GExperiment GFrame GPlace GResult) : Prop :=
  context.LocalGravitationalExperimentInvariance /\
    context.LocalGravitationalExperimentComparisonScope

def LocalGravitationalExperimentVariation
    (context : LocalGravitationalExperimentContext
      GExperiment GFrame GPlace GResult) : Prop :=
  exists experiment firstPlace secondPlace firstFrame secondFrame,
    firstPlace ≠ secondPlace /\
      context.gravitationalExperiment experiment /\
        context.localAt experiment firstPlace /\
          context.localAt experiment secondPlace /\
            context.freelyFallingFrameAt firstFrame firstPlace /\
              context.freelyFallingFrameAt secondFrame secondPlace /\
                context.experimentResult experiment firstFrame firstPlace ≠
                  context.experimentResult experiment secondFrame secondPlace

end LocalGravitationalExperimentContext

/-- Weak equivalence plus the two local nongravitational invariance clauses. -/
def EinsteinEquivalencePrinciple
    (freeFall : FreeFallContext Body Trial FallResult FallPlace)
    (localContext : LocalNongravitationalExperimentContext
      NExperiment NFrame NPlace NResult) : Prop :=
  freeFall.WeakEquivalencePrinciple /\
    localContext.LocalLorentzInvariance /\
      localContext.LocalPositionInvariance

def NonvacuousEinsteinEquivalencePrinciple
    (freeFall : FreeFallContext Body Trial FallResult FallPlace)
    (localContext : LocalNongravitationalExperimentContext
      NExperiment NFrame NPlace NResult) : Prop :=
  freeFall.NonvacuousWeakEquivalencePrinciple /\
    localContext.NonvacuousLocalLorentzInvariance /\
      localContext.NonvacuousLocalPositionInvariance

/--
Strong equivalence composes the Einstein clauses with the independently typed
self-gravity and local-gravitational extensions.
-/
def StrongEquivalencePrinciple
    (extended : ExtendedFreeFallContext Body Trial FallResult FallPlace)
    (nongravitational : LocalNongravitationalExperimentContext
      NExperiment NFrame NPlace NResult)
    (gravitational : LocalGravitationalExperimentContext
      GExperiment GFrame GPlace GResult) : Prop :=
  EinsteinEquivalencePrinciple extended.freeFall nongravitational /\
    extended.UniversalFreeFallIncludingSelfGravity /\
      gravitational.LocalGravitationalExperimentInvariance

def NonvacuousStrongEquivalencePrinciple
    (extended : ExtendedFreeFallContext Body Trial FallResult FallPlace)
    (nongravitational : LocalNongravitationalExperimentContext
      NExperiment NFrame NPlace NResult)
    (gravitational : LocalGravitationalExperimentContext
      GExperiment GFrame GPlace GResult) : Prop :=
  NonvacuousEinsteinEquivalencePrinciple
      extended.freeFall nongravitational /\
    extended.NonvacuousUniversalFreeFallIncludingSelfGravity /\
      gravitational.NonvacuousLocalGravitationalExperimentInvariance

theorem weak_lorentz_and_position_principles_form_einstein_equivalence
    (freeFall : FreeFallContext Body Trial FallResult FallPlace)
    (localContext : LocalNongravitationalExperimentContext
      NExperiment NFrame NPlace NResult)
    (weak : freeFall.WeakEquivalencePrinciple)
    (lorentz : localContext.LocalLorentzInvariance)
    (position : localContext.LocalPositionInvariance) :
    EinsteinEquivalencePrinciple freeFall localContext :=
  ⟨weak, lorentz, position⟩

theorem lorentz_invariance_and_comparison_scope_form_nonvacuous_local_lorentz_invariance
    (context : LocalNongravitationalExperimentContext
      NExperiment NFrame NPlace NResult)
    (law : context.LocalLorentzInvariance)
    (scope : context.LocalLorentzComparisonScope) :
    context.NonvacuousLocalLorentzInvariance :=
  ⟨law, scope⟩

theorem position_invariance_and_comparison_scope_form_nonvacuous_local_position_invariance
    (context : LocalNongravitationalExperimentContext
      NExperiment NFrame NPlace NResult)
    (law : context.LocalPositionInvariance)
    (scope : context.LocalPositionComparisonScope) :
    context.NonvacuousLocalPositionInvariance :=
  ⟨law, scope⟩

theorem nonvacuous_weak_lorentz_and_position_principles_form_nonvacuous_einstein_equivalence
    (freeFall : FreeFallContext Body Trial FallResult FallPlace)
    (localContext : LocalNongravitationalExperimentContext
      NExperiment NFrame NPlace NResult)
    (weak : freeFall.NonvacuousWeakEquivalencePrinciple)
    (lorentz : localContext.NonvacuousLocalLorentzInvariance)
    (position : localContext.NonvacuousLocalPositionInvariance) :
    NonvacuousEinsteinEquivalencePrinciple freeFall localContext :=
  ⟨weak, lorentz, position⟩

theorem nonvacuous_einstein_equivalence_implies_einstein_equivalence
    (freeFall : FreeFallContext Body Trial FallResult FallPlace)
    (localContext : LocalNongravitationalExperimentContext
      NExperiment NFrame NPlace NResult)
    (nonvacuous :
      NonvacuousEinsteinEquivalencePrinciple freeFall localContext) :
    EinsteinEquivalencePrinciple freeFall localContext :=
  ⟨nonvacuous.1.1, nonvacuous.2.1.1, nonvacuous.2.2.1⟩

theorem weak_equivalence_and_inhabited_scope_form_nonvacuous_weak_equivalence
    (context : FreeFallContext Body Trial FallResult FallPlace)
    (weak : context.WeakEquivalencePrinciple)
    (inhabited : context.WeakEquivalenceScopeInhabited) :
    context.NonvacuousWeakEquivalencePrinciple :=
  ⟨weak, inhabited⟩

theorem nonvacuous_weak_equivalence_implies_weak_equivalence
    (context : FreeFallContext Body Trial FallResult FallPlace)
    (nonvacuous : context.NonvacuousWeakEquivalencePrinciple) :
    context.WeakEquivalencePrinciple :=
  nonvacuous.1

theorem nonvacuous_weak_equivalence_exhibits_distinct_equal_fall
    (context : FreeFallContext Body Trial FallResult FallPlace)
    (nonvacuous : context.NonvacuousWeakEquivalencePrinciple) :
    exists first second trial place,
      first ≠ second /\ context.testBody first /\ context.testBody second /\
        context.trialAt trial place /\
          context.freeFallResult first trial =
            context.freeFallResult second trial := by
  rcases nonvacuous.2 with
    ⟨first, second, trial, place, distinct, firstTest, secondTest, trialAt⟩
  exact
    ⟨first, second, trial, place, distinct, firstTest, secondTest, trialAt,
      nonvacuous.1 first second trial place firstTest secondTest trialAt⟩

theorem nonvacuous_local_lorentz_invariance_exhibits_distinct_frame_agreement
    (context : LocalNongravitationalExperimentContext
      NExperiment NFrame NPlace NResult)
    (nonvacuous : context.NonvacuousLocalLorentzInvariance) :
    exists experiment place firstFrame secondFrame,
      firstFrame ≠ secondFrame /\
        context.nongravitationalExperiment experiment /\
          context.localAt experiment place /\
            context.freelyFallingFrameAt firstFrame place /\
              context.freelyFallingFrameAt secondFrame place /\
                context.relativelyUniformAt firstFrame secondFrame place /\
                  context.experimentResult experiment firstFrame place =
                    context.experimentResult experiment secondFrame place := by
  rcases nonvacuous.2 with
    ⟨experiment, place, firstFrame, secondFrame, distinct, nongrav,
      localized, firstFalling, secondFalling, uniform⟩
  exact
    ⟨experiment, place, firstFrame, secondFrame, distinct, nongrav, localized,
      firstFalling, secondFalling, uniform,
      nonvacuous.1 experiment place firstFrame secondFrame nongrav localized
        firstFalling secondFalling uniform⟩

theorem nonvacuous_local_position_invariance_exhibits_distinct_place_agreement
    (context : LocalNongravitationalExperimentContext
      NExperiment NFrame NPlace NResult)
    (nonvacuous : context.NonvacuousLocalPositionInvariance) :
    exists experiment firstPlace secondPlace frame,
      firstPlace ≠ secondPlace /\
        context.nongravitationalExperiment experiment /\
          context.localAt experiment firstPlace /\
            context.localAt experiment secondPlace /\
              context.freelyFallingFrameAt frame firstPlace /\
                context.freelyFallingFrameAt frame secondPlace /\
                  context.experimentResult experiment frame firstPlace =
                    context.experimentResult experiment frame secondPlace := by
  rcases nonvacuous.2 with
    ⟨experiment, firstPlace, secondPlace, frame,
      distinct, nongrav, firstLocal, secondLocal, firstFalling,
      secondFalling⟩
  exact
    ⟨experiment, firstPlace, secondPlace, frame,
      distinct, nongrav, firstLocal, secondLocal, firstFalling, secondFalling,
      nonvacuous.1 experiment firstPlace secondPlace frame
        nongrav firstLocal secondLocal firstFalling secondFalling⟩

theorem universal_free_fall_including_self_gravity_implies_weak_equivalence
    (context : ExtendedFreeFallContext Body Trial FallResult FallPlace)
    (extended : context.UniversalFreeFallIncludingSelfGravity) :
    context.freeFall.WeakEquivalencePrinciple := by
  intro first second trial place firstTest secondTest trialAt
  exact extended first second trial place
    (Or.inl firstTest) (Or.inl secondTest) trialAt

theorem universal_free_fall_including_self_gravity_implies_massive_only_universality
    (context : ExtendedFreeFallContext Body Trial FallResult FallPlace)
    (extended : context.UniversalFreeFallIncludingSelfGravity) :
    context.SelfGravitatingFreeFallUniversality := by
  intro first second trial place firstMassive secondMassive trialAt
  exact extended first second trial place
    (Or.inr firstMassive) (Or.inr secondMassive) trialAt

theorem universal_free_fall_including_self_gravity_compares_test_and_massive_body
    (context : ExtendedFreeFallContext Body Trial FallResult FallPlace)
    (extended : context.UniversalFreeFallIncludingSelfGravity)
    (test massive : Body) (trial : Trial) (place : FallPlace)
    (testScope : context.testBody test)
    (massiveScope : context.selfGravitatingBody massive)
    (trialAt : context.trialAt trial place) :
    context.freeFallResult test trial = context.freeFallResult massive trial :=
  extended test massive trial place
    (Or.inl testScope) (Or.inr massiveScope) trialAt

theorem extended_free_fall_violation_refutes_universal_free_fall_including_self_gravity
    (context : ExtendedFreeFallContext Body Trial FallResult FallPlace)
    (violation : context.ExtendedFreeFallViolation) :
    Not (context.UniversalFreeFallIncludingSelfGravity) := by
  intro universal
  rcases violation with
    ⟨test, massive, trial, place, _distinct, testScope, massiveScope,
      trialAt, unequal⟩
  exact unequal
    (universal test massive trial place
      (Or.inl testScope) (Or.inr massiveScope) trialAt)

theorem extended_free_fall_violation_supplies_comparison_scope
    (context : ExtendedFreeFallContext Body Trial FallResult FallPlace)
    (violation : context.ExtendedFreeFallViolation) :
    context.ExtendedFreeFallComparisonScope := by
  rcases violation with
    ⟨test, massive, trial, place, distinct, testScope, massiveScope,
      trialAt, _unequal⟩
  exact ⟨test, massive, trial, place, distinct, testScope, massiveScope, trialAt⟩

theorem extended_free_fall_violation_refutes_nonvacuous_universal_free_fall_including_self_gravity
    (context : ExtendedFreeFallContext Body Trial FallResult FallPlace)
    (violation : context.ExtendedFreeFallViolation) :
    Not (context.NonvacuousUniversalFreeFallIncludingSelfGravity) := by
  intro nonvacuous
  exact
    extended_free_fall_violation_refutes_universal_free_fall_including_self_gravity
      context violation nonvacuous.1

theorem local_gravitational_experiment_variation_refutes_invariance
    (context : LocalGravitationalExperimentContext
      GExperiment GFrame GPlace GResult)
    (variation : context.LocalGravitationalExperimentVariation) :
    Not (context.LocalGravitationalExperimentInvariance) := by
  intro invariant
  rcases variation with
    ⟨experiment, firstPlace, secondPlace, firstFrame, secondFrame,
      _distinct, gravitational, firstLocal, secondLocal,
      firstFalling, secondFalling, unequal⟩
  exact unequal
    (invariant experiment firstPlace secondPlace firstFrame secondFrame
      gravitational firstLocal secondLocal firstFalling secondFalling)

theorem local_gravitational_experiment_variation_supplies_comparison_scope
    (context : LocalGravitationalExperimentContext
      GExperiment GFrame GPlace GResult)
    (variation : context.LocalGravitationalExperimentVariation) :
    context.LocalGravitationalExperimentComparisonScope := by
  rcases variation with
    ⟨experiment, firstPlace, secondPlace, firstFrame, secondFrame,
      distinct, gravitational, firstLocal, secondLocal,
      firstFalling, secondFalling, _unequal⟩
  exact
    ⟨experiment, firstPlace, secondPlace, firstFrame, secondFrame,
      distinct, gravitational, firstLocal, secondLocal,
      firstFalling, secondFalling⟩

theorem local_gravitational_experiment_variation_refutes_nonvacuous_invariance
    (context : LocalGravitationalExperimentContext
      GExperiment GFrame GPlace GResult)
    (variation : context.LocalGravitationalExperimentVariation) :
    Not (context.NonvacuousLocalGravitationalExperimentInvariance) := by
  intro nonvacuous
  exact local_gravitational_experiment_variation_refutes_invariance
    context variation nonvacuous.1

theorem strong_equivalence_implies_einstein_equivalence
    (extended : ExtendedFreeFallContext Body Trial FallResult FallPlace)
    (nongravitational : LocalNongravitationalExperimentContext
      NExperiment NFrame NPlace NResult)
    (gravitational : LocalGravitationalExperimentContext
      GExperiment GFrame GPlace GResult)
    (strong : StrongEquivalencePrinciple
      extended nongravitational gravitational) :
    EinsteinEquivalencePrinciple extended.freeFall nongravitational :=
  strong.1

theorem strong_equivalence_implies_universal_free_fall_including_self_gravity
    (extended : ExtendedFreeFallContext Body Trial FallResult FallPlace)
    (nongravitational : LocalNongravitationalExperimentContext
      NExperiment NFrame NPlace NResult)
    (gravitational : LocalGravitationalExperimentContext
      GExperiment GFrame GPlace GResult)
    (strong : StrongEquivalencePrinciple
      extended nongravitational gravitational) :
    extended.UniversalFreeFallIncludingSelfGravity :=
  strong.2.1

theorem extended_free_fall_violation_refutes_strong_equivalence
    (extended : ExtendedFreeFallContext Body Trial FallResult FallPlace)
    (nongravitational : LocalNongravitationalExperimentContext
      NExperiment NFrame NPlace NResult)
    (gravitational : LocalGravitationalExperimentContext
      GExperiment GFrame GPlace GResult)
    (violation : extended.ExtendedFreeFallViolation) :
    Not (StrongEquivalencePrinciple
      extended nongravitational gravitational) := by
  intro strong
  exact
    extended_free_fall_violation_refutes_universal_free_fall_including_self_gravity
      extended violation strong.2.1

theorem extended_free_fall_violation_refutes_nonvacuous_strong_equivalence
    (extended : ExtendedFreeFallContext Body Trial FallResult FallPlace)
    (nongravitational : LocalNongravitationalExperimentContext
      NExperiment NFrame NPlace NResult)
    (gravitational : LocalGravitationalExperimentContext
      GExperiment GFrame GPlace GResult)
    (violation : extended.ExtendedFreeFallViolation) :
    Not (NonvacuousStrongEquivalencePrinciple
      extended nongravitational gravitational) := by
  intro strong
  exact
    extended_free_fall_violation_refutes_nonvacuous_universal_free_fall_including_self_gravity
      extended violation strong.2.1

theorem local_gravitational_experiment_variation_refutes_strong_equivalence
    (extended : ExtendedFreeFallContext Body Trial FallResult FallPlace)
    (nongravitational : LocalNongravitationalExperimentContext
      NExperiment NFrame NPlace NResult)
    (gravitational : LocalGravitationalExperimentContext
      GExperiment GFrame GPlace GResult)
    (variation : gravitational.LocalGravitationalExperimentVariation) :
    Not (StrongEquivalencePrinciple
      extended nongravitational gravitational) := by
  intro strong
  exact local_gravitational_experiment_variation_refutes_invariance
    gravitational variation strong.2.2

theorem local_gravitational_experiment_variation_refutes_nonvacuous_strong_equivalence
    (extended : ExtendedFreeFallContext Body Trial FallResult FallPlace)
    (nongravitational : LocalNongravitationalExperimentContext
      NExperiment NFrame NPlace NResult)
    (gravitational : LocalGravitationalExperimentContext
      GExperiment GFrame GPlace GResult)
    (variation : gravitational.LocalGravitationalExperimentVariation) :
    Not (NonvacuousStrongEquivalencePrinciple
      extended nongravitational gravitational) := by
  intro strong
  exact local_gravitational_experiment_variation_refutes_nonvacuous_invariance
    gravitational variation strong.2.2

theorem einstein_equivalence_extends_to_strong_only_with_combined_free_fall_and_gravitational_scope
    (extended : ExtendedFreeFallContext Body Trial FallResult FallPlace)
    (nongravitational : LocalNongravitationalExperimentContext
      NExperiment NFrame NPlace NResult)
    (gravitational : LocalGravitationalExperimentContext
      GExperiment GFrame GPlace GResult)
    (einstein : EinsteinEquivalencePrinciple
      extended.freeFall nongravitational)
    (extendedLaw : extended.UniversalFreeFallIncludingSelfGravity)
    (gravitationalLaw :
      gravitational.LocalGravitationalExperimentInvariance) :
    StrongEquivalencePrinciple extended nongravitational gravitational :=
  ⟨einstein, extendedLaw, gravitationalLaw⟩

theorem universal_free_fall_and_comparison_scope_form_nonvacuous_extended_free_fall
    (context : ExtendedFreeFallContext Body Trial FallResult FallPlace)
    (law : context.UniversalFreeFallIncludingSelfGravity)
    (scope : context.ExtendedFreeFallComparisonScope) :
    context.NonvacuousUniversalFreeFallIncludingSelfGravity :=
  ⟨law, scope⟩

theorem gravitational_invariance_and_comparison_scope_form_nonvacuous_local_gravitational_invariance
    (context : LocalGravitationalExperimentContext
      GExperiment GFrame GPlace GResult)
    (law : context.LocalGravitationalExperimentInvariance)
    (scope : context.LocalGravitationalExperimentComparisonScope) :
    context.NonvacuousLocalGravitationalExperimentInvariance :=
  ⟨law, scope⟩

theorem nonvacuous_einstein_extended_free_fall_and_gravitational_invariance_form_nonvacuous_strong_equivalence
    (extended : ExtendedFreeFallContext Body Trial FallResult FallPlace)
    (nongravitational : LocalNongravitationalExperimentContext
      NExperiment NFrame NPlace NResult)
    (gravitational : LocalGravitationalExperimentContext
      GExperiment GFrame GPlace GResult)
    (einstein : NonvacuousEinsteinEquivalencePrinciple
      extended.freeFall nongravitational)
    (extendedLaw : extended.NonvacuousUniversalFreeFallIncludingSelfGravity)
    (gravitationalLaw :
      gravitational.NonvacuousLocalGravitationalExperimentInvariance) :
    NonvacuousStrongEquivalencePrinciple
      extended nongravitational gravitational :=
  ⟨einstein, extendedLaw, gravitationalLaw⟩

theorem nonvacuous_strong_equivalence_implies_strong_equivalence
    (extended : ExtendedFreeFallContext Body Trial FallResult FallPlace)
    (nongravitational : LocalNongravitationalExperimentContext
      NExperiment NFrame NPlace NResult)
    (gravitational : LocalGravitationalExperimentContext
      GExperiment GFrame GPlace GResult)
    (nonvacuous : NonvacuousStrongEquivalencePrinciple
      extended nongravitational gravitational) :
    StrongEquivalencePrinciple extended nongravitational gravitational :=
  ⟨nonvacuous_einstein_equivalence_implies_einstein_equivalence
      extended.freeFall nongravitational nonvacuous.1,
    nonvacuous.2.1.1, nonvacuous.2.2.1⟩

theorem nonvacuous_extended_free_fall_exhibits_test_massive_agreement
    (context : ExtendedFreeFallContext Body Trial FallResult FallPlace)
    (nonvacuous : context.NonvacuousUniversalFreeFallIncludingSelfGravity) :
    exists test massive trial place,
      test ≠ massive /\ context.testBody test /\
        context.selfGravitatingBody massive /\ context.trialAt trial place /\
          context.freeFallResult test trial =
            context.freeFallResult massive trial := by
  rcases nonvacuous.2 with
    ⟨test, massive, trial, place, distinct, testScope, massiveScope, trialAt⟩
  exact
    ⟨test, massive, trial, place, distinct, testScope, massiveScope, trialAt,
      nonvacuous.1 test massive trial place
        (Or.inl testScope) (Or.inr massiveScope) trialAt⟩

theorem nonvacuous_local_gravitational_invariance_exhibits_distinct_place_agreement
    (context : LocalGravitationalExperimentContext
      GExperiment GFrame GPlace GResult)
    (nonvacuous : context.NonvacuousLocalGravitationalExperimentInvariance) :
    exists experiment firstPlace secondPlace firstFrame secondFrame,
      firstPlace ≠ secondPlace /\
        context.gravitationalExperiment experiment /\
          context.localAt experiment firstPlace /\
            context.localAt experiment secondPlace /\
              context.freelyFallingFrameAt firstFrame firstPlace /\
                context.freelyFallingFrameAt secondFrame secondPlace /\
                  context.experimentResult experiment firstFrame firstPlace =
                    context.experimentResult experiment secondFrame secondPlace := by
  rcases nonvacuous.2 with
    ⟨experiment, firstPlace, secondPlace, firstFrame, secondFrame,
      distinct, gravitational, firstLocal, secondLocal, firstFalling,
      secondFalling⟩
  exact
    ⟨experiment, firstPlace, secondPlace, firstFrame, secondFrame,
      distinct, gravitational, firstLocal, secondLocal, firstFalling,
      secondFalling,
      nonvacuous.1 experiment firstPlace secondPlace firstFrame secondFrame
        gravitational firstLocal secondLocal firstFalling secondFalling⟩

namespace Countermodels

inductive TestBody where
  | testA | testB | massiveA | massiveB | controlTest | controlMassive
deriving DecidableEq

inductive TestTrial where
  | selected | control
deriving DecidableEq

inductive TestFallResult where
  | common | anomalous | control
deriving DecidableEq

inductive TestExperiment where
  | nongravitational | gravitational | control
deriving DecidableEq

inductive TestFrame where
  | first | second | control
deriving DecidableEq

inductive TestPlace where
  | here | there | control
deriving DecidableEq

inductive TestResult where
  | stable | changed | control
deriving DecidableEq

def testBodyFreeFall :
    FreeFallContext TestBody TestTrial TestFallResult TestPlace where
  testBody
    | .testA | .testB | .controlTest => True
    | .massiveA | .massiveB | .controlMassive => False
  trialAt
    | .selected, .here => True
    | .control, .control => True
    | _, _ => False
  freeFallResult
    | .massiveB, _ => .anomalous
    | _, .selected => .common
    | _, .control => .control

def einsteinButNotStrongFreeFall :
    ExtendedFreeFallContext TestBody TestTrial TestFallResult TestPlace where
  freeFall := testBodyFreeFall
  selfGravitatingBody
    | .massiveA | .massiveB | .controlMassive => True
    | .testA | .testB | .controlTest => False

def einsteinNongravitationalLocal :
    LocalNongravitationalExperimentContext
      TestExperiment TestFrame TestPlace TestResult where
  nongravitationalExperiment
    | .nongravitational => True
    | .gravitational => False
    | .control => True
  localAt
    | .nongravitational, .here => True
    | .nongravitational, .there => True
    | .control, .control => True
    | _, _ => False
  freelyFallingFrameAt
    | .first, .here => True
    | .second, .here => True
    | .first, .there => True
    | .second, .there => True
    | .control, .control => True
    | _, _ => False
  relativelyUniformAt
    | .first, .first, .here => True
    | .first, .second, .here => True
    | .second, .first, .here => True
    | .second, .second, .here => True
    | .first, .first, .there => True
    | .first, .second, .there => True
    | .second, .first, .there => True
    | .second, .second, .there => True
    | .control, .control, .control => True
    | _, _, _ => False
  experimentResult
    | .control, _, .control => .control
    | _, _, _ => .stable

def einsteinButNotStrongLocal :
    LocalGravitationalExperimentContext
      TestExperiment TestFrame TestPlace TestResult where
  gravitationalExperiment
    | .nongravitational => False
    | .gravitational => True
    | .control => True
  localAt
    | .gravitational, .here => True
    | .gravitational, .there => True
    | .control, .control => True
    | _, _ => False
  freelyFallingFrameAt
    | .first, .here => True
    | .second, .here => True
    | .first, .there => True
    | .second, .there => True
    | .control, .control => True
    | _, _ => False
  experimentResult
    | .gravitational, _, .there => .changed
    | .control, _, .control => .control
    | _, _, _ => .stable

theorem test_body_free_fall_is_universal :
    testBodyFreeFall.WeakEquivalencePrinciple := by
  intro first second trial place firstTest secondTest trialAt
  cases first <;> cases second <;> cases trial <;>
    simp_all [testBodyFreeFall]

theorem nongravitational_results_are_locally_lorentz_invariant :
    einsteinNongravitationalLocal.LocalLorentzInvariance := by
  intro experiment place firstFrame secondFrame nongrav localized
    firstFalling secondFalling relativelyUniform
  cases experiment <;> cases place <;>
    simp_all [einsteinNongravitationalLocal]

theorem nongravitational_results_are_locally_position_invariant :
    einsteinNongravitationalLocal.LocalPositionInvariance := by
  intro experiment firstPlace secondPlace frame nongrav
    firstLocal secondLocal firstFalling secondFalling
  cases experiment <;> cases firstPlace <;> cases secondPlace <;>
    simp_all [einsteinNongravitationalLocal]

theorem finite_model_realizes_nonvacuous_einstein_equivalence :
    NonvacuousEinsteinEquivalencePrinciple
      testBodyFreeFall einsteinNongravitationalLocal := by
  refine ⟨?_, ?_, ?_⟩
  · exact
      ⟨test_body_free_fall_is_universal,
        ⟨.testA, .testB, .selected, .here, by decide,
          trivial, trivial, trivial⟩⟩
  · exact
      ⟨nongravitational_results_are_locally_lorentz_invariant,
        ⟨.nongravitational, .here, .first, .second, by decide,
          trivial, trivial, trivial, trivial, trivial⟩⟩
  · exact
      ⟨nongravitational_results_are_locally_position_invariant,
        ⟨.nongravitational, .here, .there, .first, by decide,
          trivial, trivial, trivial, trivial, trivial⟩⟩

theorem finite_model_realizes_local_gravitational_experiment_variation :
    einsteinButNotStrongLocal.LocalGravitationalExperimentVariation :=
  ⟨.gravitational, .here, .there, .first, .second, by decide,
    trivial, trivial, trivial, trivial, trivial, by decide⟩

theorem equivalence_roles_distinguish_bodies_trials_experiments_frames_places_and_controls :
    testBodyFreeFall.testBody .testA /\
      testBodyFreeFall.testBody .controlTest /\
        ¬testBodyFreeFall.testBody .massiveA /\
          testBodyFreeFall.trialAt .selected .here /\
            ¬testBodyFreeFall.trialAt .selected .control /\
              testBodyFreeFall.trialAt .control .control /\
                testBodyFreeFall.freeFallResult .controlTest .control =
                    .control /\
                  einsteinButNotStrongFreeFall.selfGravitatingBody
                      .controlMassive /\
                    einsteinNongravitationalLocal.localAt
                        .nongravitational .here /\
                      ¬einsteinNongravitationalLocal.localAt
                          .nongravitational .control /\
                        einsteinNongravitationalLocal.freelyFallingFrameAt
                            .control .control /\
                          einsteinNongravitationalLocal.experimentResult
                              .control .control .control = .control /\
                            einsteinButNotStrongLocal.gravitationalExperiment
                                .control /\
                              einsteinButNotStrongLocal.experimentResult
                                .control .control .control = .control := by
  simp [testBodyFreeFall, einsteinButNotStrongFreeFall,
    einsteinNongravitationalLocal, einsteinButNotStrongLocal]

theorem einstein_equivalence_can_hold_without_strong_equivalence :
    EinsteinEquivalencePrinciple
        testBodyFreeFall einsteinNongravitationalLocal /\
      Not (StrongEquivalencePrinciple
        einsteinButNotStrongFreeFall einsteinNongravitationalLocal
          einsteinButNotStrongLocal) := by
  constructor
  · exact nonvacuous_einstein_equivalence_implies_einstein_equivalence
      testBodyFreeFall einsteinNongravitationalLocal
        finite_model_realizes_nonvacuous_einstein_equivalence
  · exact local_gravitational_experiment_variation_refutes_strong_equivalence
      einsteinButNotStrongFreeFall einsteinNongravitationalLocal
        einsteinButNotStrongLocal
          finite_model_realizes_local_gravitational_experiment_variation

theorem local_gravitational_variation_can_preserve_einstein_equivalence :
    EinsteinEquivalencePrinciple
        testBodyFreeFall einsteinNongravitationalLocal /\
      einsteinButNotStrongLocal.LocalGravitationalExperimentVariation /\
        Not (StrongEquivalencePrinciple
          einsteinButNotStrongFreeFall einsteinNongravitationalLocal
            einsteinButNotStrongLocal) :=
  ⟨einstein_equivalence_can_hold_without_strong_equivalence.1,
    finite_model_realizes_local_gravitational_experiment_variation,
    einstein_equivalence_can_hold_without_strong_equivalence.2⟩

def gravitationalVariationWithoutExtendedFreeFallViolation :
    ExtendedFreeFallContext TestBody TestTrial TestFallResult TestPlace :=
  { einsteinButNotStrongFreeFall with
    freeFall :=
      { testBodyFreeFall with freeFallResult := fun _ _ => .common } }

theorem local_gravitational_variation_does_not_imply_extended_free_fall_violation :
    einsteinButNotStrongLocal.LocalGravitationalExperimentVariation /\
      Not (gravitationalVariationWithoutExtendedFreeFallViolation
        |>.ExtendedFreeFallViolation) := by
  refine ⟨finite_model_realizes_local_gravitational_experiment_variation, ?_⟩
  rintro ⟨test, massive, trial, place, distinct, testScope, massiveScope,
    trialAt, unequal⟩
  exact unequal rfl

def extendedFreeFallViolationWithoutGravitationalVariation :
    LocalGravitationalExperimentContext
      TestExperiment TestFrame TestPlace TestResult :=
  { einsteinButNotStrongLocal with experimentResult := fun _ _ _ => .stable }

theorem extended_free_fall_violation_does_not_imply_local_gravitational_variation :
    einsteinButNotStrongFreeFall.ExtendedFreeFallViolation /\
      Not (extendedFreeFallViolationWithoutGravitationalVariation
        |>.LocalGravitationalExperimentVariation) := by
  constructor
  · exact ⟨.testA, .massiveB, .selected, .here, by decide,
      trivial, trivial, trivial, by decide⟩
  · rintro ⟨experiment, firstPlace, secondPlace, firstFrame, secondFrame,
      distinct, gravitational, firstLocal, secondLocal, firstFalling,
      secondFalling, unequal⟩
    exact unequal rfl

def emptyLocalExperimentScope :
    LocalNongravitationalExperimentContext
      TestExperiment TestFrame TestPlace TestResult :=
  { einsteinNongravitationalLocal with
    nongravitationalExperiment := fun _ => False }

theorem local_invariance_laws_can_hold_on_an_empty_experiment_scope :
    emptyLocalExperimentScope.LocalLorentzInvariance /\
      emptyLocalExperimentScope.LocalPositionInvariance /\
        Not emptyLocalExperimentScope.LocalLorentzComparisonScope /\
          Not emptyLocalExperimentScope.LocalPositionComparisonScope := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro experiment place firstFrame secondFrame nongrav
    exact False.elim nongrav
  · intro experiment firstPlace secondPlace frame nongrav
    exact False.elim nongrav
  · rintro ⟨experiment, place, firstFrame, secondFrame, distinct,
      nongrav, localized, firstFalling, secondFalling, uniform⟩
    exact nongrav
  · rintro ⟨experiment, firstPlace, secondPlace, frame,
      distinct, nongrav, firstLocal, secondLocal, firstFalling, secondFalling⟩
    exact nongrav

def singletonLocalComparisonScopes :
    LocalNongravitationalExperimentContext
      TestExperiment TestFrame TestPlace TestResult :=
  { einsteinNongravitationalLocal with
    localAt := fun _ place => place = .here
    freelyFallingFrameAt := fun frame _ => frame = .first }

theorem local_invariance_laws_with_one_experiment_need_not_supply_comparison_scopes :
    singletonLocalComparisonScopes.LocalLorentzInvariance /\
      singletonLocalComparisonScopes.LocalPositionInvariance /\
        (exists experiment place frame,
          singletonLocalComparisonScopes.nongravitationalExperiment experiment /\
            singletonLocalComparisonScopes.localAt experiment place /\
              singletonLocalComparisonScopes.freelyFallingFrameAt frame place) /\
          Not singletonLocalComparisonScopes.LocalLorentzComparisonScope /\
            Not singletonLocalComparisonScopes.LocalPositionComparisonScope := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro experiment place firstFrame secondFrame nongrav localized
      firstFalling secondFalling uniform
    cases experiment <;> cases place <;>
      simp_all [singletonLocalComparisonScopes,
        einsteinNongravitationalLocal]
  · intro experiment firstPlace secondPlace frame nongrav
      firstLocal secondLocal firstFalling secondFalling
    cases experiment <;> cases firstPlace <;> cases secondPlace <;>
      simp_all [singletonLocalComparisonScopes,
        einsteinNongravitationalLocal]
  · exact ⟨.nongravitational, .here, .first, trivial, rfl, rfl⟩
  · rintro ⟨experiment, place, firstFrame, secondFrame, distinct,
      nongrav, localized, firstFalling, secondFalling, uniform⟩
    have firstEq : firstFrame = .first := by
      simpa [singletonLocalComparisonScopes] using firstFalling
    have secondEq : secondFrame = .first := by
      simpa [singletonLocalComparisonScopes] using secondFalling
    exact distinct (firstEq.trans secondEq.symm)
  · rintro ⟨experiment, firstPlace, secondPlace, frame,
      distinct, nongrav, firstLocal, secondLocal, firstFalling, secondFalling⟩
    have firstEq : firstPlace = .here := by
      simpa [singletonLocalComparisonScopes] using firstLocal
    have secondEq : secondPlace = .here := by
      simpa [singletonLocalComparisonScopes] using secondLocal
    exact distinct (firstEq.trans secondEq.symm)

def weakButNotEinsteinLocal :
    LocalNongravitationalExperimentContext
      TestExperiment TestFrame TestPlace TestResult :=
  { einsteinNongravitationalLocal with
    experimentResult := fun experiment frame _ =>
      match experiment, frame with
      | .nongravitational, .first => .stable
      | .nongravitational, .second => .changed
      | .nongravitational, .control => .stable
      | .gravitational, _ => .stable
      | .control, _ => .control }

theorem weak_equivalence_does_not_imply_einstein_equivalence :
    testBodyFreeFall.WeakEquivalencePrinciple /\
      Not (EinsteinEquivalencePrinciple
        testBodyFreeFall weakButNotEinsteinLocal) := by
  refine ⟨test_body_free_fall_is_universal, ?_⟩
  intro einstein
  have equality :=
    einstein.2.1 .nongravitational .here .first .second
      trivial trivial trivial trivial trivial
  cases equality

def vacuousWeakEquivalence :
    FreeFallContext TestBody TestTrial TestFallResult TestPlace :=
  { testBodyFreeFall with testBody := fun _ => False }

theorem conditional_weak_equivalence_can_hold_on_an_empty_scope :
    vacuousWeakEquivalence.WeakEquivalencePrinciple /\
      Not vacuousWeakEquivalence.WeakEquivalenceScopeInhabited /\
        Not vacuousWeakEquivalence.NonvacuousWeakEquivalencePrinciple := by
  refine ⟨?_, ?_, ?_⟩
  · intro first second trial place firstTest
    exact False.elim firstTest
  · rintro ⟨first, second, trial, place, distinct,
      firstTest, secondTest, trialAt⟩
    exact firstTest
  · intro nonvacuous
    exact nonvacuous.2.choose_spec.choose_spec.choose_spec.choose_spec.2.1

def singletonWeakEquivalence :
    FreeFallContext TestBody TestTrial TestFallResult TestPlace :=
  { testBodyFreeFall with testBody := fun body => body = .testA }

theorem conditional_weak_equivalence_can_hold_on_a_singleton_scope :
    singletonWeakEquivalence.WeakEquivalencePrinciple /\
      Not singletonWeakEquivalence.WeakEquivalenceScopeInhabited /\
        Not singletonWeakEquivalence.NonvacuousWeakEquivalencePrinciple := by
  have noComparison :
      Not singletonWeakEquivalence.WeakEquivalenceScopeInhabited := by
    rintro ⟨first, second, trial, place, distinct,
      firstTest, secondTest, trialAt⟩
    exact distinct (firstTest.trans secondTest.symm)
  refine ⟨?_, noComparison, fun nonvacuous => noComparison nonvacuous.2⟩
  intro first second trial place firstTest secondTest trialAt
  subst first
  subst second
  rfl

def separateClassUniversality :
    ExtendedFreeFallContext TestBody TestTrial TestFallResult TestPlace :=
  { einsteinButNotStrongFreeFall with
    freeFall :=
      { testBodyFreeFall with
        freeFallResult := fun body _ =>
          match body with
          | .testA | .testB | .controlTest => .common
          | .massiveA | .massiveB | .controlMassive => .anomalous } }

theorem separate_within_class_universality_does_not_supply_strong_equivalence :
    separateClassUniversality.freeFall.WeakEquivalencePrinciple /\
      separateClassUniversality.SelfGravitatingFreeFallUniversality /\
        Not separateClassUniversality.UniversalFreeFallIncludingSelfGravity /\
          Not (StrongEquivalencePrinciple
            separateClassUniversality einsteinNongravitationalLocal
              extendedFreeFallViolationWithoutGravitationalVariation) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro first second trial place firstTest secondTest trialAt
    cases first <;> cases second <;>
      simp_all [separateClassUniversality, testBodyFreeFall]
  · intro first second trial place firstMassive secondMassive trialAt
    cases first <;> cases second <;>
      simp_all [separateClassUniversality, einsteinButNotStrongFreeFall,
        ExtendedFreeFallContext.freeFallResult]
  · intro extended
    have equality := extended .testA .massiveA .selected .here
      (Or.inl trivial) (Or.inr trivial) trivial
    cases equality
  · intro strong
    have equality := strong.2.1 .testA .massiveA .selected .here
      (Or.inl trivial) (Or.inr trivial) trivial
    cases equality

def fullyNonvacuousStrongFreeFall :
    ExtendedFreeFallContext TestBody TestTrial TestFallResult TestPlace :=
  { einsteinButNotStrongFreeFall with
    freeFall :=
      { testBodyFreeFall with freeFallResult := fun _ _ => .common } }

def fullyNonvacuousStrongLocal :
    LocalGravitationalExperimentContext
      TestExperiment TestFrame TestPlace TestResult :=
  { einsteinButNotStrongLocal with experimentResult := fun _ _ _ => .stable }

theorem finite_model_realizes_nonvacuous_strong_equivalence :
    NonvacuousStrongEquivalencePrinciple
      fullyNonvacuousStrongFreeFall einsteinNongravitationalLocal
        fullyNonvacuousStrongLocal := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, finite_model_realizes_nonvacuous_einstein_equivalence.2.1,
      finite_model_realizes_nonvacuous_einstein_equivalence.2.2⟩
    exact ⟨by
        intro first second trial place firstTest secondTest trialAt
        rfl,
      ⟨.testA, .testB, .selected, .here, by decide,
        trivial, trivial, trivial⟩⟩
  · exact ⟨by
        intro first second trial place firstScope secondScope trialAt
        rfl,
      ⟨.testA, .massiveA, .selected, .here, by decide,
        trivial, trivial, trivial⟩⟩
  · exact ⟨by
        intro experiment firstPlace secondPlace firstFrame secondFrame
          gravitational firstLocal secondLocal firstFalling secondFalling
        rfl,
      ⟨.gravitational, .here, .there, .first, .second, by decide,
        trivial, trivial, trivial, trivial, trivial⟩⟩

def vacuousStrongFreeFall :
    ExtendedFreeFallContext TestBody TestTrial TestFallResult TestPlace :=
  { fullyNonvacuousStrongFreeFall with selfGravitatingBody := fun _ => False }

def vacuousStrongLocal :
    LocalGravitationalExperimentContext
      TestExperiment TestFrame TestPlace TestResult :=
  { fullyNonvacuousStrongLocal with gravitationalExperiment := fun _ => False }

theorem strong_equivalence_laws_can_hold_without_massive_body_or_gravitational_experiment_scopes :
    StrongEquivalencePrinciple
        vacuousStrongFreeFall einsteinNongravitationalLocal vacuousStrongLocal /\
      Not vacuousStrongFreeFall.ExtendedFreeFallComparisonScope /\
        Not vacuousStrongLocal.LocalGravitationalExperimentComparisonScope /\
          Not (NonvacuousStrongEquivalencePrinciple
            vacuousStrongFreeFall einsteinNongravitationalLocal
              vacuousStrongLocal) := by
  have noExtendedScope :
      Not vacuousStrongFreeFall.ExtendedFreeFallComparisonScope := by
    rintro ⟨test, massive, trial, place, distinct, testScope,
      massiveScope, trialAt⟩
    exact massiveScope
  have noGravitationalScope :
      Not vacuousStrongLocal.LocalGravitationalExperimentComparisonScope := by
    rintro ⟨experiment, firstPlace, secondPlace, firstFrame, secondFrame,
      distinct, gravitational, firstLocal, secondLocal, firstFalling,
      secondFalling⟩
    exact gravitational
  refine ⟨?_, noExtendedScope, noGravitationalScope, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · exact ⟨by
          intro first second trial place firstTest secondTest trialAt
          rfl,
        nongravitational_results_are_locally_lorentz_invariant,
        nongravitational_results_are_locally_position_invariant⟩
    · intro first second trial place firstScope secondScope trialAt
      rcases firstScope with firstTest | firstMassive
      · rcases secondScope with secondTest | secondMassive
        · rfl
        · exact False.elim secondMassive
      · exact False.elim firstMassive
    · intro experiment firstPlace secondPlace firstFrame secondFrame
        gravitational
      exact False.elim gravitational
  · intro nonvacuous
    exact noExtendedScope nonvacuous.2.1.2

theorem nonvacuous_weak_equivalence_can_coexist_with_extended_free_fall_violation :
    testBodyFreeFall.NonvacuousWeakEquivalencePrinciple /\
      einsteinButNotStrongFreeFall.ExtendedFreeFallViolation :=
  ⟨finite_model_realizes_nonvacuous_einstein_equivalence.1,
    ⟨.testA, .massiveB, .selected, .here, by decide,
      trivial, trivial, trivial, by decide⟩⟩

end Countermodels

end PhysicsLogic.Paradigm.EquivalencePrinciples
