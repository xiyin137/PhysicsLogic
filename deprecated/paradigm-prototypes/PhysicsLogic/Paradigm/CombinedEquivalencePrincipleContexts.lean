/-!
# Archived Combined Equivalence-Principle Contexts

This former active module put test and self-gravitating bodies in one
free-fall context and put nongravitational and gravitational experiments in
one local-experiment context. It remains executable historical material; the
active module now gives each clause an exact context and composes principles
across explicitly independent physical scopes.

Test-body and self-gravitating-body free fall belong to one semantic context.
Local nongravitational and gravitational experiments belong to another.
Einstein and strong equivalence are compositions of those independently
meaningful clauses; a paper using only one clause need not invent the other
context.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.EquivalencePrinciples

universe
  uBody uTrial uFallResult uExperiment uFrame uPlace uResult

/-- Physical semantics used by weak and extended free-fall principles. -/
structure FreeFallContext
    (Body : Type uBody) (Trial : Type uTrial)
    (FallResult : Type uFallResult) (Place : Type uPlace) where
  testBody : Body → Prop
  selfGravitatingBody : Body → Prop
  trialAt : Trial → Place → Prop
  freeFallResult : Body → Trial → FallResult

/-- Physical semantics used by local Lorentz, position, and gravitational tests. -/
structure LocalExperimentContext
    (Experiment : Type uExperiment) (Frame : Type uFrame)
    (Place : Type uPlace) (Result : Type uResult) where
  nongravitationalExperiment : Experiment → Prop
  gravitationalExperiment : Experiment → Prop
  localAt : Experiment → Place → Prop
  freelyFallingFrameAt : Frame → Place → Prop
  relativelyUniformAt : Frame → Frame → Place → Prop
  experimentResult : Experiment → Frame → Place → Result

variable
  {Body : Type uBody} {Trial : Type uTrial}
  {FallResult : Type uFallResult}
  {Experiment : Type uExperiment} {Frame : Type uFrame}
  {Place : Type uPlace} {Result : Type uResult}

namespace FreeFallContext

def WeakEquivalencePrinciple
    (context : FreeFallContext Body Trial FallResult Place) : Prop :=
  ∀ first second trial place,
    context.testBody first →
      context.testBody second →
        context.trialAt trial place →
          context.freeFallResult first trial =
            context.freeFallResult second trial

/-- An actual trial compares two distinct test bodies. -/
def WeakEquivalenceScopeInhabited
    (context : FreeFallContext Body Trial FallResult Place) : Prop :=
  ∃ first second trial place,
    first ≠ second ∧
      context.testBody first ∧
        context.testBody second ∧ context.trialAt trial place

def NonvacuousWeakEquivalencePrinciple
    (context : FreeFallContext Body Trial FallResult Place) : Prop :=
  context.WeakEquivalencePrinciple ∧
    context.WeakEquivalenceScopeInhabited

def SelfGravitatingFreeFallUniversality
    (context : FreeFallContext Body Trial FallResult Place) : Prop :=
  ∀ first second trial place,
    context.selfGravitatingBody first →
      context.selfGravitatingBody second →
        context.trialAt trial place →
          context.freeFallResult first trial =
            context.freeFallResult second trial

def InExtendedFreeFallScope
    (context : FreeFallContext Body Trial FallResult Place)
    (body : Body) : Prop :=
  context.testBody body ∨ context.selfGravitatingBody body

/-- Universality over the combined test-body and self-gravitating-body scope. -/
def UniversalFreeFallIncludingSelfGravity
    (context : FreeFallContext Body Trial FallResult Place) : Prop :=
  ∀ first second trial place,
    context.InExtendedFreeFallScope first →
      context.InExtendedFreeFallScope second →
        context.trialAt trial place →
          context.freeFallResult first trial =
            context.freeFallResult second trial

/-- One common trial compares a distinct test and self-gravitating body. -/
def ExtendedFreeFallComparisonScope
    (context : FreeFallContext Body Trial FallResult Place) : Prop :=
  ∃ test massive trial place,
    test ≠ massive ∧
      context.testBody test ∧
        context.selfGravitatingBody massive ∧
          context.trialAt trial place

def NonvacuousUniversalFreeFallIncludingSelfGravity
    (context : FreeFallContext Body Trial FallResult Place) : Prop :=
  context.UniversalFreeFallIncludingSelfGravity ∧
    context.ExtendedFreeFallComparisonScope

/-- A witnessed mismatch across the test and self-gravitating scopes. -/
def ExtendedFreeFallViolation
    (context : FreeFallContext Body Trial FallResult Place) : Prop :=
  ∃ test massive trial place,
    test ≠ massive ∧
      context.testBody test ∧
        context.selfGravitatingBody massive ∧
          context.trialAt trial place ∧
            context.freeFallResult test trial ≠
              context.freeFallResult massive trial

end FreeFallContext

namespace LocalExperimentContext

def LocalLorentzInvariance
    (context : LocalExperimentContext Experiment Frame Place Result) : Prop :=
  ∀ experiment place firstFrame secondFrame,
    context.nongravitationalExperiment experiment →
      context.localAt experiment place →
        context.freelyFallingFrameAt firstFrame place →
          context.freelyFallingFrameAt secondFrame place →
            context.relativelyUniformAt firstFrame secondFrame place →
              context.experimentResult experiment firstFrame place =
                context.experimentResult experiment secondFrame place

def LocalLorentzComparisonScope
    (context : LocalExperimentContext Experiment Frame Place Result) : Prop :=
  ∃ experiment place firstFrame secondFrame,
    firstFrame ≠ secondFrame ∧
      context.nongravitationalExperiment experiment ∧
        context.localAt experiment place ∧
          context.freelyFallingFrameAt firstFrame place ∧
            context.freelyFallingFrameAt secondFrame place ∧
              context.relativelyUniformAt firstFrame secondFrame place

def NonvacuousLocalLorentzInvariance
    (context : LocalExperimentContext Experiment Frame Place Result) : Prop :=
  context.LocalLorentzInvariance ∧ context.LocalLorentzComparisonScope

def LocalPositionInvariance
    (context : LocalExperimentContext Experiment Frame Place Result) : Prop :=
  ∀ experiment firstPlace secondPlace firstFrame secondFrame,
    context.nongravitationalExperiment experiment →
      context.localAt experiment firstPlace →
        context.localAt experiment secondPlace →
          context.freelyFallingFrameAt firstFrame firstPlace →
            context.freelyFallingFrameAt secondFrame secondPlace →
              context.experimentResult experiment firstFrame firstPlace =
                context.experimentResult experiment secondFrame secondPlace

def LocalPositionComparisonScope
    (context : LocalExperimentContext Experiment Frame Place Result) : Prop :=
  ∃ experiment firstPlace secondPlace firstFrame secondFrame,
    firstPlace ≠ secondPlace ∧
      context.nongravitationalExperiment experiment ∧
        context.localAt experiment firstPlace ∧
          context.localAt experiment secondPlace ∧
            context.freelyFallingFrameAt firstFrame firstPlace ∧
              context.freelyFallingFrameAt secondFrame secondPlace

def NonvacuousLocalPositionInvariance
    (context : LocalExperimentContext Experiment Frame Place Result) : Prop :=
  context.LocalPositionInvariance ∧ context.LocalPositionComparisonScope

def LocalGravitationalExperimentInvariance
    (context : LocalExperimentContext Experiment Frame Place Result) : Prop :=
  ∀ experiment firstPlace secondPlace firstFrame secondFrame,
    context.gravitationalExperiment experiment →
      context.localAt experiment firstPlace →
        context.localAt experiment secondPlace →
          context.freelyFallingFrameAt firstFrame firstPlace →
            context.freelyFallingFrameAt secondFrame secondPlace →
              context.experimentResult experiment firstFrame firstPlace =
                context.experimentResult experiment secondFrame secondPlace

def LocalGravitationalExperimentComparisonScope
    (context : LocalExperimentContext Experiment Frame Place Result) : Prop :=
  ∃ experiment firstPlace secondPlace firstFrame secondFrame,
    firstPlace ≠ secondPlace ∧
      context.gravitationalExperiment experiment ∧
        context.localAt experiment firstPlace ∧
          context.localAt experiment secondPlace ∧
            context.freelyFallingFrameAt firstFrame firstPlace ∧
              context.freelyFallingFrameAt secondFrame secondPlace

def NonvacuousLocalGravitationalExperimentInvariance
    (context : LocalExperimentContext Experiment Frame Place Result) : Prop :=
  context.LocalGravitationalExperimentInvariance ∧
    context.LocalGravitationalExperimentComparisonScope

/-- A witnessed place dependence of one local gravitational experiment. -/
def LocalGravitationalExperimentVariation
    (context : LocalExperimentContext Experiment Frame Place Result) : Prop :=
  ∃ experiment firstPlace secondPlace firstFrame secondFrame,
    firstPlace ≠ secondPlace ∧
      context.gravitationalExperiment experiment ∧
        context.localAt experiment firstPlace ∧
          context.localAt experiment secondPlace ∧
            context.freelyFallingFrameAt firstFrame firstPlace ∧
              context.freelyFallingFrameAt secondFrame secondPlace ∧
                context.experimentResult experiment firstFrame firstPlace ≠
                  context.experimentResult experiment secondFrame secondPlace

end LocalExperimentContext

/-- Weak equivalence plus local Lorentz and local position invariance. -/
def EinsteinEquivalencePrinciple
    (freeFall : FreeFallContext Body Trial FallResult Place)
    (localContext : LocalExperimentContext Experiment Frame Place Result) : Prop :=
  freeFall.WeakEquivalencePrinciple ∧
    localContext.LocalLorentzInvariance ∧
      localContext.LocalPositionInvariance

def NonvacuousEinsteinEquivalencePrinciple
    (freeFall : FreeFallContext Body Trial FallResult Place)
    (localContext : LocalExperimentContext Experiment Frame Place Result) : Prop :=
  freeFall.NonvacuousWeakEquivalencePrinciple ∧
    localContext.NonvacuousLocalLorentzInvariance ∧
      localContext.NonvacuousLocalPositionInvariance

/-- Einstein equivalence plus the two self-gravity extensions. -/
def StrongEquivalencePrinciple
    (freeFall : FreeFallContext Body Trial FallResult Place)
    (localContext : LocalExperimentContext Experiment Frame Place Result) : Prop :=
  EinsteinEquivalencePrinciple freeFall localContext ∧
    freeFall.UniversalFreeFallIncludingSelfGravity ∧
      localContext.LocalGravitationalExperimentInvariance

def NonvacuousStrongEquivalencePrinciple
    (freeFall : FreeFallContext Body Trial FallResult Place)
    (localContext : LocalExperimentContext Experiment Frame Place Result) : Prop :=
  NonvacuousEinsteinEquivalencePrinciple freeFall localContext ∧
    freeFall.NonvacuousUniversalFreeFallIncludingSelfGravity ∧
      localContext.NonvacuousLocalGravitationalExperimentInvariance

theorem weak_lorentz_and_position_principles_form_einstein_equivalence
    (freeFall : FreeFallContext Body Trial FallResult Place)
    (localContext : LocalExperimentContext Experiment Frame Place Result)
    (weak : freeFall.WeakEquivalencePrinciple)
    (lorentz : localContext.LocalLorentzInvariance)
    (position : localContext.LocalPositionInvariance) :
    EinsteinEquivalencePrinciple freeFall localContext :=
  ⟨weak, lorentz, position⟩

theorem lorentz_invariance_and_comparison_scope_form_nonvacuous_local_lorentz_invariance
    (context : LocalExperimentContext Experiment Frame Place Result)
    (law : context.LocalLorentzInvariance)
    (scope : context.LocalLorentzComparisonScope) :
    context.NonvacuousLocalLorentzInvariance :=
  ⟨law, scope⟩

theorem position_invariance_and_comparison_scope_form_nonvacuous_local_position_invariance
    (context : LocalExperimentContext Experiment Frame Place Result)
    (law : context.LocalPositionInvariance)
    (scope : context.LocalPositionComparisonScope) :
    context.NonvacuousLocalPositionInvariance :=
  ⟨law, scope⟩

theorem nonvacuous_weak_lorentz_and_position_principles_form_nonvacuous_einstein_equivalence
    (freeFall : FreeFallContext Body Trial FallResult Place)
    (localContext : LocalExperimentContext Experiment Frame Place Result)
    (weak : freeFall.NonvacuousWeakEquivalencePrinciple)
    (lorentz : localContext.NonvacuousLocalLorentzInvariance)
    (position : localContext.NonvacuousLocalPositionInvariance) :
    NonvacuousEinsteinEquivalencePrinciple freeFall localContext :=
  ⟨weak, lorentz, position⟩

theorem nonvacuous_einstein_equivalence_implies_einstein_equivalence
    (freeFall : FreeFallContext Body Trial FallResult Place)
    (localContext : LocalExperimentContext Experiment Frame Place Result)
    (nonvacuous :
      NonvacuousEinsteinEquivalencePrinciple freeFall localContext) :
    EinsteinEquivalencePrinciple freeFall localContext :=
  ⟨nonvacuous.1.1, nonvacuous.2.1.1, nonvacuous.2.2.1⟩

theorem weak_equivalence_and_inhabited_scope_form_nonvacuous_weak_equivalence
    (context : FreeFallContext Body Trial FallResult Place)
    (weak : context.WeakEquivalencePrinciple)
    (inhabited : context.WeakEquivalenceScopeInhabited) :
    context.NonvacuousWeakEquivalencePrinciple :=
  ⟨weak, inhabited⟩

theorem nonvacuous_weak_equivalence_implies_weak_equivalence
    (context : FreeFallContext Body Trial FallResult Place)
    (nonvacuous : context.NonvacuousWeakEquivalencePrinciple) :
    context.WeakEquivalencePrinciple :=
  nonvacuous.1

theorem nonvacuous_weak_equivalence_exhibits_distinct_equal_fall
    (context : FreeFallContext Body Trial FallResult Place)
    (nonvacuous : context.NonvacuousWeakEquivalencePrinciple) :
    ∃ first second trial place,
      first ≠ second ∧ context.testBody first ∧ context.testBody second ∧
        context.trialAt trial place ∧
          context.freeFallResult first trial =
            context.freeFallResult second trial := by
  rcases nonvacuous.2 with
    ⟨first, second, trial, place, distinct, firstTest, secondTest, trialAt⟩
  exact
    ⟨first, second, trial, place, distinct, firstTest, secondTest, trialAt,
      nonvacuous.1 first second trial place firstTest secondTest trialAt⟩

theorem nonvacuous_local_lorentz_invariance_exhibits_distinct_frame_agreement
    (context : LocalExperimentContext Experiment Frame Place Result)
    (nonvacuous : context.NonvacuousLocalLorentzInvariance) :
    ∃ experiment place firstFrame secondFrame,
      firstFrame ≠ secondFrame ∧
        context.nongravitationalExperiment experiment ∧
          context.localAt experiment place ∧
            context.freelyFallingFrameAt firstFrame place ∧
              context.freelyFallingFrameAt secondFrame place ∧
                context.relativelyUniformAt firstFrame secondFrame place ∧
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
    (context : LocalExperimentContext Experiment Frame Place Result)
    (nonvacuous : context.NonvacuousLocalPositionInvariance) :
    ∃ experiment firstPlace secondPlace firstFrame secondFrame,
      firstPlace ≠ secondPlace ∧
        context.nongravitationalExperiment experiment ∧
          context.localAt experiment firstPlace ∧
            context.localAt experiment secondPlace ∧
              context.freelyFallingFrameAt firstFrame firstPlace ∧
                context.freelyFallingFrameAt secondFrame secondPlace ∧
                  context.experimentResult experiment firstFrame firstPlace =
                    context.experimentResult experiment secondFrame secondPlace := by
  rcases nonvacuous.2 with
    ⟨experiment, firstPlace, secondPlace, firstFrame, secondFrame,
      distinct, nongrav, firstLocal, secondLocal, firstFalling,
      secondFalling⟩
  exact
    ⟨experiment, firstPlace, secondPlace, firstFrame, secondFrame,
      distinct, nongrav, firstLocal, secondLocal, firstFalling, secondFalling,
      nonvacuous.1 experiment firstPlace secondPlace firstFrame secondFrame
        nongrav firstLocal secondLocal firstFalling secondFalling⟩

theorem universal_free_fall_including_self_gravity_implies_weak_equivalence
    (context : FreeFallContext Body Trial FallResult Place)
    (extended : context.UniversalFreeFallIncludingSelfGravity) :
    context.WeakEquivalencePrinciple := by
  intro first second trial place firstTest secondTest trialAt
  exact extended first second trial place
    (Or.inl firstTest) (Or.inl secondTest) trialAt

theorem universal_free_fall_including_self_gravity_implies_massive_only_universality
    (context : FreeFallContext Body Trial FallResult Place)
    (extended : context.UniversalFreeFallIncludingSelfGravity) :
    context.SelfGravitatingFreeFallUniversality := by
  intro first second trial place firstMassive secondMassive trialAt
  exact extended first second trial place
    (Or.inr firstMassive) (Or.inr secondMassive) trialAt

theorem universal_free_fall_including_self_gravity_compares_test_and_massive_body
    (context : FreeFallContext Body Trial FallResult Place)
    (extended : context.UniversalFreeFallIncludingSelfGravity)
    (test massive : Body) (trial : Trial) (place : Place)
    (testScope : context.testBody test)
    (massiveScope : context.selfGravitatingBody massive)
    (trialAt : context.trialAt trial place) :
    context.freeFallResult test trial = context.freeFallResult massive trial :=
  extended test massive trial place
    (Or.inl testScope) (Or.inr massiveScope) trialAt

theorem extended_free_fall_violation_refutes_universal_free_fall_including_self_gravity
    (context : FreeFallContext Body Trial FallResult Place)
    (violation : context.ExtendedFreeFallViolation) :
    ¬context.UniversalFreeFallIncludingSelfGravity := by
  intro universal
  rcases violation with
    ⟨test, massive, trial, place, _distinct, testScope, massiveScope,
      trialAt, unequal⟩
  exact unequal
    (universal test massive trial place
      (Or.inl testScope) (Or.inr massiveScope) trialAt)

theorem extended_free_fall_violation_supplies_comparison_scope
    (context : FreeFallContext Body Trial FallResult Place)
    (violation : context.ExtendedFreeFallViolation) :
    context.ExtendedFreeFallComparisonScope := by
  rcases violation with
    ⟨test, massive, trial, place, distinct, testScope, massiveScope,
      trialAt, _unequal⟩
  exact ⟨test, massive, trial, place, distinct, testScope, massiveScope, trialAt⟩

theorem extended_free_fall_violation_refutes_nonvacuous_universal_free_fall_including_self_gravity
    (context : FreeFallContext Body Trial FallResult Place)
    (violation : context.ExtendedFreeFallViolation) :
    ¬context.NonvacuousUniversalFreeFallIncludingSelfGravity := by
  intro nonvacuous
  exact
    extended_free_fall_violation_refutes_universal_free_fall_including_self_gravity
      context violation nonvacuous.1

theorem local_gravitational_experiment_variation_refutes_invariance
    (context : LocalExperimentContext Experiment Frame Place Result)
    (variation : context.LocalGravitationalExperimentVariation) :
    ¬context.LocalGravitationalExperimentInvariance := by
  intro invariant
  rcases variation with
    ⟨experiment, firstPlace, secondPlace, firstFrame, secondFrame,
      _distinct, gravitational, firstLocal, secondLocal,
      firstFalling, secondFalling, unequal⟩
  exact unequal
    (invariant experiment firstPlace secondPlace firstFrame secondFrame
      gravitational firstLocal secondLocal firstFalling secondFalling)

theorem local_gravitational_experiment_variation_supplies_comparison_scope
    (context : LocalExperimentContext Experiment Frame Place Result)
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
    (context : LocalExperimentContext Experiment Frame Place Result)
    (variation : context.LocalGravitationalExperimentVariation) :
    ¬context.NonvacuousLocalGravitationalExperimentInvariance := by
  intro nonvacuous
  exact local_gravitational_experiment_variation_refutes_invariance
    context variation nonvacuous.1

theorem strong_equivalence_implies_einstein_equivalence
    (freeFall : FreeFallContext Body Trial FallResult Place)
    (localContext : LocalExperimentContext Experiment Frame Place Result)
    (strong : StrongEquivalencePrinciple freeFall localContext) :
    EinsteinEquivalencePrinciple freeFall localContext :=
  strong.1

theorem strong_equivalence_implies_universal_free_fall_including_self_gravity
    (freeFall : FreeFallContext Body Trial FallResult Place)
    (localContext : LocalExperimentContext Experiment Frame Place Result)
    (strong : StrongEquivalencePrinciple freeFall localContext) :
    freeFall.UniversalFreeFallIncludingSelfGravity :=
  strong.2.1

theorem extended_free_fall_violation_refutes_strong_equivalence
    (freeFall : FreeFallContext Body Trial FallResult Place)
    (localContext : LocalExperimentContext Experiment Frame Place Result)
    (violation : freeFall.ExtendedFreeFallViolation) :
    ¬StrongEquivalencePrinciple freeFall localContext := by
  intro strong
  exact
    extended_free_fall_violation_refutes_universal_free_fall_including_self_gravity
      freeFall violation strong.2.1

theorem extended_free_fall_violation_refutes_nonvacuous_strong_equivalence
    (freeFall : FreeFallContext Body Trial FallResult Place)
    (localContext : LocalExperimentContext Experiment Frame Place Result)
    (violation : freeFall.ExtendedFreeFallViolation) :
    ¬NonvacuousStrongEquivalencePrinciple freeFall localContext := by
  intro strong
  exact
    extended_free_fall_violation_refutes_nonvacuous_universal_free_fall_including_self_gravity
      freeFall violation strong.2.1

theorem local_gravitational_experiment_variation_refutes_strong_equivalence
    (freeFall : FreeFallContext Body Trial FallResult Place)
    (localContext : LocalExperimentContext Experiment Frame Place Result)
    (variation : localContext.LocalGravitationalExperimentVariation) :
    ¬StrongEquivalencePrinciple freeFall localContext := by
  intro strong
  exact local_gravitational_experiment_variation_refutes_invariance
    localContext variation strong.2.2

theorem local_gravitational_experiment_variation_refutes_nonvacuous_strong_equivalence
    (freeFall : FreeFallContext Body Trial FallResult Place)
    (localContext : LocalExperimentContext Experiment Frame Place Result)
    (variation : localContext.LocalGravitationalExperimentVariation) :
    ¬NonvacuousStrongEquivalencePrinciple freeFall localContext := by
  intro strong
  exact local_gravitational_experiment_variation_refutes_nonvacuous_invariance
    localContext variation strong.2.2

theorem einstein_equivalence_extends_to_strong_only_with_combined_free_fall_and_gravitational_scope
    (freeFall : FreeFallContext Body Trial FallResult Place)
    (localContext : LocalExperimentContext Experiment Frame Place Result)
    (einstein : EinsteinEquivalencePrinciple freeFall localContext)
    (extended : freeFall.UniversalFreeFallIncludingSelfGravity)
    (gravitational :
      localContext.LocalGravitationalExperimentInvariance) :
    StrongEquivalencePrinciple freeFall localContext :=
  ⟨einstein, extended, gravitational⟩

theorem universal_free_fall_and_comparison_scope_form_nonvacuous_extended_free_fall
    (context : FreeFallContext Body Trial FallResult Place)
    (law : context.UniversalFreeFallIncludingSelfGravity)
    (scope : context.ExtendedFreeFallComparisonScope) :
    context.NonvacuousUniversalFreeFallIncludingSelfGravity :=
  ⟨law, scope⟩

theorem gravitational_invariance_and_comparison_scope_form_nonvacuous_local_gravitational_invariance
    (context : LocalExperimentContext Experiment Frame Place Result)
    (law : context.LocalGravitationalExperimentInvariance)
    (scope : context.LocalGravitationalExperimentComparisonScope) :
    context.NonvacuousLocalGravitationalExperimentInvariance :=
  ⟨law, scope⟩

theorem nonvacuous_einstein_extended_free_fall_and_gravitational_invariance_form_nonvacuous_strong_equivalence
    (freeFall : FreeFallContext Body Trial FallResult Place)
    (localContext : LocalExperimentContext Experiment Frame Place Result)
    (einstein :
      NonvacuousEinsteinEquivalencePrinciple freeFall localContext)
    (extended : freeFall.NonvacuousUniversalFreeFallIncludingSelfGravity)
    (gravitational :
      localContext.NonvacuousLocalGravitationalExperimentInvariance) :
    NonvacuousStrongEquivalencePrinciple freeFall localContext :=
  ⟨einstein, extended, gravitational⟩

theorem nonvacuous_strong_equivalence_implies_strong_equivalence
    (freeFall : FreeFallContext Body Trial FallResult Place)
    (localContext : LocalExperimentContext Experiment Frame Place Result)
    (nonvacuous :
      NonvacuousStrongEquivalencePrinciple freeFall localContext) :
    StrongEquivalencePrinciple freeFall localContext :=
  ⟨nonvacuous_einstein_equivalence_implies_einstein_equivalence
      freeFall localContext nonvacuous.1,
    nonvacuous.2.1.1, nonvacuous.2.2.1⟩

theorem nonvacuous_extended_free_fall_exhibits_test_massive_agreement
    (context : FreeFallContext Body Trial FallResult Place)
    (nonvacuous : context.NonvacuousUniversalFreeFallIncludingSelfGravity) :
    ∃ test massive trial place,
      test ≠ massive ∧ context.testBody test ∧
        context.selfGravitatingBody massive ∧ context.trialAt trial place ∧
          context.freeFallResult test trial =
            context.freeFallResult massive trial := by
  rcases nonvacuous.2 with
    ⟨test, massive, trial, place, distinct, testScope, massiveScope, trialAt⟩
  exact
    ⟨test, massive, trial, place, distinct, testScope, massiveScope, trialAt,
      nonvacuous.1 test massive trial place
        (Or.inl testScope) (Or.inr massiveScope) trialAt⟩

theorem nonvacuous_local_gravitational_invariance_exhibits_distinct_place_agreement
    (context : LocalExperimentContext Experiment Frame Place Result)
    (nonvacuous : context.NonvacuousLocalGravitationalExperimentInvariance) :
    ∃ experiment firstPlace secondPlace firstFrame secondFrame,
      firstPlace ≠ secondPlace ∧ context.gravitationalExperiment experiment ∧
        context.localAt experiment firstPlace ∧
          context.localAt experiment secondPlace ∧
            context.freelyFallingFrameAt firstFrame firstPlace ∧
              context.freelyFallingFrameAt secondFrame secondPlace ∧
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
  | testA | testB | massiveA | massiveB
deriving DecidableEq

inductive TestFallResult where
  | common | anomalous
deriving DecidableEq

inductive TestExperiment where
  | nongravitational | gravitational
deriving DecidableEq

inductive TestFrame where
  | first | second
deriving DecidableEq

inductive TestPlace where
  | here | there
deriving DecidableEq

inductive TestResult where
  | stable | changed
deriving DecidableEq

def einsteinButNotStrongFreeFall :
    FreeFallContext TestBody Unit TestFallResult TestPlace where
  testBody
    | .testA | .testB => True
    | .massiveA | .massiveB => False
  selfGravitatingBody
    | .massiveA | .massiveB => True
    | .testA | .testB => False
  trialAt := fun _ _ => True
  freeFallResult
    | .testA, _ | .testB, _ | .massiveA, _ => .common
    | .massiveB, _ => .anomalous

def einsteinButNotStrongLocal :
    LocalExperimentContext TestExperiment TestFrame TestPlace TestResult where
  nongravitationalExperiment
    | .nongravitational => True
    | .gravitational => False
  gravitationalExperiment
    | .nongravitational => False
    | .gravitational => True
  localAt := fun _ _ => True
  freelyFallingFrameAt := fun _ _ => True
  relativelyUniformAt := fun _ _ _ => True
  experimentResult
    | .nongravitational, _, _ => .stable
    | .gravitational, _, .here => .stable
    | .gravitational, _, .there => .changed

theorem test_body_free_fall_is_universal :
    einsteinButNotStrongFreeFall.WeakEquivalencePrinciple := by
  intro first second trial place firstTest secondTest trialAt
  cases first <;> cases second <;>
    simp_all [einsteinButNotStrongFreeFall]

theorem nongravitational_results_are_locally_lorentz_invariant :
    einsteinButNotStrongLocal.LocalLorentzInvariance := by
  intro experiment place firstFrame secondFrame nongrav localized
    firstFalling secondFalling relativelyUniform
  cases experiment <;> simp_all [einsteinButNotStrongLocal]

theorem nongravitational_results_are_locally_position_invariant :
    einsteinButNotStrongLocal.LocalPositionInvariance := by
  intro experiment firstPlace secondPlace firstFrame secondFrame nongrav
    firstLocal secondLocal firstFalling secondFalling
  cases experiment <;> simp_all [einsteinButNotStrongLocal]

theorem finite_model_realizes_nonvacuous_einstein_equivalence :
    NonvacuousEinsteinEquivalencePrinciple
      einsteinButNotStrongFreeFall einsteinButNotStrongLocal := by
  refine ⟨?_, ?_, ?_⟩
  · exact
      ⟨test_body_free_fall_is_universal,
        ⟨.testA, .testB, (), .here, by decide, trivial, trivial, trivial⟩⟩
  · exact
      ⟨nongravitational_results_are_locally_lorentz_invariant,
        ⟨.nongravitational, .here, .first, .second, by decide,
          trivial, trivial, trivial, trivial, trivial⟩⟩
  · exact
      ⟨nongravitational_results_are_locally_position_invariant,
        ⟨.nongravitational, .here, .there, .first, .second, by decide,
          trivial, trivial, trivial, trivial, trivial⟩⟩

theorem finite_model_realizes_local_gravitational_experiment_variation :
    einsteinButNotStrongLocal.LocalGravitationalExperimentVariation :=
  ⟨.gravitational, .here, .there, .first, .second, by decide,
    trivial, trivial, trivial, trivial, trivial, by decide⟩

theorem einstein_equivalence_can_hold_without_strong_equivalence :
    EinsteinEquivalencePrinciple
        einsteinButNotStrongFreeFall einsteinButNotStrongLocal ∧
      ¬StrongEquivalencePrinciple
        einsteinButNotStrongFreeFall einsteinButNotStrongLocal := by
  constructor
  · exact nonvacuous_einstein_equivalence_implies_einstein_equivalence
      einsteinButNotStrongFreeFall einsteinButNotStrongLocal
        finite_model_realizes_nonvacuous_einstein_equivalence
  · exact local_gravitational_experiment_variation_refutes_strong_equivalence
      einsteinButNotStrongFreeFall einsteinButNotStrongLocal
        finite_model_realizes_local_gravitational_experiment_variation

theorem local_gravitational_variation_can_preserve_einstein_equivalence :
    EinsteinEquivalencePrinciple
        einsteinButNotStrongFreeFall einsteinButNotStrongLocal ∧
      einsteinButNotStrongLocal.LocalGravitationalExperimentVariation ∧
        ¬StrongEquivalencePrinciple
          einsteinButNotStrongFreeFall einsteinButNotStrongLocal :=
  ⟨einstein_equivalence_can_hold_without_strong_equivalence.1,
    finite_model_realizes_local_gravitational_experiment_variation,
    einstein_equivalence_can_hold_without_strong_equivalence.2⟩

def gravitationalVariationWithoutExtendedFreeFallViolation :
    FreeFallContext TestBody Unit TestFallResult TestPlace :=
  { einsteinButNotStrongFreeFall with freeFallResult := fun _ _ => .common }

theorem local_gravitational_variation_does_not_imply_extended_free_fall_violation :
    einsteinButNotStrongLocal.LocalGravitationalExperimentVariation ∧
      ¬gravitationalVariationWithoutExtendedFreeFallViolation.ExtendedFreeFallViolation := by
  refine ⟨finite_model_realizes_local_gravitational_experiment_variation, ?_⟩
  rintro ⟨test, massive, trial, place, distinct, testScope, massiveScope,
    trialAt, unequal⟩
  exact unequal rfl

def extendedFreeFallViolationWithoutGravitationalVariation :
    LocalExperimentContext TestExperiment TestFrame TestPlace TestResult :=
  { einsteinButNotStrongLocal with experimentResult := fun _ _ _ => .stable }

theorem extended_free_fall_violation_does_not_imply_local_gravitational_variation :
    einsteinButNotStrongFreeFall.ExtendedFreeFallViolation ∧
      ¬extendedFreeFallViolationWithoutGravitationalVariation.LocalGravitationalExperimentVariation := by
  constructor
  · exact ⟨.testA, .massiveB, (), .here, by decide,
      trivial, trivial, trivial, by decide⟩
  · rintro ⟨experiment, firstPlace, secondPlace, firstFrame, secondFrame,
      distinct, gravitational, firstLocal, secondLocal, firstFalling,
      secondFalling, unequal⟩
    exact unequal rfl

def emptyLocalExperimentScope :
    LocalExperimentContext TestExperiment TestFrame TestPlace TestResult :=
  { einsteinButNotStrongLocal with
    nongravitationalExperiment := fun _ => False }

theorem local_invariance_laws_can_hold_on_an_empty_experiment_scope :
    emptyLocalExperimentScope.LocalLorentzInvariance ∧
      emptyLocalExperimentScope.LocalPositionInvariance ∧
        ¬emptyLocalExperimentScope.LocalLorentzComparisonScope ∧
          ¬emptyLocalExperimentScope.LocalPositionComparisonScope := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro experiment place firstFrame secondFrame nongrav
    exact False.elim nongrav
  · intro experiment firstPlace secondPlace firstFrame secondFrame nongrav
    exact False.elim nongrav
  · rintro ⟨experiment, place, firstFrame, secondFrame, distinct,
      nongrav, localized, firstFalling, secondFalling, uniform⟩
    exact nongrav
  · rintro ⟨experiment, firstPlace, secondPlace, firstFrame, secondFrame,
      distinct, nongrav, firstLocal, secondLocal, firstFalling, secondFalling⟩
    exact nongrav

def singletonLocalComparisonScopes :
    LocalExperimentContext TestExperiment TestFrame TestPlace TestResult :=
  { einsteinButNotStrongLocal with
    localAt := fun _ place => place = .here
    freelyFallingFrameAt := fun frame _ => frame = .first }

theorem local_invariance_laws_with_one_experiment_need_not_supply_comparison_scopes :
    singletonLocalComparisonScopes.LocalLorentzInvariance ∧
      singletonLocalComparisonScopes.LocalPositionInvariance ∧
        (∃ experiment place frame,
          singletonLocalComparisonScopes.nongravitationalExperiment experiment ∧
            singletonLocalComparisonScopes.localAt experiment place ∧
              singletonLocalComparisonScopes.freelyFallingFrameAt frame place) ∧
          ¬singletonLocalComparisonScopes.LocalLorentzComparisonScope ∧
            ¬singletonLocalComparisonScopes.LocalPositionComparisonScope := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro experiment place firstFrame secondFrame nongrav localized
      firstFalling secondFalling uniform
    cases experiment <;>
      simp_all [singletonLocalComparisonScopes, einsteinButNotStrongLocal]
  · intro experiment firstPlace secondPlace firstFrame secondFrame nongrav
      firstLocal secondLocal firstFalling secondFalling
    cases experiment <;>
      simp_all [singletonLocalComparisonScopes, einsteinButNotStrongLocal]
  · exact ⟨.nongravitational, .here, .first, trivial, rfl, rfl⟩
  · rintro ⟨experiment, place, firstFrame, secondFrame, distinct,
      nongrav, localized, firstFalling, secondFalling, uniform⟩
    have firstEq : firstFrame = .first := by
      simpa [singletonLocalComparisonScopes] using firstFalling
    have secondEq : secondFrame = .first := by
      simpa [singletonLocalComparisonScopes] using secondFalling
    exact distinct (firstEq.trans secondEq.symm)
  · rintro ⟨experiment, firstPlace, secondPlace, firstFrame, secondFrame,
      distinct, nongrav, firstLocal, secondLocal, firstFalling, secondFalling⟩
    have firstEq : firstPlace = .here := by
      simpa [singletonLocalComparisonScopes] using firstLocal
    have secondEq : secondPlace = .here := by
      simpa [singletonLocalComparisonScopes] using secondLocal
    exact distinct (firstEq.trans secondEq.symm)

def weakButNotEinsteinLocal :
    LocalExperimentContext TestExperiment TestFrame TestPlace TestResult :=
  { einsteinButNotStrongLocal with
    experimentResult := fun experiment frame _ =>
      match experiment, frame with
      | .nongravitational, .first => .stable
      | .nongravitational, .second => .changed
      | .gravitational, _ => .stable }

theorem weak_equivalence_does_not_imply_einstein_equivalence :
    einsteinButNotStrongFreeFall.WeakEquivalencePrinciple ∧
      ¬EinsteinEquivalencePrinciple
        einsteinButNotStrongFreeFall weakButNotEinsteinLocal := by
  refine ⟨test_body_free_fall_is_universal, ?_⟩
  intro einstein
  have equality :=
    einstein.2.1 .nongravitational .here .first .second
      trivial trivial trivial trivial trivial
  cases equality

def vacuousWeakEquivalence :
    FreeFallContext TestBody Unit TestFallResult TestPlace :=
  { einsteinButNotStrongFreeFall with testBody := fun _ => False }

theorem conditional_weak_equivalence_can_hold_on_an_empty_scope :
    vacuousWeakEquivalence.WeakEquivalencePrinciple ∧
      ¬vacuousWeakEquivalence.WeakEquivalenceScopeInhabited ∧
        ¬vacuousWeakEquivalence.NonvacuousWeakEquivalencePrinciple := by
  refine ⟨?_, ?_, ?_⟩
  · intro first second trial place firstTest
    exact False.elim firstTest
  · rintro ⟨first, second, trial, place, distinct,
      firstTest, secondTest, trialAt⟩
    exact firstTest
  · intro nonvacuous
    exact nonvacuous.2.choose_spec.choose_spec.choose_spec.choose_spec.2.1

def singletonWeakEquivalence :
    FreeFallContext TestBody Unit TestFallResult TestPlace :=
  { einsteinButNotStrongFreeFall with
    testBody := fun body => body = .testA }

theorem conditional_weak_equivalence_can_hold_on_a_singleton_scope :
    singletonWeakEquivalence.WeakEquivalencePrinciple ∧
      ¬singletonWeakEquivalence.WeakEquivalenceScopeInhabited ∧
        ¬singletonWeakEquivalence.NonvacuousWeakEquivalencePrinciple := by
  have noComparison :
      ¬singletonWeakEquivalence.WeakEquivalenceScopeInhabited := by
    rintro ⟨first, second, trial, place, distinct,
      firstTest, secondTest, trialAt⟩
    exact distinct (firstTest.trans secondTest.symm)
  refine ⟨?_, noComparison, fun nonvacuous => noComparison nonvacuous.2⟩
  intro first second trial place firstTest secondTest trialAt
  subst first
  subst second
  rfl

def separateClassUniversality :
    FreeFallContext TestBody Unit TestFallResult TestPlace :=
  { einsteinButNotStrongFreeFall with
    freeFallResult := fun body _ =>
      match body with
      | .testA | .testB => .common
      | .massiveA | .massiveB => .anomalous }

theorem separate_within_class_universality_does_not_supply_strong_equivalence :
    separateClassUniversality.WeakEquivalencePrinciple ∧
      separateClassUniversality.SelfGravitatingFreeFallUniversality ∧
        ¬separateClassUniversality.UniversalFreeFallIncludingSelfGravity ∧
          ¬StrongEquivalencePrinciple
            separateClassUniversality einsteinButNotStrongLocal := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro first second trial place firstTest secondTest trialAt
    cases first <;> cases second <;>
      simp_all [separateClassUniversality, einsteinButNotStrongFreeFall]
  · intro first second trial place firstMassive secondMassive trialAt
    cases first <;> cases second <;>
      simp_all [separateClassUniversality, einsteinButNotStrongFreeFall]
  · intro extended
    have equality := extended .testA .massiveA () .here
      (Or.inl trivial) (Or.inr trivial) trivial
    cases equality
  · intro strong
    have equality := strong.2.1 .testA .massiveA () .here
      (Or.inl trivial) (Or.inr trivial) trivial
    cases equality

def fullyNonvacuousStrongFreeFall :
    FreeFallContext TestBody Unit TestFallResult TestPlace :=
  { einsteinButNotStrongFreeFall with freeFallResult := fun _ _ => .common }

def fullyNonvacuousStrongLocal :
    LocalExperimentContext TestExperiment TestFrame TestPlace TestResult :=
  { einsteinButNotStrongLocal with experimentResult := fun _ _ _ => .stable }

theorem finite_model_realizes_nonvacuous_strong_equivalence :
    NonvacuousStrongEquivalencePrinciple
      fullyNonvacuousStrongFreeFall fullyNonvacuousStrongLocal := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · exact ⟨by
          intro first second trial place firstTest secondTest trialAt
          rfl,
        ⟨.testA, .testB, (), .here, by decide, trivial, trivial, trivial⟩⟩
    · exact ⟨by
          intro experiment place firstFrame secondFrame nongrav localAt
            firstFalling secondFalling uniform
          rfl,
        ⟨.nongravitational, .here, .first, .second, by decide,
          trivial, trivial, trivial, trivial, trivial⟩⟩
    · exact ⟨by
          intro experiment firstPlace secondPlace firstFrame secondFrame
            nongrav firstLocal secondLocal firstFalling secondFalling
          rfl,
        ⟨.nongravitational, .here, .there, .first, .second, by decide,
          trivial, trivial, trivial, trivial, trivial⟩⟩
  · exact ⟨by
        intro first second trial place firstScope secondScope trialAt
        rfl,
      ⟨.testA, .massiveA, (), .here, by decide,
        trivial, trivial, trivial⟩⟩
  · exact ⟨by
        intro experiment firstPlace secondPlace firstFrame secondFrame
          gravitational firstLocal secondLocal firstFalling secondFalling
        rfl,
      ⟨.gravitational, .here, .there, .first, .second, by decide,
        trivial, trivial, trivial, trivial, trivial⟩⟩

def vacuousStrongFreeFall :
    FreeFallContext TestBody Unit TestFallResult TestPlace :=
  { fullyNonvacuousStrongFreeFall with selfGravitatingBody := fun _ => False }

def vacuousStrongLocal :
    LocalExperimentContext TestExperiment TestFrame TestPlace TestResult :=
  { fullyNonvacuousStrongLocal with gravitationalExperiment := fun _ => False }

theorem strong_equivalence_laws_can_hold_without_massive_body_or_gravitational_experiment_scopes :
    StrongEquivalencePrinciple vacuousStrongFreeFall vacuousStrongLocal ∧
      ¬vacuousStrongFreeFall.ExtendedFreeFallComparisonScope ∧
        ¬vacuousStrongLocal.LocalGravitationalExperimentComparisonScope ∧
          ¬NonvacuousStrongEquivalencePrinciple
            vacuousStrongFreeFall vacuousStrongLocal := by
  have noExtendedScope :
      ¬vacuousStrongFreeFall.ExtendedFreeFallComparisonScope := by
    rintro ⟨test, massive, trial, place, distinct, testScope,
      massiveScope, trialAt⟩
    exact massiveScope
  have noGravitationalScope :
      ¬vacuousStrongLocal.LocalGravitationalExperimentComparisonScope := by
    rintro ⟨experiment, firstPlace, secondPlace, firstFrame, secondFrame,
      distinct, gravitational, firstLocal, secondLocal, firstFalling,
      secondFalling⟩
    exact gravitational
  refine ⟨?_, noExtendedScope, noGravitationalScope, ?_⟩
  · refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro first second trial place firstTest secondTest trialAt
      rfl
    · intro experiment place firstFrame secondFrame nongrav localAt
        firstFalling secondFalling uniform
      rfl
    · intro experiment firstPlace secondPlace firstFrame secondFrame nongrav
        firstLocal secondLocal firstFalling secondFalling
      rfl
    · intro first second trial place firstScope secondScope trialAt
      rfl
    · intro experiment firstPlace secondPlace firstFrame secondFrame
        gravitational
      exact False.elim gravitational
  · intro nonvacuous
    exact noExtendedScope nonvacuous.2.1.2

theorem nonvacuous_weak_equivalence_can_coexist_with_extended_free_fall_violation :
    einsteinButNotStrongFreeFall.NonvacuousWeakEquivalencePrinciple ∧
      einsteinButNotStrongFreeFall.ExtendedFreeFallViolation := by
  exact
    ⟨finite_model_realizes_nonvacuous_einstein_equivalence.1,
      ⟨.testA, .massiveB, (), .here, by decide,
        trivial, trivial, trivial, by decide⟩⟩

end Countermodels

end PhysicsLogic.Paradigm.EquivalencePrinciples
