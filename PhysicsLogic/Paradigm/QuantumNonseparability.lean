import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Quantum Nonseparability and Composite Description

The paradigm distinguishes a theory that admits an actually inhabited,
nonseparable composite-state sector from a purely verbal denial of
separability. Classical correlation, insufficiency of separate subsystem
descriptions, Bell violation, and controllable signalling are related but
logically distinct claims. Entanglement witnesses, density matrices, partial
traces, entropy calculations, and specific quantum systems belong to the
technical-framework layer.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.QuantumNonseparability

open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uDescription uComposite uState uSubsystem uLocal uRegime

/-- Proof-free physical semantics for an admissible bipartite composition. -/
structure QuantumNonseparabilityContext
    (Description : Type uDescription)
    (Composite : Type uComposite)
    (JointState : Type uState)
    (Subsystem : Type uSubsystem)
    (Regime : Type uRegime) where
  validity : ValidityContext Description Regime
  descriptionModelsCompositeAt : Description -> Composite -> Regime -> Prop
  jointStateOfCompositeAt : JointState -> Composite -> Regime -> Prop
  subsystemOfCompositeAt : Subsystem -> Composite -> Regime -> Prop
  separableAt : JointState -> Subsystem -> Subsystem -> Regime -> Prop
  classicallyCorrelatedAt :
    JointState -> Subsystem -> Subsystem -> Regime -> Prop

/-- Local-state comparisons require their own independent physical semantics. -/
structure LocalCompositionComparisonContext
    (Description : Type uDescription)
    (Composite : Type uComposite)
    (JointState : Type uState)
    (Subsystem : Type uSubsystem)
    (LocalDescription : Type uLocal)
    (Regime : Type uRegime) where
  composition :
    QuantumNonseparabilityContext
      Description Composite JointState Subsystem Regime
  localDescriptionAt :
    JointState -> Subsystem -> LocalDescription -> Regime -> Prop
  physicallyEquivalentAt : JointState -> JointState -> Regime -> Prop

/-- Signalling and Bell violation are independent operational propositions. -/
structure OperationalCompositionContext
    (Description : Type uDescription)
    (Composite : Type uComposite)
    (JointState : Type uState)
    (Subsystem : Type uSubsystem)
    (Regime : Type uRegime) where
  composition :
    QuantumNonseparabilityContext
      Description Composite JointState Subsystem Regime
  controlledSignalAt :
    JointState -> Subsystem -> Subsystem -> Regime -> Prop
  bellViolationAt :
    JointState -> Subsystem -> Subsystem -> Regime -> Prop

variable
  {Description : Type uDescription}
  {Composite : Type uComposite}
  {JointState : Type uState}
  {Subsystem : Type uSubsystem}
  {LocalDescription : Type uLocal}
  {Regime : Type uRegime}

namespace QuantumNonseparabilityContext

/-- Meaningful composite-state setup precedes every separability assessment. -/
def AdmissibleBipartiteCompositeAt
    (context :
      QuantumNonseparabilityContext
        Description Composite JointState Subsystem Regime)
    (description : Description) (composite : Composite)
    (joint : JointState) (first second : Subsystem)
    (regime : Regime) : Prop :=
  context.validity.validAt description regime /\
    context.descriptionModelsCompositeAt description composite regime /\
      context.jointStateOfCompositeAt joint composite regime /\
        first ≠ second /\
          context.subsystemOfCompositeAt first composite regime /\
            context.subsystemOfCompositeAt second composite regime

/-- Quantum nonseparability is predicated of one actual admissible state. -/
def NonseparableCompositeAt
    (context :
      QuantumNonseparabilityContext
        Description Composite JointState Subsystem Regime)
    (description : Description) (composite : Composite)
    (joint : JointState) (first second : Subsystem)
    (regime : Regime) : Prop :=
  context.AdmissibleBipartiteCompositeAt
      description composite joint first second regime /\
    Not (context.separableAt joint first second regime)

/-- A physical description admits nonseparability only with a state witness. -/
def AdmitsQuantumNonseparabilityAt
    (context :
      QuantumNonseparabilityContext
        Description Composite JointState Subsystem Regime)
    (description : Description) (composite : Composite)
    (first second : Subsystem) (regime : Regime) : Prop :=
  Exists fun joint =>
    context.NonseparableCompositeAt
      description composite joint first second regime

/-- Classical correlation does not remove a separable mixture description. -/
def ClassicallyCorrelatedSeparableCompositeAt
    (context :
      QuantumNonseparabilityContext
        Description Composite JointState Subsystem Regime)
    (description : Description) (composite : Composite)
    (joint : JointState) (first second : Subsystem)
    (regime : Regime) : Prop :=
  context.AdmissibleBipartiteCompositeAt
      description composite joint first second regime /\
    context.classicallyCorrelatedAt joint first second regime /\
      context.separableAt joint first second regime

/-- The universal no-separable-state law can be true on an empty domain. -/
def EveryAdmissibleCompositeIsNonseparableAt
    (context :
      QuantumNonseparabilityContext
        Description Composite JointState Subsystem Regime)
    (description : Description) (composite : Composite)
    (first second : Subsystem) (regime : Regime) : Prop :=
  forall joint,
    context.AdmissibleBipartiteCompositeAt
        description composite joint first second regime ->
      Not (context.separableAt joint first second regime)

theorem nonseparable_state_exhibits_inhabited_quantum_composition
    (context :
      QuantumNonseparabilityContext
        Description Composite JointState Subsystem Regime)
    {description : Description} {composite : Composite}
    {joint : JointState} {first second : Subsystem} {regime : Regime}
    (nonseparable :
      context.NonseparableCompositeAt
        description composite joint first second regime) :
    context.AdmitsQuantumNonseparabilityAt
      description composite first second regime :=
  ⟨joint, nonseparable⟩

theorem quantum_nonseparability_has_distinct_physical_subsystems
    (context :
      QuantumNonseparabilityContext
        Description Composite JointState Subsystem Regime)
    {description : Description} {composite : Composite}
    {joint : JointState} {first second : Subsystem} {regime : Regime}
    (nonseparable :
      context.NonseparableCompositeAt
        description composite joint first second regime) :
    first ≠ second :=
  nonseparable.1.2.2.2.1

theorem classically_correlated_separable_state_is_not_quantum_nonseparable
    (context :
      QuantumNonseparabilityContext
        Description Composite JointState Subsystem Regime)
    {description : Description} {composite : Composite}
    {joint : JointState} {first second : Subsystem} {regime : Regime}
    (classical :
      context.ClassicallyCorrelatedSeparableCompositeAt
        description composite joint first second regime) :
    Not (context.NonseparableCompositeAt
      description composite joint first second regime) := by
  intro nonseparable
  exact nonseparable.2 classical.2.2

end QuantumNonseparabilityContext

namespace LocalCompositionComparisonContext

/-- Separate descriptions match when every local-description relation agrees. -/
def SameSubsystemDescriptionsAt
    (context :
      LocalCompositionComparisonContext
        Description Composite JointState Subsystem LocalDescription Regime)
    (left right : JointState) (first second : Subsystem)
    (regime : Regime) : Prop :=
  (forall localDescription,
    context.localDescriptionAt left first localDescription regime <->
      context.localDescriptionAt right first localDescription regime) /\
    (forall localDescription,
      context.localDescriptionAt left second localDescription regime <->
        context.localDescriptionAt right second localDescription regime)

/-- A theory's subsystem descriptions are complete only if they fix the whole. -/
def SubsystemDescriptionsDetermineCompositeAt
    (context :
      LocalCompositionComparisonContext
        Description Composite JointState Subsystem LocalDescription Regime)
    (description : Description) (composite : Composite)
    (first second : Subsystem) (regime : Regime) : Prop :=
  forall left right,
    context.composition.AdmissibleBipartiteCompositeAt
        description composite left first second regime ->
      context.composition.AdmissibleBipartiteCompositeAt
          description composite right first second regime ->
        context.SameSubsystemDescriptionsAt left right first second regime ->
          context.physicallyEquivalentAt left right regime

/-- An inhabited holism witness retains two physically inequivalent wholes. -/
def SubsystemDescriptionHolismAt
    (context :
      LocalCompositionComparisonContext
        Description Composite JointState Subsystem LocalDescription Regime)
    (description : Description) (composite : Composite)
    (first second : Subsystem) (regime : Regime) : Prop :=
  Exists fun left => Exists fun right =>
    context.composition.AdmissibleBipartiteCompositeAt
        description composite left first second regime /\
      context.composition.AdmissibleBipartiteCompositeAt
          description composite right first second regime /\
        context.SameSubsystemDescriptionsAt left right first second regime /\
          Not (context.physicallyEquivalentAt left right regime)

theorem holistic_state_witness_refutes_local_description_completeness
    (context :
      LocalCompositionComparisonContext
        Description Composite JointState Subsystem LocalDescription Regime)
    {description : Description} {composite : Composite}
    {first second : Subsystem} {regime : Regime}
    (holism :
      context.SubsystemDescriptionHolismAt
        description composite first second regime) :
    Not (context.SubsystemDescriptionsDetermineCompositeAt
      description composite first second regime) := by
  rintro complete
  obtain ⟨left, right, admissibleLeft, admissibleRight,
    sameDescriptions, inequivalent⟩ := holism
  exact inequivalent
    (complete left right admissibleLeft admissibleRight sameDescriptions)

end LocalCompositionComparisonContext

namespace Countermodels

inductive CompositionRegime where
  | selected
  | control
deriving DecidableEq

/-- Real-valued physical data distinguish preparation, mixtures, and signals. -/
structure FiniteCompositionReadout where
  firstSubsystemValue : Nat
  secondSubsystemValue : Nat
  preparedRegime : CompositionRegime
  preparationWeight : Real
  compositeStateWeight : Real
  separableMixtureWeight : Real
  classicalCorrelationMagnitude : Real
  signalStrength : Real
  bellViolationMargin : Real

def finiteCompositionContext (readout : FiniteCompositionReadout) :
    QuantumNonseparabilityContext
      FiniteCompositionReadout FiniteCompositionReadout
        FiniteCompositionReadout Nat CompositionRegime where
  validity :=
    { validAt := fun description regime =>
        description = readout ∧ description.preparedRegime = regime }
  descriptionModelsCompositeAt := fun description composite _ =>
    description = composite /\ composite.preparationWeight = 1
  jointStateOfCompositeAt := fun joint composite _ =>
    joint = composite /\ joint.compositeStateWeight = 1
  subsystemOfCompositeAt := fun subsystem composite _ =>
    subsystem = composite.firstSubsystemValue \/
      subsystem = composite.secondSubsystemValue
  separableAt := fun joint _ _ _ => joint.separableMixtureWeight = 1
  classicallyCorrelatedAt := fun joint _ _ _ =>
    0 < joint.classicalCorrelationMagnitude

def finiteOperationalContext (readout : FiniteCompositionReadout) :
    OperationalCompositionContext
      FiniteCompositionReadout FiniteCompositionReadout
        FiniteCompositionReadout Nat CompositionRegime where
  composition := finiteCompositionContext readout
  controlledSignalAt := fun joint _ _ _ => 0 < joint.signalStrength
  bellViolationAt := fun joint _ _ _ => 0 < joint.bellViolationMargin

def separableClassicalCorrelation : FiniteCompositionReadout where
  firstSubsystemValue := 0
  secondSubsystemValue := 1
  preparedRegime := .selected
  preparationWeight := 1
  compositeStateWeight := 1
  separableMixtureWeight := 1
  classicalCorrelationMagnitude := 1
  signalStrength := 0
  bellViolationMargin := 0

theorem classical_correlation_does_not_establish_quantum_nonseparability :
    ((finiteCompositionContext separableClassicalCorrelation)
      |>.ClassicallyCorrelatedSeparableCompositeAt
        separableClassicalCorrelation separableClassicalCorrelation
          separableClassicalCorrelation 0 1 .selected) /\
      Not ((finiteCompositionContext separableClassicalCorrelation)
        |>.NonseparableCompositeAt
          separableClassicalCorrelation separableClassicalCorrelation
            separableClassicalCorrelation 0 1 .selected) := by
  dsimp [finiteCompositionContext,
    QuantumNonseparabilityContext.ClassicallyCorrelatedSeparableCompositeAt,
    QuantumNonseparabilityContext.AdmissibleBipartiteCompositeAt,
    QuantumNonseparabilityContext.NonseparableCompositeAt,
    separableClassicalCorrelation]
  norm_num

def nonseparableWithoutSignalOrBellViolation : FiniteCompositionReadout :=
  { separableClassicalCorrelation with separableMixtureWeight := 0 }

theorem quantum_nonseparability_implies_neither_signalling_nor_bell_violation :
    let operational :=
      finiteOperationalContext nonseparableWithoutSignalOrBellViolation
    operational.composition.NonseparableCompositeAt
        nonseparableWithoutSignalOrBellViolation
          nonseparableWithoutSignalOrBellViolation
            nonseparableWithoutSignalOrBellViolation 0 1 .selected /\
      Not (operational.controlledSignalAt
        nonseparableWithoutSignalOrBellViolation 0 1 .selected) /\
        Not (operational.bellViolationAt
          nonseparableWithoutSignalOrBellViolation 0 1 .selected) := by
  dsimp [finiteOperationalContext, finiteCompositionContext,
    QuantumNonseparabilityContext.NonseparableCompositeAt,
    QuantumNonseparabilityContext.AdmissibleBipartiteCompositeAt,
    nonseparableWithoutSignalOrBellViolation,
    separableClassicalCorrelation]
  norm_num

def unpreparedNonseparableLabel : FiniteCompositionReadout :=
  { nonseparableWithoutSignalOrBellViolation with preparationWeight := 0 }

theorem nonseparable_label_without_preparation_does_not_define_quantum_sector :
    Not ((finiteCompositionContext unpreparedNonseparableLabel)
      |>.AdmitsQuantumNonseparabilityAt
        unpreparedNonseparableLabel unpreparedNonseparableLabel 0 1
          .selected) := by
  rintro ⟨joint, admissible, _nonseparable⟩
  have prepared := admissible.2.1.2
  norm_num [finiteCompositionContext, unpreparedNonseparableLabel,
    nonseparableWithoutSignalOrBellViolation,
    separableClassicalCorrelation] at prepared

theorem universal_nonseparability_on_an_empty_sector_has_no_state_witness :
    let context := finiteCompositionContext unpreparedNonseparableLabel
    context.EveryAdmissibleCompositeIsNonseparableAt
        unpreparedNonseparableLabel unpreparedNonseparableLabel 0 1
          .selected /\
      Not (context.AdmitsQuantumNonseparabilityAt
        unpreparedNonseparableLabel unpreparedNonseparableLabel 0 1
          .selected) := by
  refine ⟨?_,
    nonseparable_label_without_preparation_does_not_define_quantum_sector⟩
  intro joint admissible
  have prepared := admissible.2.1.2
  norm_num [finiteCompositionContext, unpreparedNonseparableLabel,
    nonseparableWithoutSignalOrBellViolation,
    separableClassicalCorrelation] at prepared

def coincidentSubsystemLabels : FiniteCompositionReadout :=
  { nonseparableWithoutSignalOrBellViolation with secondSubsystemValue := 0 }

theorem one_subsystem_cannot_serve_as_a_nonseparable_bipartite_pair :
    Not ((finiteCompositionContext coincidentSubsystemLabels)
      |>.NonseparableCompositeAt
        coincidentSubsystemLabels coincidentSubsystemLabels
          coincidentSubsystemLabels 0 0 .selected) := by
  rintro ⟨admissible, _nonseparable⟩
  exact admissible.2.2.2.1 rfl

def classicallySignallingControl : FiniteCompositionReadout :=
  { separableClassicalCorrelation with
    preparedRegime := .control
    signalStrength := 1 }

def bellViolatingControl : FiniteCompositionReadout :=
  { nonseparableWithoutSignalOrBellViolation with
    preparedRegime := .control
    bellViolationMargin := 1 }

theorem finite_composition_roles_distinguish_preparations_regimes_signals_and_bell_controls :
    (finiteCompositionContext nonseparableWithoutSignalOrBellViolation).NonseparableCompositeAt
          nonseparableWithoutSignalOrBellViolation
            nonseparableWithoutSignalOrBellViolation
              nonseparableWithoutSignalOrBellViolation 0 1 .selected ∧
      ¬(finiteCompositionContext nonseparableWithoutSignalOrBellViolation).validity.validAt
          nonseparableWithoutSignalOrBellViolation .control ∧
        (finiteCompositionContext classicallySignallingControl).ClassicallyCorrelatedSeparableCompositeAt
              classicallySignallingControl classicallySignallingControl
                classicallySignallingControl 0 1 .control ∧
          (finiteOperationalContext classicallySignallingControl).controlledSignalAt
                classicallySignallingControl 0 1 .control ∧
            ¬(finiteOperationalContext classicallySignallingControl).bellViolationAt
                classicallySignallingControl 0 1 .control ∧
              (finiteCompositionContext bellViolatingControl).NonseparableCompositeAt
                    bellViolatingControl bellViolatingControl
                      bellViolatingControl 0 1 .control ∧
                (finiteOperationalContext bellViolatingControl).bellViolationAt
                      bellViolatingControl 0 1 .control ∧
                  ¬(finiteOperationalContext bellViolatingControl).controlledSignalAt
                      bellViolatingControl 0 1 .control := by
  dsimp [finiteCompositionContext, finiteOperationalContext,
    QuantumNonseparabilityContext.NonseparableCompositeAt,
    QuantumNonseparabilityContext.ClassicallyCorrelatedSeparableCompositeAt,
    QuantumNonseparabilityContext.AdmissibleBipartiteCompositeAt,
    nonseparableWithoutSignalOrBellViolation, separableClassicalCorrelation,
    classicallySignallingControl, bellViolatingControl]
  norm_num
  decide

inductive HolisticDescription where
  | selected
  | control
deriving DecidableEq

inductive HolisticComposite where
  | selected
  | control
deriving DecidableEq

inductive HolisticJointState where
  | left
  | right
  | control
deriving DecidableEq

inductive HolisticSubsystem where
  | first
  | second
  | control
deriving DecidableEq

inductive HolisticLocalDescription where
  | shared
  | control
deriving DecidableEq

def classicallyDistinctGlobalContext :
    QuantumNonseparabilityContext
      HolisticDescription HolisticComposite HolisticJointState
        HolisticSubsystem CompositionRegime where
  validity :=
    { validAt
      | .selected, .selected => True
      | .control, .control => True
      | _, _ => False }
  descriptionModelsCompositeAt
    | .selected, .selected, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False
  jointStateOfCompositeAt
    | .left, .selected, .selected => True
    | .right, .selected, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False
  subsystemOfCompositeAt
    | .first, .selected, .selected => True
    | .second, .selected, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False
  separableAt
    | .left, .first, .second, .selected => True
    | .right, .first, .second, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  classicallyCorrelatedAt
    | .left, .first, .second, .selected => True
    | .right, .first, .second, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False

def identicalLocalDescriptionContext :
    LocalCompositionComparisonContext
      HolisticDescription HolisticComposite HolisticJointState
        HolisticSubsystem HolisticLocalDescription CompositionRegime where
  composition := classicallyDistinctGlobalContext
  localDescriptionAt
    | .left, .first, .shared, .selected => True
    | .right, .first, .shared, .selected => True
    | .left, .second, .shared, .selected => True
    | .right, .second, .shared, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  physicallyEquivalentAt
    | .left, .left, .selected => True
    | .right, .right, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False

theorem holistic_global_description_does_not_imply_quantum_nonseparability :
    (identicalLocalDescriptionContext
      |>.SubsystemDescriptionHolismAt
        .selected .selected .first .second .selected) /\
      Not (classicallyDistinctGlobalContext
        |>.AdmitsQuantumNonseparabilityAt
          .selected .selected .first .second .selected) := by
  constructor
  · refine ⟨.left, .right, ?_, ?_, ?_, ?_⟩
    · exact ⟨trivial, trivial, trivial, by decide, trivial, trivial⟩
    · exact ⟨trivial, trivial, trivial, by decide, trivial, trivial⟩
    · constructor
      · intro candidate
        cases candidate <;> simp [identicalLocalDescriptionContext]
      · intro candidate
        cases candidate <;> simp [identicalLocalDescriptionContext]
    · exact id
  · rintro ⟨joint, admissible, nonseparable⟩
    cases joint
    · exact nonseparable trivial
    · exact nonseparable trivial
    · exact admissible.2.2.1

theorem holistic_composition_roles_distinguish_descriptions_states_subsystems_and_controls :
    classicallyDistinctGlobalContext.validity.validAt
        .selected .selected ∧
      ¬classicallyDistinctGlobalContext.validity.validAt
        .selected .control ∧
        classicallyDistinctGlobalContext.jointStateOfCompositeAt
            .left .selected .selected ∧
          classicallyDistinctGlobalContext.jointStateOfCompositeAt
              .right .selected .selected ∧
            ¬classicallyDistinctGlobalContext.jointStateOfCompositeAt
              .control .selected .selected ∧
              classicallyDistinctGlobalContext.subsystemOfCompositeAt
                  .first .selected .selected ∧
                classicallyDistinctGlobalContext.subsystemOfCompositeAt
                    .second .selected .selected ∧
                  ¬classicallyDistinctGlobalContext.subsystemOfCompositeAt
                    .control .selected .selected ∧
                    identicalLocalDescriptionContext.localDescriptionAt
                        .left .first .shared .selected ∧
                      identicalLocalDescriptionContext.localDescriptionAt
                          .right .first .shared .selected ∧
                        ¬identicalLocalDescriptionContext.localDescriptionAt
                          .left .first .control .selected ∧
                          classicallyDistinctGlobalContext.validity.validAt
                              .control .control ∧
                            classicallyDistinctGlobalContext.jointStateOfCompositeAt
                                .control .control .control ∧
                              identicalLocalDescriptionContext.localDescriptionAt
                                .control .control .control .control := by
  simp [classicallyDistinctGlobalContext, identicalLocalDescriptionContext]

end Countermodels

end PhysicsLogic.Paradigm.QuantumNonseparability
