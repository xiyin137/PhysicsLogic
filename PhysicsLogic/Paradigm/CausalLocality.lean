import PhysicsLogic.Paradigm.Locality

/-!
# Causal Propagation and Local Description

Finite propagation, no-superluminal signalling, Bell factorization, and the
existence of one common local field description are represented independently.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.CausalLocality

universe uRegion

/--
Operational signal exclusion needs only a spacelike-separation relation and a
physically interpreted signal relation. It does not by itself assign a causal
reachability relation or a propagation mechanism.
-/
structure SignallingContext (Region : Type uRegion) where
  spacelike : Region → Region → Prop
  signalPossible : Region → Region → Prop

variable {Region : Type uRegion}

def SignallingContext.NoSuperluminalSignalling
    (context : SignallingContext Region) : Prop :=
  ∀ left right,
    context.spacelike left right →
      ¬context.signalPossible left right

def SignallingContext.SpacelikeScopeInhabited
    (context : SignallingContext Region) : Prop :=
  ∃ left right, context.spacelike left right

/-- Exact signal exclusion over an actually represented spacelike pair. -/
def SignallingContext.NonvacuousNoSuperluminalSignalling
    (context : SignallingContext Region) : Prop :=
  context.NoSuperluminalSignalling ∧ context.SpacelikeScopeInhabited

/--
The causal and signalling part of spacetime locality.  It is deliberately
separate from observable compatibility: a paper may establish one without
even supplying semantics for the other.
-/
structure PropagationContext (Region : Type uRegion) where
  spacelike : Region → Region → Prop
  causallyReachable : Region → Region → Prop
  signalPossible : Region → Region → Prop

def PropagationContext.toSignallingContext
    (context : PropagationContext Region) : SignallingContext Region where
  spacelike := context.spacelike
  signalPossible := context.signalPossible

def PropagationContext.SpacelikeExcludesCausalReach
    (context : PropagationContext Region) : Prop :=
  ∀ left right,
    context.spacelike left right →
      ¬context.causallyReachable left right

/-- Signals respect the selected causal-reach relation. A numerical speed bound
requires a separate geometric interpretation of that relation. -/
def PropagationContext.FinitePropagation
    (context : PropagationContext Region) : Prop :=
  ∀ source target,
    context.signalPossible source target →
      context.causallyReachable source target

def PropagationContext.NoSuperluminalSignalling
    (context : PropagationContext Region) : Prop :=
  context.toSignallingContext.NoSuperluminalSignalling

/-- The selected signal relation contains at least one physical instance. -/
def PropagationContext.SignalScopeInhabited
    (context : PropagationContext Region) : Prop :=
  ∃ source target, context.signalPossible source target

/-- The selected spacelike-separation relation contains at least one pair. -/
def PropagationContext.SpacelikeScopeInhabited
    (context : PropagationContext Region) : Prop :=
  context.toSignallingContext.SpacelikeScopeInhabited

/-- Finite propagation with an actual signal to which the law applies. -/
def PropagationContext.NonvacuousFinitePropagation
    (context : PropagationContext Region) : Prop :=
  context.FinitePropagation ∧ context.SignalScopeInhabited

/-- Causal exclusion over a physically inhabited spacelike scope. -/
def PropagationContext.NonvacuousSpacelikeExcludesCausalReach
    (context : PropagationContext Region) : Prop :=
  context.SpacelikeExcludesCausalReach ∧
    context.SpacelikeScopeInhabited

/-- Exact signal exclusion with an actual spacelike pair in scope. -/
def PropagationContext.NonvacuousNoSuperluminalSignalling
    (context : PropagationContext Region) : Prop :=
  context.toSignallingContext.NonvacuousNoSuperluminalSignalling

theorem propagation_no_superluminal_signalling_iff_selected_signal_exclusion
    (context : PropagationContext Region) :
    context.NoSuperluminalSignalling ↔
      context.toSignallingContext.NoSuperluminalSignalling :=
  Iff.rfl

theorem
    propagation_nonvacuous_no_superluminal_signalling_iff_selected_signal_exclusion
    (context : PropagationContext Region) :
    context.NonvacuousNoSuperluminalSignalling ↔
      context.toSignallingContext.NonvacuousNoSuperluminalSignalling :=
  Iff.rfl

theorem finite_propagation_and_causal_exclusion_forbid_spacelike_signals
    (context : PropagationContext Region)
    (finite : context.FinitePropagation)
    (exclusion : context.SpacelikeExcludesCausalReach) :
    context.NoSuperluminalSignalling := by
  intro left right spacelike signal
  exact exclusion left right spacelike (finite left right signal)

theorem nonvacuous_propagation_and_causal_exclusion_forbid_spacelike_signals
    (context : PropagationContext Region)
    (finite : context.NonvacuousFinitePropagation)
    (exclusion : context.NonvacuousSpacelikeExcludesCausalReach) :
    context.NonvacuousNoSuperluminalSignalling := by
  exact
    ⟨finite_propagation_and_causal_exclusion_forbid_spacelike_signals
        context finite.1 exclusion.1,
      exclusion.2⟩

namespace Countermodels

inductive TestRegion where
  | left
  | right
  | control
deriving DecidableEq

def emptySignalling : SignallingContext TestRegion where
  spacelike := fun source target =>
    source = .left ∧ target = .right ∧ source = target
  signalPossible := fun source target =>
    source = .control ∧ target = .control

theorem empty_selected_spacelike_scope_retains_control_signal :
    emptySignalling.signalPossible .control .control ∧
      ¬emptySignalling.spacelike .control .control ∧
      ¬emptySignalling.SpacelikeScopeInhabited := by
  simp [emptySignalling, SignallingContext.SpacelikeScopeInhabited]

theorem universal_signal_exclusion_can_hold_on_an_empty_scope :
    emptySignalling.NoSuperluminalSignalling ∧
      ¬emptySignalling.NonvacuousNoSuperluminalSignalling := by
  constructor
  · intro source target spacelike _signal
    obtain ⟨rfl, rfl, equality⟩ := spacelike
    exact TestRegion.noConfusion equality
  · intro nonvacuous
    obtain ⟨source, target, rfl, rfl, equality⟩ := nonvacuous.2
    exact TestRegion.noConfusion equality

def spacelikeSignalling : SignallingContext TestRegion where
  spacelike := fun source target => source ≠ target
  signalPossible := fun source target =>
    (source = .left ∧ target = .right) ∨ source = target

theorem inhabited_spacelike_scope_does_not_supply_signal_exclusion :
    spacelikeSignalling.SpacelikeScopeInhabited ∧
      ¬spacelikeSignalling.NoSuperluminalSignalling := by
  have separated : TestRegion.left ≠ TestRegion.right := by
    intro equality
    cases equality
  exact
    ⟨⟨.left, .right, separated⟩,
      fun noSignal =>
        noSignal .left .right separated (Or.inl ⟨rfl, rfl⟩)⟩

def quietPropagation : PropagationContext TestRegion where
  spacelike := fun source target => source ≠ target
  causallyReachable := fun source target => source = target
  signalPossible := fun source target => source = target

theorem quiet_spacetime_has_finite_propagation :
    quietPropagation.FinitePropagation := by
  intro source target signal
  exact signal

theorem quiet_spacetime_has_no_superluminal_signalling :
    quietPropagation.NoSuperluminalSignalling := by
  intro source target spacelike signal
  exact spacelike signal

def spacelikeSignallingPropagation : PropagationContext TestRegion where
  spacelike := fun source target => source ≠ target
  causallyReachable := fun source target =>
    (source = .left ∧ target = .right) ∨ source = target
  signalPossible := fun source target =>
    (source = .left ∧ target = .right) ∨ source = target

theorem finite_propagation_alone_does_not_forbid_spacelike_signals :
    spacelikeSignallingPropagation.FinitePropagation ∧
      ¬spacelikeSignallingPropagation.NoSuperluminalSignalling := by
  constructor
  · intro source target signal
    exact signal
  · intro noSignal
    exact noSignal .left .right (by
      intro equality
      cases equality) (Or.inl ⟨rfl, rfl⟩)

theorem nonvacuous_finite_propagation_alone_does_not_forbid_spacelike_signals :
    spacelikeSignallingPropagation.NonvacuousFinitePropagation ∧
      ¬spacelikeSignallingPropagation.NonvacuousNoSuperluminalSignalling := by
  constructor
  · exact
      ⟨by
        intro source target signal
        exact signal,
        ⟨.left, .right, Or.inl ⟨rfl, rfl⟩⟩⟩
  · intro noSignal
    have separated : TestRegion.left ≠ TestRegion.right := by
      intro equality
      cases equality
    exact noSignal.1 .left .right separated (Or.inl ⟨rfl, rfl⟩)

def noSpacelikeSignalsWithoutCausalBridge :
    PropagationContext TestRegion where
  spacelike := fun source target => source ≠ target
  causallyReachable := fun source target =>
    source = .control ∧ target = .control
  signalPossible := fun source target => source = target

theorem causal_relations_distinguish_spacelike_signals_and_control_routes :
    quietPropagation.spacelike .left .right ∧
      ¬quietPropagation.spacelike .control .control ∧
      quietPropagation.causallyReachable .control .control ∧
      quietPropagation.signalPossible .control .control ∧
      ¬quietPropagation.signalPossible .left .right ∧
      spacelikeSignallingPropagation.causallyReachable .left .right ∧
      spacelikeSignallingPropagation.signalPossible .left .right ∧
      ¬spacelikeSignallingPropagation.causallyReachable .left .control ∧
      noSpacelikeSignalsWithoutCausalBridge.causallyReachable
        .control .control ∧
      ¬noSpacelikeSignalsWithoutCausalBridge.causallyReachable
        .left .left ∧
      noSpacelikeSignalsWithoutCausalBridge.signalPossible .left .left := by
  simp [quietPropagation, spacelikeSignallingPropagation,
    noSpacelikeSignalsWithoutCausalBridge]

theorem no_superluminal_signalling_does_not_supply_finite_propagation :
    noSpacelikeSignalsWithoutCausalBridge.NoSuperluminalSignalling ∧
      ¬noSpacelikeSignalsWithoutCausalBridge.FinitePropagation := by
  constructor
  · intro source target spacelike signal
    exact spacelike signal
  · intro finite
    have reachesControl := (finite .left .left rfl).1
    exact TestRegion.noConfusion reachesControl

theorem nonvacuous_no_superluminal_signalling_does_not_supply_finite_propagation :
    noSpacelikeSignalsWithoutCausalBridge.NonvacuousNoSuperluminalSignalling ∧
      ¬noSpacelikeSignalsWithoutCausalBridge.FinitePropagation := by
  constructor
  · refine ⟨?_, ⟨.left, .right, ?_⟩⟩
    · intro source target spacelike signal
      exact spacelike signal
    · intro equality
      cases equality
  · intro finite
    have reachesControl := (finite .left .left rfl).1
    exact TestRegion.noConfusion reachesControl

def emptyPropagation : PropagationContext TestRegion where
  spacelike := fun source target =>
    source = .left ∧ target = .right ∧ source = target
  causallyReachable := fun source target =>
    source = .control ∧ target = .control
  signalPossible := fun source target =>
    source = .left ∧ target = .right ∧ source = target

theorem empty_causal_scopes_retain_a_reachable_control_region :
    emptyPropagation.causallyReachable .control .control ∧
      ¬emptyPropagation.spacelike .control .control ∧
      ¬emptyPropagation.signalPossible .control .control ∧
      ¬emptyPropagation.causallyReachable .left .left := by
  simp [emptyPropagation]

theorem universal_causal_laws_can_hold_on_an_empty_scope :
    emptyPropagation.FinitePropagation ∧
      emptyPropagation.SpacelikeExcludesCausalReach ∧
        emptyPropagation.NoSuperluminalSignalling ∧
          ¬emptyPropagation.NonvacuousFinitePropagation ∧
            ¬emptyPropagation.NonvacuousSpacelikeExcludesCausalReach ∧
              ¬emptyPropagation.NonvacuousNoSuperluminalSignalling := by
  have impossiblePair :
      ∀ source target : TestRegion,
        source = .left ∧ target = .right ∧ source = target → False := by
    intro source target ⟨sourceIsLeft, targetIsRight, equality⟩
    subst source
    subst target
    cases equality
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro source target signal
    exact False.elim (impossiblePair source target signal)
  · intro source target spacelike
    exact False.elim (impossiblePair source target spacelike)
  · intro source target spacelike
    exact False.elim (impossiblePair source target spacelike)
  · intro nonvacuous
    obtain ⟨source, target, signal⟩ := nonvacuous.2
    exact impossiblePair source target signal
  · intro nonvacuous
    obtain ⟨source, target, spacelike⟩ := nonvacuous.2
    exact impossiblePair source target spacelike
  · intro nonvacuous
    obtain ⟨source, target, spacelike⟩ := nonvacuous.2
    exact impossiblePair source target spacelike

theorem finite_propagation_does_not_imply_bell_factorization :
    quietPropagation.FinitePropagation ∧
      ¬PhysicsLogic.Paradigm.Locality.Countermodels.prBox.FactorizesAt
        .selected :=
  ⟨quiet_spacetime_has_finite_propagation,
    PhysicsLogic.Paradigm.Locality.Countermodels.no_signalling_does_not_imply_factorization.2⟩

end Countermodels

end PhysicsLogic.Paradigm.CausalLocality
