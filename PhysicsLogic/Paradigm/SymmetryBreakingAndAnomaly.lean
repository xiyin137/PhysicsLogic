import PhysicsLogic.Philosophy.Symmetry

/-!
# Symmetry Breaking and Quantum Current Anomaly

Spontaneous breaking is a phase-relative realization of an exact continuous
symmetry by non-invariant states. A quantum current anomaly removes a
classical conservation law. Mixed-background anomaly semantics remain
paper-local until a second independent paper requires the same inference.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.SymmetryBreakingAndAnomaly

open PhysicsLogic.Philosophy.Symmetry

universe uSymmetry uState uPhase uMode

structure BreakingContext
    (Symmetry : Type uSymmetry) (State : Type uState)
    (Phase : Type uPhase) (Mode : Type uMode) where
  continuousSymmetry : Symmetry → Prop
  exactLawSymmetry : Symmetry → Prop
  stateInPhase : State → Phase → Prop
  symmetryActs : Symmetry → State → State → Prop
  gaplessMode : Symmetry → Phase → Mode → Prop

variable
  {Symmetry : Type uSymmetry} {State : Type uState}
  {Phase : Type uPhase} {Mode : Type uMode}

/--
The phase-relative vocabulary interpreted in the neutral philosophy layer.
The adapter retains exact law symmetry, phase membership, and movement of a
state. It contains no observable, variational, or physical-classification
fields, so it neither affirms nor denies those additional claims.
-/
def BreakingContext.toUnclassifiedSymmetryContext
    (context : BreakingContext Symmetry State Phase Mode) :
    UnclassifiedSymmetryContext Symmetry Unit State Phase where
  lawInvariantUnder := fun _ symmetry =>
    context.exactLawSymmetry symmetry
  stateTransformsTo := context.symmetryActs
  physicallyAdmissible := context.stateInPhase
  selectedStateForLaw := fun _ => context.stateInPhase

/--
An exact continuous symmetry moves one phase member to a distinct member of
the same declared phase scope.  Physical, descriptive, and gauge
classifications remain outside this neutral proposition.
-/
def BreakingContext.SpontaneouslyBrokenIn
    (context : BreakingContext Symmetry State Phase Mode)
    (symmetry : Symmetry) (phase : Phase) : Prop :=
  context.continuousSymmetry symmetry ∧
    context.exactLawSymmetry symmetry ∧
      ∃ state transformed,
        context.stateInPhase state phase ∧
          context.stateInPhase transformed phase ∧
            context.symmetryActs symmetry state transformed ∧
              transformed ≠ state

theorem phase_breaking_iff_continuous_exact_symmetry_with_moved_phase_state
    (context : BreakingContext Symmetry State Phase Mode)
    (symmetry : Symmetry) (phase : Phase) :
    context.SpontaneouslyBrokenIn symmetry phase ↔
      context.continuousSymmetry symmetry ∧
        ∃ state,
          context.toUnclassifiedSymmetryContext
            |>.LawSymmetricMovedStateAt () symmetry state phase := by
  constructor
  · rintro
      ⟨continuous, exact, state, transformed, inPhase,
        transformedInPhase, acts, distinct⟩
    exact
      ⟨continuous, state, exact, inPhase,
        ⟨transformed, transformedInPhase, acts, distinct⟩⟩
  · rintro
      ⟨continuous, state, exact, inPhase,
        ⟨transformed, transformedInPhase, acts, distinct⟩⟩
    exact
      ⟨continuous, exact, state, transformed, inPhase,
        transformedInPhase, acts, distinct⟩

/-- Phase membership here is the source's selected vacuum or equilibrium
family, not the set of all excited configurations. The neutral adapter does
not infer a physical transformation or supply missing action laws. -/
theorem phase_breaking_iff_continuous_exact_symmetry_with_selected_state
    (context : BreakingContext Symmetry State Phase Mode)
    (symmetry : Symmetry) (phase : Phase) :
    context.SpontaneouslyBrokenIn symmetry phase ↔
      context.continuousSymmetry symmetry ∧
        ∃ state,
          context.toUnclassifiedSymmetryContext
            |>.LawSymmetricSelectedMovedStateAt () symmetry state phase := by
  constructor
  · rintro ⟨continuous, exact, state, transformed, inPhase,
      transformedInPhase, acts, distinct⟩
    exact ⟨continuous, state, exact, ⟨inPhase, inPhase⟩,
      transformed, ⟨transformedInPhase, transformedInPhase⟩, acts, distinct⟩
  · rintro ⟨continuous, state, exact, selected,
      transformed, transformedSelected, acts, distinct⟩
    exact ⟨continuous, exact, state, transformed, selected.2,
      transformedSelected.2, acts, distinct⟩

theorem spontaneous_breaking_exhibits_distinct_states_in_one_phase_scope
    (context : BreakingContext Symmetry State Phase Mode)
    (symmetry : Symmetry) (phase : Phase)
    (broken : context.SpontaneouslyBrokenIn symmetry phase) :
    ∃ state transformed,
      context.stateInPhase state phase ∧
        context.stateInPhase transformed phase ∧
          context.symmetryActs symmetry state transformed ∧
            transformed ≠ state :=
  broken.2.2

def BreakingContext.HasGoldstoneMode
    (context : BreakingContext Symmetry State Phase Mode)
    (symmetry : Symmetry) (phase : Phase) : Prop :=
  ∃ mode, context.gaplessMode symmetry phase mode

def BreakingContext.GoldstoneBridge
    (context : BreakingContext Symmetry State Phase Mode) : Prop :=
  ∀ symmetry phase,
    context.SpontaneouslyBrokenIn symmetry phase →
      context.HasGoldstoneMode symmetry phase

theorem broken_continuous_symmetry_has_gapless_mode_through_bridge
    (context : BreakingContext Symmetry State Phase Mode)
    (symmetry : Symmetry) (phase : Phase)
    (broken : context.SpontaneouslyBrokenIn symmetry phase)
    (bridge : context.GoldstoneBridge) :
    context.HasGoldstoneMode symmetry phase :=
  bridge symmetry phase broken

universe uAnomalySymmetry

structure CurrentAnomalyContext
    (Symmetry : Type uAnomalySymmetry) where
  classicalCurrentConserved : Symmetry → Prop
  quantumCurrentConserved : Symmetry → Prop
  hasQuantumCurrentAnomaly : Symmetry → Prop

variable
  {AnomalySymmetry : Type uAnomalySymmetry}

def CurrentAnomalyContext.QuantumCurrentObstruction
    (context : CurrentAnomalyContext AnomalySymmetry)
    (symmetry : AnomalySymmetry) : Prop :=
  context.classicalCurrentConserved symmetry ∧
    ¬context.quantumCurrentConserved symmetry

def CurrentAnomalyContext.QuantumObstructionCriterion
    (context : CurrentAnomalyContext AnomalySymmetry) : Prop :=
  ∀ symmetry,
    context.QuantumCurrentObstruction symmetry →
      context.hasQuantumCurrentAnomaly symmetry

theorem classical_conservation_can_fail_quantum_mechanically
    (context : CurrentAnomalyContext AnomalySymmetry)
    (symmetry : AnomalySymmetry)
    (obstruction : context.QuantumCurrentObstruction symmetry)
    (criterion : context.QuantumObstructionCriterion) :
    context.hasQuantumCurrentAnomaly symmetry ∧
      context.classicalCurrentConserved symmetry ∧
      ¬context.quantumCurrentConserved symmetry :=
  ⟨criterion symmetry obstruction, obstruction⟩

namespace Countermodels

inductive TestState where
  | symmetric
  | selected
  | transformed
  | control
deriving DecidableEq

inductive BreakingSymmetry where
  | selected
  | excluded
  | control
deriving DecidableEq

inductive TestPhase where
  | broken
  | symmetric
  | control
deriving DecidableEq

inductive TestMode where
  | selected
  | control
deriving DecidableEq

def brokenPhaseModel :
    BreakingContext BreakingSymmetry TestState TestPhase TestMode where
  continuousSymmetry
    | .selected => True
    | .control => True
    | .excluded => False
  exactLawSymmetry
    | .selected => True
    | .control => True
    | .excluded => False
  stateInPhase
    | .selected, .broken => True
    | .transformed, .broken => True
    | .symmetric, .symmetric => True
    | .control, .control => True
    | _, _ => False
  symmetryActs
    | .selected, .selected, .transformed => True
    | .control, .control, .control => True
    | _, _, _ => False
  gaplessMode
    | .control, .control, .control => True
    | _, _, _ => False

theorem exact_law_symmetry_and_noninvariant_phase_state_realize_breaking :
    brokenPhaseModel.SpontaneouslyBrokenIn .selected .broken := by
  refine ⟨trivial, trivial, .selected, .transformed,
    trivial, trivial, trivial, ?_⟩
  intro equality
  cases equality

theorem broken_phase_model_realizes_continuous_exact_symmetry_with_moved_state :
    brokenPhaseModel.continuousSymmetry .selected ∧
      ∃ state,
        brokenPhaseModel.toUnclassifiedSymmetryContext
          |>.LawSymmetricMovedStateAt () .selected state .broken :=
  (phase_breaking_iff_continuous_exact_symmetry_with_moved_phase_state
    brokenPhaseModel .selected .broken).mp
      exact_law_symmetry_and_noninvariant_phase_state_realize_breaking

theorem one_selected_phase_orbit_does_not_supply_the_full_selected_action :
    brokenPhaseModel.SpontaneouslyBrokenIn .selected .broken ∧
      ¬brokenPhaseModel.toUnclassifiedSymmetryContext.SelectedActionAt
        () .selected .broken := by
  refine ⟨exact_law_symmetry_and_noninvariant_phase_state_realize_breaking, ?_⟩
  intro action
  obtain ⟨target, _selected, acts⟩ := action.2 .transformed ⟨trivial, trivial⟩
  cases target <;> exact acts

theorem spontaneous_breaking_does_not_contain_goldstone_calculation :
    brokenPhaseModel.SpontaneouslyBrokenIn .selected .broken ∧
      ¬brokenPhaseModel.HasGoldstoneMode .selected .broken := by
  constructor
  · exact
      exact_law_symmetry_and_noninvariant_phase_state_realize_breaking
  · intro mode
    rcases mode with ⟨candidateMode, gapless⟩
    cases candidateMode <;> exact gapless

theorem broken_phase_distinguishes_symmetries_states_phases_and_gapless_controls :
    brokenPhaseModel.continuousSymmetry .selected ∧
      ¬brokenPhaseModel.continuousSymmetry .excluded ∧
      brokenPhaseModel.exactLawSymmetry .selected ∧
      brokenPhaseModel.stateInPhase .selected .broken ∧
      brokenPhaseModel.stateInPhase .transformed .broken ∧
      ¬brokenPhaseModel.stateInPhase .symmetric .broken ∧
      brokenPhaseModel.symmetryActs
        .selected .selected .transformed ∧
      ¬brokenPhaseModel.gaplessMode .selected .broken .selected ∧
      brokenPhaseModel.stateInPhase .control .control ∧
      brokenPhaseModel.symmetryActs .control .control .control ∧
      brokenPhaseModel.HasGoldstoneMode .control .control := by
  refine ⟨trivial, id, trivial, trivial, trivial, id, trivial, id,
    trivial, trivial, .control, trivial⟩

def symmetricPhaseModel :
    BreakingContext BreakingSymmetry TestState TestPhase TestMode where
  continuousSymmetry
    | .selected => True
    | .control => True
    | .excluded => False
  exactLawSymmetry
    | .selected => True
    | .control => True
    | .excluded => False
  stateInPhase
    | .symmetric, .symmetric => True
    | .control, .control => True
    | _, _ => False
  symmetryActs
    | .selected, .symmetric, .symmetric => True
    | .control, .control, .control => True
    | _, _, _ => False
  gaplessMode
    | .control, .control, .control => True
    | _, _, _ => False

theorem exact_symmetry_does_not_imply_spontaneous_breaking :
    symmetricPhaseModel.exactLawSymmetry .selected ∧
      ¬symmetricPhaseModel.SpontaneouslyBrokenIn .selected .symmetric := by
  constructor
  · trivial
  · intro broken
    obtain
      ⟨state, targetState, inPhase, transformedInPhase, acts, distinct⟩ :=
        broken.2.2
    cases state <;> cases targetState <;>
      simp [symmetricPhaseModel] at inPhase transformedInPhase acts distinct

def phaseEscapeModel :
    BreakingContext BreakingSymmetry TestState TestPhase TestMode where
  continuousSymmetry
    | .selected => True
    | .control => True
    | .excluded => False
  exactLawSymmetry
    | .selected => True
    | .control => True
    | .excluded => False
  stateInPhase
    | .selected, .broken => True
    | .transformed, .symmetric => True
    | .control, .control => True
    | _, _ => False
  symmetryActs
    | .selected, .selected, .transformed => True
    | .control, .control, .control => True
    | _, _, _ => False
  gaplessMode
    | .control, .control, .control => True
    | _, _, _ => False

theorem moving_a_phase_state_outside_the_phase_is_not_spontaneous_breaking :
    phaseEscapeModel.continuousSymmetry .selected ∧
      phaseEscapeModel.exactLawSymmetry .selected ∧
        phaseEscapeModel.stateInPhase .selected .broken ∧
          phaseEscapeModel.symmetryActs
            .selected .selected .transformed ∧
            TestState.transformed ≠ TestState.selected ∧
              ¬phaseEscapeModel.SpontaneouslyBrokenIn .selected .broken := by
  refine ⟨trivial, trivial, trivial, trivial, by decide, ?_⟩
  rintro
    ⟨_continuous, _exact, state, target,
      _sourceInPhase, targetInPhase, acts, _distinct⟩
  cases state <;> cases target <;>
    simp [phaseEscapeModel] at targetInPhase acts

inductive TestSymmetry where
  | axial
  | conserved
  | control
deriving DecidableEq

def currentAnomalyModel : CurrentAnomalyContext TestSymmetry where
  classicalCurrentConserved
    | .axial => True
    | .conserved => True
    | .control => True
  quantumCurrentConserved
    | .axial => False
    | .conserved => True
    | .control => True
  hasQuantumCurrentAnomaly
    | .axial => True
    | .conserved => False
    | .control => False

theorem axial_current_has_quantum_obstruction :
    currentAnomalyModel.QuantumCurrentObstruction .axial :=
  ⟨trivial, id⟩

theorem axial_quantum_obstruction_criterion :
    currentAnomalyModel.QuantumObstructionCriterion := by
  intro symmetry obstruction
  cases symmetry with
  | axial => exact trivial
  | conserved => exact False.elim (obstruction.2 trivial)
  | control => exact False.elim (obstruction.2 trivial)

theorem quantum_anomaly_preserves_classical_symmetry_claim :
    currentAnomalyModel.hasQuantumCurrentAnomaly .axial ∧
      currentAnomalyModel.classicalCurrentConserved .axial ∧
      ¬currentAnomalyModel.quantumCurrentConserved .axial :=
  classical_conservation_can_fail_quantum_mechanically
    currentAnomalyModel .axial
      axial_current_has_quantum_obstruction
      axial_quantum_obstruction_criterion

theorem anomalous_and_conserved_currents_have_distinct_control_semantics :
    currentAnomalyModel.classicalCurrentConserved .axial ∧
      ¬currentAnomalyModel.quantumCurrentConserved .axial ∧
      currentAnomalyModel.hasQuantumCurrentAnomaly .axial ∧
      currentAnomalyModel.classicalCurrentConserved .conserved ∧
      currentAnomalyModel.quantumCurrentConserved .conserved ∧
      ¬currentAnomalyModel.hasQuantumCurrentAnomaly .conserved ∧
      currentAnomalyModel.classicalCurrentConserved .control ∧
      currentAnomalyModel.quantumCurrentConserved .control ∧
      ¬currentAnomalyModel.hasQuantumCurrentAnomaly .control := by
  simp [currentAnomalyModel]

end Countermodels

end PhysicsLogic.Paradigm.SymmetryBreakingAndAnomaly
