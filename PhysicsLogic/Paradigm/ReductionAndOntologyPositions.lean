import PhysicsLogic.Paradigm.ReductionAndEmergence
import PhysicsLogic.Paradigm.SpacetimeAndBackground

/-!
# Reduction, Emergence, and Background Commitments

Derivational reduction, unique microdescription recovery, multiple
realization, and robust macro autonomy are separate commitments.  Likewise,
covariant law form, a fixed physical background, and dynamical background
independence are not interchangeable labels.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.ReductionAndOntologyPositions

open PhysicsLogic.Paradigm.ReductionAndEmergence
open PhysicsLogic.Paradigm.SpacetimeAndBackground

universe uMicro uMacro uBehavior

variable
  {Microdescription : Type uMicro} {Macrodescription : Type uMacro}
  {Behavior : Type uBehavior}

def DerivationalReductionAt
    (context :
      RealizationContext Microdescription Macrodescription Behavior)
    (macroDescription : Macrodescription) (behavior : Behavior) : Prop :=
  context.DerivationBridge ∧
    (∃ micro, context.realizes micro macroDescription) ∧
    ∀ micro,
      context.realizes micro macroDescription →
        context.microSupports micro behavior

def StrictMicroreductionAt
    (context :
      RealizationContext Microdescription Macrodescription Behavior)
    (macroDescription : Macrodescription) (behavior : Behavior) : Prop :=
  DerivationalReductionAt context macroDescription behavior ∧
    context.UniqueMicroRecovery macroDescription

/-- Robust multiple realization of one selected behavior. This does not assert
closed time evolution for every behavior of the macrodescription. -/
def AutonomousEmergenceAt
    (context :
      RealizationContext Microdescription Macrodescription Behavior)
    (macroDescription : Macrodescription) (behavior : Behavior) : Prop :=
  context.MultipleRealization macroDescription ∧
    context.RobustlyRealized macroDescription behavior

/-- The separate nonempty-realizer clause is already supplied by the distinct
realizers. Every physical relation and the selected behavior remain explicit. -/
theorem autonomous_emergence_iff_distinct_realizers_and_supported_behavior
    (context : RealizationContext Microdescription Macrodescription Behavior)
    (macroDescription : Macrodescription) (behavior : Behavior) :
    AutonomousEmergenceAt context macroDescription behavior ↔
      (∃ first second, context.realizes first macroDescription ∧
        context.realizes second macroDescription ∧ first ≠ second) ∧
      context.macroExhibits macroDescription behavior ∧
      ∀ micro, context.realizes micro macroDescription →
        context.microSupports micro behavior := by
  constructor
  · rintro ⟨multiple, _realized, exhibited, supported⟩
    exact ⟨multiple, exhibited, supported⟩
  · rintro ⟨⟨first, second, firstRealizes, secondRealizes, distinct⟩, exhibited, supported⟩
    exact ⟨⟨first, second, firstRealizes, secondRealizes, distinct⟩,
      ⟨first, firstRealizes⟩, exhibited, supported⟩

theorem derivational_reduction_yields_robust_macro_behavior
    (context :
      RealizationContext Microdescription Macrodescription Behavior)
    (macroDescription : Macrodescription) (behavior : Behavior)
    (reduction :
      DerivationalReductionAt context macroDescription behavior) :
    context.RobustlyRealized macroDescription behavior :=
  robust_realization_is_compatible_with_derivational_reduction
    context macroDescription behavior reduction.1 reduction.2.2
      reduction.2.1

theorem strict_microreduction_excludes_autonomous_multiple_realization
    (context :
      RealizationContext Microdescription Macrodescription Behavior)
    (macroDescription : Macrodescription) (behavior : Behavior)
    (strict :
      StrictMicroreductionAt context macroDescription behavior) :
    ¬AutonomousEmergenceAt context macroDescription behavior := by
  intro emergent
  exact
    multiple_realization_excludes_unique_micro_recovery
      context macroDescription emergent.1 strict.2

theorem derivational_reduction_and_autonomous_emergence_are_compatible
    (context :
      RealizationContext Microdescription Macrodescription Behavior)
    (macroDescription : Macrodescription) (behavior : Behavior)
    (reduction :
      DerivationalReductionAt context macroDescription behavior)
    (multiple : context.MultipleRealization macroDescription) :
    DerivationalReductionAt context macroDescription behavior ∧
      AutonomousEmergenceAt context macroDescription behavior :=
  ⟨reduction, multiple,
    derivational_reduction_yields_robust_macro_behavior
      context macroDescription behavior reduction⟩

universe uStructure uModel

variable
  {Structure : Type uStructure} {Model : Type uModel}

def FixedBackgroundCommitmentAt
    (context :
      BackgroundStructureContext Structure Model)
    (candidate : Structure) : Prop :=
  context.FixedPhysicalBackground candidate

def DynamicalBackgroundIndependentCommitmentAt
    (context :
      BackgroundStructureContext Structure Model)
    (candidate : Structure) (model : Model) : Prop :=
  context.BackgroundIndependent ∧
    context.DynamicalStructureIn candidate model

theorem background_independent_commitment_excludes_fixed_candidate
    (context :
      BackgroundStructureContext Structure Model)
    (candidate : Structure) (model : Model)
    (independent :
      DynamicalBackgroundIndependentCommitmentAt
        context candidate model) :
    ¬FixedBackgroundCommitmentAt context candidate :=
  background_independence_excludes_fixed_physical_background
    context independent.1 candidate

namespace Countermodels

inductive TestMicrodescription where
  | first
  | second
  | control
deriving DecidableEq

inductive TestMacrodescription where
  | selected
  | control
deriving DecidableEq

inductive TestBehavior where
  | selected
  | control
deriving DecidableEq

def reducibleAndAutonomous :
    RealizationContext TestMicrodescription TestMacrodescription
      TestBehavior where
  realizes
    | .first, .selected => True
    | .second, .selected => True
    | .control, .control => True
    | _, _ => False
  microSupports
    | .first, .selected => True
    | .second, .selected => True
    | .control, .control => True
    | _, _ => False
  macroExhibits
    | .selected, .selected => True
    | .control, .control => True
    | _, _ => False

theorem derivational_reduction_holds :
    DerivationalReductionAt reducibleAndAutonomous
      .selected .selected := by
  refine ⟨?_, ⟨.first, trivial⟩, ?_⟩
  · intro micro macroDescription behavior realizes supports
    cases micro <;> cases macroDescription <;> cases behavior <;>
      simp_all [reducibleAndAutonomous]
  · intro micro realizes
    cases micro <;> exact realizes

theorem autonomous_emergence_holds :
    AutonomousEmergenceAt reducibleAndAutonomous
      .selected .selected := by
  constructor
  · exact ⟨.first, .second, trivial, trivial, by
      intro equality
      cases equality⟩
  · refine ⟨⟨.first, trivial⟩, trivial, ?_⟩
    intro micro realizes
    cases micro <;> exact realizes

theorem reduction_does_not_exclude_emergent_autonomy :
    DerivationalReductionAt reducibleAndAutonomous
        .selected .selected ∧
      AutonomousEmergenceAt reducibleAndAutonomous
        .selected .selected :=
  ⟨derivational_reduction_holds, autonomous_emergence_holds⟩

theorem emergent_autonomy_does_not_imply_failure_of_reduction :
    AutonomousEmergenceAt reducibleAndAutonomous
        .selected .selected ∧
      DerivationalReductionAt reducibleAndAutonomous
        .selected .selected :=
  ⟨autonomous_emergence_holds, derivational_reduction_holds⟩

theorem ontology_roles_distinguish_microdescriptions_macrobehaviors_and_control_realizations :
    reducibleAndAutonomous.realizes .first .selected ∧
      reducibleAndAutonomous.realizes .second .selected ∧
        ¬reducibleAndAutonomous.realizes .control .selected ∧
          reducibleAndAutonomous.macroExhibits .selected .selected ∧
            ¬reducibleAndAutonomous.macroExhibits .selected .control ∧
              StrictMicroreductionAt reducibleAndAutonomous
                  .control .control ∧
                ¬StrictMicroreductionAt reducibleAndAutonomous
                  .selected .selected := by
  refine ⟨trivial, trivial, id, trivial, id, ?_, ?_⟩
  · refine ⟨⟨derivational_reduction_holds.1, ⟨.control, trivial⟩, ?_⟩,
      ⟨.control, trivial, ?_⟩⟩
    · intro micro realizes
      cases micro <;> exact realizes
    · intro micro realizes
      cases micro <;> simp_all [reducibleAndAutonomous]
  · intro strict
    exact strict_microreduction_excludes_autonomous_multiple_realization
      reducibleAndAutonomous .selected .selected strict
        autonomous_emergence_holds

theorem covariant_fixed_background_realizes_fixed_position :
    FixedBackgroundCommitmentAt
      PhysicsLogic.Paradigm.SpacetimeAndBackground.Countermodels.fixedBackground
      PhysicsLogic.Paradigm.SpacetimeAndBackground.Countermodels.TestStructure.flatMetric :=
  ⟨rfl, rfl, rfl⟩

theorem covariance_is_compatible_with_fixed_background_commitment :
    PhysicsLogic.Paradigm.SpacetimeAndBackground.Countermodels.covariantLaw.LawCovariant .selected ∧
      FixedBackgroundCommitmentAt
        PhysicsLogic.Paradigm.SpacetimeAndBackground.Countermodels.fixedBackground
        PhysicsLogic.Paradigm.SpacetimeAndBackground.Countermodels.TestStructure.flatMetric :=
  ⟨PhysicsLogic.Paradigm.SpacetimeAndBackground.Countermodels.covariant_law_form_does_not_imply_background_independence.1,
    covariant_fixed_background_realizes_fixed_position⟩

theorem source_responsive_geometry_realizes_independent_position :
    DynamicalBackgroundIndependentCommitmentAt
      PhysicsLogic.Paradigm.SpacetimeAndBackground.Countermodels.sourceResponsiveGeometry.toBackgroundStructureContext
      PhysicsLogic.Paradigm.SpacetimeAndBackground.Countermodels.TestStructure.dynamicalMetric
      PhysicsLogic.Paradigm.SpacetimeAndBackground.Countermodels.TestModel.sourced := by
  constructor
  · exact
      PhysicsLogic.Paradigm.SpacetimeAndBackground.Countermodels.source_responsive_geometry_is_background_independent
  · exact
      PhysicsLogic.Paradigm.SpacetimeAndBackground.Countermodels.dynamical_metric_in_sourced_model

end Countermodels

end PhysicsLogic.Paradigm.ReductionAndOntologyPositions
