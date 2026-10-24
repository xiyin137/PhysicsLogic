import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ReductionAndEmergence
import Mathlib.Tactic

/-!
# Parent-Action Dual Reduction

Rocek-Verlinde 1991 and de la Ossa-Quevedo 1992 independently use the same
narrow technical construction. A selected symmetry of an original action is
gauged in a parent action with an auxiliary gauge field and a constraint
field. Eliminating the constraint field recovers the original action, while
eliminating the auxiliary field produces a dual action.

The framework does not assert that the original and dual descriptions are
globally equivalent, physically dual, conformal, or related by any particular
field transformation. Those conclusions and their global qualifications
remain paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ReductionAndEmergence

universe
  uDescription uSystem uSymmetry uOriginalAction uParentAction uDualAction
  uAuxiliaryField uConstraintField uRegime uTheory uWorld uDerivation

/-- The selected gauged parent construction before either elimination. -/
structure ParentActionReductionMicrodescription
    (Description : Type uDescription)
    (System : Type uSystem)
    (Symmetry : Type uSymmetry)
    (OriginalAction : Type uOriginalAction)
    (ParentAction : Type uParentAction)
    (AuxiliaryField : Type uAuxiliaryField)
    (ConstraintField : Type uConstraintField)
    (Regime : Type uRegime) where
  description : Description
  system : System
  symmetry : Symmetry
  originalAction : OriginalAction
  parentAction : ParentAction
  auxiliaryField : AuxiliaryField
  constraintField : ConstraintField
  regime : Regime

/-- The original action recovered by eliminating the constraint field. -/
structure RecoveredOriginalActionDescription
    (OriginalAction : Type uOriginalAction) (Regime : Type uRegime) where
  action : OriginalAction
  regime : Regime

/-- The dual action produced by eliminating the auxiliary field. -/
structure ProducedDualActionDescription
    (DualAction : Type uDualAction) (Regime : Type uRegime) where
  action : DualAction
  regime : Regime

/-- The selected original-action recovery output. -/
structure OriginalActionRecoveryBehavior
    (OriginalAction : Type uOriginalAction) where
  action : OriginalAction

/-- The selected dual-action production output. -/
structure DualActionProductionBehavior
    (DualAction : Type uDualAction) where
  action : DualAction

/--
The proof-free paired output of one local parent-action construction. It
retains the recovered original action, produced dual action, and regime, but
no equivalence, path-integral, or global-duality conclusion.
-/
structure ParentActionDualReductionPhenomenon
    (OriginalAction : Type uOriginalAction)
    (DualAction : Type uDualAction)
    (Regime : Type uRegime) where
  originalAction : OriginalAction
  dualAction : DualAction
  regime : Regime

structure ParentActionDualReductionModel
    (Description : Type uDescription)
    (System : Type uSystem)
    (Symmetry : Type uSymmetry)
    (OriginalAction : Type uOriginalAction)
    (ParentAction : Type uParentAction)
    (DualAction : Type uDualAction)
    (AuxiliaryField : Type uAuxiliaryField)
    (ConstraintField : Type uConstraintField)
    (Regime : Type uRegime) where
  description : Description
  system : System
  symmetry : Symmetry
  originalAction : OriginalAction
  parentAction : ParentAction
  dualAction : DualAction
  auxiliaryField : AuxiliaryField
  constraintField : ConstraintField
  regime : Regime
  validAt : Description -> Regime -> Prop
  systemDescribedByAt :
    System -> Description -> OriginalAction -> Regime -> Prop
  symmetryActsOnOriginalAt :
    Symmetry -> OriginalAction -> System -> Regime -> Prop
  parentGaugesSymmetryAt :
    ParentAction -> Symmetry -> OriginalAction -> Regime -> Prop
  constraintImposesAuxiliaryFlatnessAt :
    ConstraintField -> AuxiliaryField -> ParentAction -> Regime -> Prop
  gaugeFixingAdmissibleAt :
    AuxiliaryField -> Symmetry -> ParentAction -> Regime -> Prop
  constraintEliminationRecoversOriginalAt :
    ConstraintField -> ParentAction -> OriginalAction -> Regime -> Prop
  auxiliaryEliminationProducesDualAt :
    AuxiliaryField -> ParentAction -> DualAction -> Regime -> Prop

/--
Proof-free source description of one paper-local parent-action derivation.
The selected model and derivation token are retained, but no setup,
elimination output, or equivalence conclusion is stored as evidence.
-/
structure ParentActionDualReductionSourceDescription
    (Description : Type uDescription)
    (System : Type uSystem)
    (Symmetry : Type uSymmetry)
    (OriginalAction : Type uOriginalAction)
    (ParentAction : Type uParentAction)
    (DualAction : Type uDualAction)
    (AuxiliaryField : Type uAuxiliaryField)
    (ConstraintField : Type uConstraintField)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  model :
    ParentActionDualReductionModel
      Description System Symmetry OriginalAction ParentAction DualAction
        AuxiliaryField ConstraintField Regime
  sourceDerivation : Derivation

/--
Source-sensitive structural-explanation constraint for one local parent
construction. It keeps the proof-free parent-action microdescription, one
typed paper derivation, and its proposition-valued realization relation, but
no elimination output or equivalence conclusion.
-/
structure ParentActionDualReductionExplanationSourceConstraint
    (Description : Type uDescription)
    (System : Type uSystem)
    (Symmetry : Type uSymmetry)
    (OriginalAction : Type uOriginalAction)
    (ParentAction : Type uParentAction)
    (DualAction : Type uDualAction)
    (AuxiliaryField : Type uAuxiliaryField)
    (ConstraintField : Type uConstraintField)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  parentAction :
    ParentActionReductionMicrodescription
      Description System Symmetry OriginalAction ParentAction AuxiliaryField
        ConstraintField Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

namespace ParentActionDualReductionModel

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {Symmetry : Type uSymmetry}
  {OriginalAction : Type uOriginalAction}
  {ParentAction : Type uParentAction}
  {DualAction : Type uDualAction}
  {AuxiliaryField : Type uAuxiliaryField}
  {ConstraintField : Type uConstraintField}
  {Regime : Type uRegime}

/--
The model-native stopping point of the shared construction. The valid system,
selected symmetry, gauged parent action, flatness constraint, admissible gauge
fixing, and both elimination outputs hold together directly at one model,
without relying on implication-valued reduction calculations whose setup may
be absent.
-/
def NonvacuousParentActionDualReductionAt
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime) : Prop :=
  model.validAt model.description model.regime ∧
    model.systemDescribedByAt
        model.system model.description model.originalAction model.regime ∧
      model.symmetryActsOnOriginalAt
          model.symmetry model.originalAction model.system model.regime ∧
        model.parentGaugesSymmetryAt
            model.parentAction model.symmetry model.originalAction
              model.regime ∧
          model.constraintImposesAuxiliaryFlatnessAt
              model.constraintField model.auxiliaryField model.parentAction
                model.regime ∧
            model.gaugeFixingAdmissibleAt
                model.auxiliaryField model.symmetry model.parentAction
                  model.regime ∧
              model.constraintEliminationRecoversOriginalAt
                  model.constraintField model.parentAction
                    model.originalAction model.regime ∧
                model.auxiliaryEliminationProducesDualAt
                  model.auxiliaryField model.parentAction model.dualAction
                    model.regime

/-- The model-native parent-action setup shared by both eliminations. -/
def ReductionSetup
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime) : Prop :=
  model.validAt model.description model.regime ∧
    model.systemDescribedByAt
        model.system model.description model.originalAction model.regime ∧
      model.symmetryActsOnOriginalAt
          model.symmetry model.originalAction model.system model.regime ∧
        model.parentGaugesSymmetryAt
            model.parentAction model.symmetry model.originalAction
              model.regime ∧
          model.constraintImposesAuxiliaryFlatnessAt
              model.constraintField model.auxiliaryField model.parentAction
                model.regime ∧
            model.gaugeFixingAdmissibleAt
              model.auxiliaryField model.symmetry model.parentAction
                model.regime

def selectedParentActionMicrodescription
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime) :
    ParentActionReductionMicrodescription
      Description System Symmetry OriginalAction ParentAction AuxiliaryField
        ConstraintField Regime where
  description := model.description
  system := model.system
  symmetry := model.symmetry
  originalAction := model.originalAction
  parentAction := model.parentAction
  auxiliaryField := model.auxiliaryField
  constraintField := model.constraintField
  regime := model.regime

def selectedRecoveredOriginalDescription
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime) :
    RecoveredOriginalActionDescription OriginalAction Regime where
  action := model.originalAction
  regime := model.regime

def selectedProducedDualDescription
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime) :
    ProducedDualActionDescription DualAction Regime where
  action := model.dualAction
  regime := model.regime

def selectedOriginalRecoveryBehavior
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime) :
    OriginalActionRecoveryBehavior OriginalAction where
  action := model.originalAction

def selectedDualProductionBehavior
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime) :
    DualActionProductionBehavior DualAction where
  action := model.dualAction

/-- The paired local elimination output selected by this parent model. -/
def selectedParentActionDualReductionPhenomenon
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime) :
    ParentActionDualReductionPhenomenon
      OriginalAction DualAction Regime where
  originalAction := model.originalAction
  dualAction := model.dualAction
  regime := model.regime

/-- Source-sensitive structural constraint selected by this parent model. -/
def selectedParentActionDualReductionExplanationSourceConstraint
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    ParentActionDualReductionExplanationSourceConstraint
      Description System Symmetry OriginalAction ParentAction DualAction
        AuxiliaryField ConstraintField Regime Derivation where
  parentAction := model.selectedParentActionMicrodescription
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- Derivational semantics for constraint-field elimination. -/
def toOriginalDerivationalReductionContext
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime) :
    RealizationContext
      (ParentActionReductionMicrodescription
        Description System Symmetry OriginalAction ParentAction AuxiliaryField
          ConstraintField Regime)
      (RecoveredOriginalActionDescription OriginalAction Regime)
      (OriginalActionRecoveryBehavior OriginalAction) where
  realizes := fun micro macroDescription =>
    micro = model.selectedParentActionMicrodescription ∧
      macroDescription = model.selectedRecoveredOriginalDescription ∧
        model.ReductionSetup
  microSupports := fun micro behavior =>
    micro = model.selectedParentActionMicrodescription ∧
      behavior = model.selectedOriginalRecoveryBehavior ∧
        model.constraintEliminationRecoversOriginalAt
          model.constraintField model.parentAction model.originalAction
            model.regime
  macroExhibits := fun macroDescription behavior =>
    macroDescription = model.selectedRecoveredOriginalDescription ∧
      behavior = model.selectedOriginalRecoveryBehavior ∧
        model.constraintEliminationRecoversOriginalAt
          model.constraintField model.parentAction model.originalAction
            model.regime

/-- Derivational semantics for auxiliary-field elimination. -/
def toDualDerivationalReductionContext
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime) :
    RealizationContext
      (ParentActionReductionMicrodescription
        Description System Symmetry OriginalAction ParentAction AuxiliaryField
          ConstraintField Regime)
      (ProducedDualActionDescription DualAction Regime)
      (DualActionProductionBehavior DualAction) where
  realizes := fun micro macroDescription =>
    micro = model.selectedParentActionMicrodescription ∧
      macroDescription = model.selectedProducedDualDescription ∧
        model.ReductionSetup
  microSupports := fun micro behavior =>
    micro = model.selectedParentActionMicrodescription ∧
      behavior = model.selectedDualProductionBehavior ∧
        model.auxiliaryEliminationProducesDualAt
          model.auxiliaryField model.parentAction model.dualAction model.regime
  macroExhibits := fun macroDescription behavior =>
    macroDescription = model.selectedProducedDualDescription ∧
      behavior = model.selectedDualProductionBehavior ∧
        model.auxiliaryEliminationProducesDualAt
          model.auxiliaryField model.parentAction model.dualAction model.regime

def DirectOriginalActionDerivationalReductionAt
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime) : Prop :=
  model.toOriginalDerivationalReductionContext.DerivationBridge ∧
    model.toOriginalDerivationalReductionContext.realizes
        model.selectedParentActionMicrodescription
          model.selectedRecoveredOriginalDescription ∧
      model.toOriginalDerivationalReductionContext.microSupports
          model.selectedParentActionMicrodescription
            model.selectedOriginalRecoveryBehavior ∧
        model.toOriginalDerivationalReductionContext.macroExhibits
          model.selectedRecoveredOriginalDescription
            model.selectedOriginalRecoveryBehavior

def DirectDualActionDerivationalReductionAt
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime) : Prop :=
  model.toDualDerivationalReductionContext.DerivationBridge ∧
    model.toDualDerivationalReductionContext.realizes
        model.selectedParentActionMicrodescription
          model.selectedProducedDualDescription ∧
      model.toDualDerivationalReductionContext.microSupports
          model.selectedParentActionMicrodescription
            model.selectedDualProductionBehavior ∧
        model.toDualDerivationalReductionContext.macroExhibits
          model.selectedProducedDualDescription
            model.selectedDualProductionBehavior

/-- Both eliminations are realized, without any equivalence conclusion. -/
def DirectParentActionDualDerivationalReductionsAt
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime) : Prop :=
  model.DirectOriginalActionDerivationalReductionAt ∧
    model.DirectDualActionDerivationalReductionAt

theorem original_recovery_realizes_derivational_reduction
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime)
    (setup : model.ReductionSetup)
    (recovered :
      model.constraintEliminationRecoversOriginalAt
        model.constraintField model.parentAction model.originalAction
          model.regime) :
    model.DirectOriginalActionDerivationalReductionAt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro micro macroDescription behavior realizes supports
    exact ⟨realizes.2.1, supports.2.1, supports.2.2⟩
  · exact ⟨rfl, rfl, setup⟩
  · exact ⟨rfl, rfl, recovered⟩
  · exact ⟨rfl, rfl, recovered⟩

theorem dual_production_realizes_derivational_reduction
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime)
    (setup : model.ReductionSetup)
    (produced :
      model.auxiliaryEliminationProducesDualAt
        model.auxiliaryField model.parentAction model.dualAction model.regime) :
    model.DirectDualActionDerivationalReductionAt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro micro macroDescription behavior realizes supports
    exact ⟨realizes.2.1, supports.2.1, supports.2.2⟩
  · exact ⟨rfl, rfl, setup⟩
  · exact ⟨rfl, rfl, produced⟩
  · exact ⟨rfl, rfl, produced⟩

theorem
    nonvacuous_parent_action_reduction_realizes_both_derivational_reductions
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime)
    (result : model.NonvacuousParentActionDualReductionAt) :
    model.DirectParentActionDualDerivationalReductionsAt := by
  rcases result with
    ⟨valid, described, symmetry, parent, flatness, gauge, recovered, produced⟩
  have setup : model.ReductionSetup :=
    ⟨valid, described, symmetry, parent, flatness, gauge⟩
  exact
    ⟨model.original_recovery_realizes_derivational_reduction setup recovered,
      model.dual_production_realizes_derivational_reduction setup produced⟩

end ParentActionDualReductionModel

structure ParentActionDualReductionTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (System : Type uSystem)
    (Symmetry : Type uSymmetry)
    (OriginalAction : Type uOriginalAction)
    (ParentAction : Type uParentAction)
    (DualAction : Type uDualAction)
    (AuxiliaryField : Type uAuxiliaryField)
    (ConstraintField : Type uConstraintField)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    ParentActionDualReductionModel
      Description System Symmetry OriginalAction ParentAction DualAction
        AuxiliaryField ConstraintField Regime

structure ParentActionDualReductionWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (Symmetry : Type uSymmetry)
    (OriginalAction : Type uOriginalAction)
    (ParentAction : Type uParentAction)
    (DualAction : Type uDualAction)
    (AuxiliaryField : Type uAuxiliaryField)
    (ConstraintField : Type uConstraintField)
    (Regime : Type uRegime) where
  world : World
  model :
    ParentActionDualReductionModel
      Description System Symmetry OriginalAction ParentAction DualAction
        AuxiliaryField ConstraintField Regime

inductive ParentActionDualReductionClaim where
  | selectedParentActionSemantics
  | validDescription
  | selectedSystem
  | selectedSymmetry
  | parentGauging
  | constraintFlatness
  | admissibleGaugeFixing
  | originalReductionCalculation
  | recoveredOriginal
  | dualReductionCalculation
  | producedDual
  | routeApplicable
  | nonvacuousParentActionDualReduction
  | establishedParentActionDualReduction
deriving DecidableEq, Repr

structure ParentActionDualReductionInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (Symmetry : Type uSymmetry)
    (OriginalAction : Type uOriginalAction)
    (ParentAction : Type uParentAction)
    (DualAction : Type uDualAction)
    (AuxiliaryField : Type uAuxiliaryField)
    (ConstraintField : Type uConstraintField)
    (Regime : Type uRegime) where
  theoryUsesParentActionModel :
    Theory ->
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime -> Prop
  parentActionModelRepresentsWorld :
    ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime ->
      World -> Prop
  theoryClaim :
    Theory ->
      ParentActionDualReductionModel
          Description System Symmetry OriginalAction ParentAction DualAction
            AuxiliaryField ConstraintField Regime ->
        ParentActionDualReductionClaim -> Prop
  physicalClaim :
    World ->
      ParentActionDualReductionModel
          Description System Symmetry OriginalAction ParentAction DualAction
            AuxiliaryField ConstraintField Regime ->
        ParentActionDualReductionClaim -> Prop

structure ParentActionDualReductionContext
    (Description : Type uDescription)
    (System : Type uSystem)
    (Symmetry : Type uSymmetry)
    (OriginalAction : Type uOriginalAction)
    (ParentAction : Type uParentAction)
    (DualAction : Type uDualAction)
    (AuxiliaryField : Type uAuxiliaryField)
    (ConstraintField : Type uConstraintField)
    (Regime : Type uRegime) where
  selectedDescription : Description
  selectedSystem : System
  selectedSymmetry : Symmetry
  selectedOriginalAction : OriginalAction
  selectedParentAction : ParentAction
  selectedDualAction : DualAction
  selectedAuxiliaryField : AuxiliaryField
  selectedConstraintField : ConstraintField
  selectedRegime : Regime
  validAt : Description -> Regime -> Prop
  systemDescribedByAt :
    System -> Description -> OriginalAction -> Regime -> Prop
  symmetryActsOnOriginalAt :
    Symmetry -> OriginalAction -> System -> Regime -> Prop
  parentGaugesSymmetryAt :
    ParentAction -> Symmetry -> OriginalAction -> Regime -> Prop
  constraintImposesAuxiliaryFlatnessAt :
    ConstraintField -> AuxiliaryField -> ParentAction -> Regime -> Prop
  gaugeFixingAdmissibleAt :
    AuxiliaryField -> Symmetry -> ParentAction -> Regime -> Prop
  constraintEliminationRecoversOriginalAt :
    ConstraintField -> ParentAction -> OriginalAction -> Regime -> Prop
  auxiliaryEliminationProducesDualAt :
    AuxiliaryField -> ParentAction -> DualAction -> Regime -> Prop

namespace ParentActionDualReductionContext

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {Symmetry : Type uSymmetry}
  {OriginalAction : Type uOriginalAction}
  {ParentAction : Type uParentAction}
  {DualAction : Type uDualAction}
  {AuxiliaryField : Type uAuxiliaryField}
  {ConstraintField : Type uConstraintField}
  {Regime : Type uRegime}
  (context :
    ParentActionDualReductionContext
      Description System Symmetry OriginalAction ParentAction DualAction
        AuxiliaryField ConstraintField Regime)

def modelAt :
    ParentActionDualReductionModel
      Description System Symmetry OriginalAction ParentAction DualAction
        AuxiliaryField ConstraintField Regime where
  description := context.selectedDescription
  system := context.selectedSystem
  symmetry := context.selectedSymmetry
  originalAction := context.selectedOriginalAction
  parentAction := context.selectedParentAction
  dualAction := context.selectedDualAction
  auxiliaryField := context.selectedAuxiliaryField
  constraintField := context.selectedConstraintField
  regime := context.selectedRegime
  validAt := context.validAt
  systemDescribedByAt := context.systemDescribedByAt
  symmetryActsOnOriginalAt := context.symmetryActsOnOriginalAt
  parentGaugesSymmetryAt := context.parentGaugesSymmetryAt
  constraintImposesAuxiliaryFlatnessAt :=
    context.constraintImposesAuxiliaryFlatnessAt
  gaugeFixingAdmissibleAt := context.gaugeFixingAdmissibleAt
  constraintEliminationRecoversOriginalAt :=
    context.constraintEliminationRecoversOriginalAt
  auxiliaryEliminationProducesDualAt :=
    context.auxiliaryEliminationProducesDualAt

def SelectedParentActionSemanticsAt
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime) : Prop :=
  model = context.modelAt

/-- The exact model and typed paper-local derivation selected as a source. -/
def selectedParentActionDualReductionSourceDescription
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation) :
    ParentActionDualReductionSourceDescription
      Description System Symmetry OriginalAction ParentAction DualAction
        AuxiliaryField ConstraintField Regime Derivation where
  model := model
  sourceDerivation := sourceDerivation

def ParentActionReductionSetupAt
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime) : Prop :=
  context.SelectedParentActionSemanticsAt model ∧
    model.validAt model.description model.regime ∧
      model.systemDescribedByAt
        model.system model.description model.originalAction model.regime ∧
      model.symmetryActsOnOriginalAt
        model.symmetry model.originalAction model.system model.regime ∧
      model.parentGaugesSymmetryAt
        model.parentAction model.symmetry model.originalAction model.regime ∧
      model.constraintImposesAuxiliaryFlatnessAt
        model.constraintField model.auxiliaryField model.parentAction
          model.regime ∧
      model.gaugeFixingAdmissibleAt
        model.auxiliaryField model.symmetry model.parentAction model.regime

def OriginalReductionCalculationAt
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime) : Prop :=
  context.ParentActionReductionSetupAt model ->
    model.constraintEliminationRecoversOriginalAt
      model.constraintField model.parentAction model.originalAction model.regime

def DualReductionCalculationAt
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime) : Prop :=
  context.ParentActionReductionSetupAt model ->
    model.auxiliaryEliminationProducesDualAt
      model.auxiliaryField model.parentAction model.dualAction model.regime

def ParentActionDualReductionRouteApplicableAt
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime) : Prop :=
  context.ParentActionReductionSetupAt model ∧
    context.OriginalReductionCalculationAt model ∧
      context.DualReductionCalculationAt model

/--
Ordinary structural semantics for one selected local parent-action route.
The constraint is the proof-free gauged parent construction. Satisfaction
requires the complete raw two-elimination route; the explained phenomenon is
the direct paired original/dual output at the same selected model.
-/
def toStructuralExplanationContext
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime) :
    StructuralExplanationContext
      (ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime)
      (ParentActionReductionMicrodescription
        Description System Symmetry OriginalAction ParentAction AuxiliaryField
          ConstraintField Regime)
      (ParentActionDualReductionPhenomenon
        OriginalAction DualAction Regime)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint = model.selectedParentActionMicrodescription ∧
        scope = () ∧
          context.ParentActionDualReductionRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon = model.selectedParentActionDualReductionPhenomenon ∧
        scope = () ∧
          candidate.NonvacuousParentActionDualReductionAt

/-- Ordinary structural explanation of one local parent-action route. -/
def DirectStructuralParentActionDualReductionExplanationAt
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime) : Prop :=
  (context.toStructuralExplanationContext model)
    |>.StructurallyExplains model
      model.selectedParentActionDualReductionPhenomenon ()

/--
Source-sensitive structural semantics for one selected local parent-action
route. The source constraint adds one typed paper derivation and its
realization relation without storing an established endpoint or reduction.
-/
def toSourceStructuralExplanationContext
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime)
      (ParentActionDualReductionExplanationSourceConstraint
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime Derivation)
      (ParentActionDualReductionPhenomenon
        OriginalAction DualAction Regime)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint =
          model.selectedParentActionDualReductionExplanationSourceConstraint
            sourceDerivation derivationObtains ∧
        scope = () ∧
          derivationObtains sourceDerivation ∧
            context.ParentActionDualReductionRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon = model.selectedParentActionDualReductionPhenomenon ∧
        scope = () ∧
          candidate.NonvacuousParentActionDualReductionAt

/-- Source-sensitive structural explanation of one local parent-action route. -/
def DirectSourceStructuralParentActionDualReductionExplanationAt
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext
      model sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedParentActionDualReductionPhenomenon ()

/--
Source-sensitive derivational semantics for recovering the original action.
The paper-local derivation and elimination calculation support the output;
the output itself is not part of the source description.
-/
def toSourceOriginalDerivationalReductionContext
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    RealizationContext
      (ParentActionDualReductionSourceDescription
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime Derivation)
      (RecoveredOriginalActionDescription OriginalAction Regime)
      (OriginalActionRecoveryBehavior OriginalAction) where
  realizes := fun source recoveredDescription =>
    source =
        selectedParentActionDualReductionSourceDescription
          model sourceDerivation ∧
      recoveredDescription = model.selectedRecoveredOriginalDescription ∧
        context.ParentActionReductionSetupAt model
  microSupports := fun source behavior =>
    source =
        selectedParentActionDualReductionSourceDescription
          model sourceDerivation ∧
      behavior = model.selectedOriginalRecoveryBehavior ∧
        derivationObtains sourceDerivation ∧
          context.OriginalReductionCalculationAt model
  macroExhibits := fun recoveredDescription behavior =>
    recoveredDescription = model.selectedRecoveredOriginalDescription ∧
      behavior = model.selectedOriginalRecoveryBehavior ∧
        model.constraintEliminationRecoversOriginalAt
          model.constraintField model.parentAction model.originalAction
            model.regime

/-- Source-sensitive derivational semantics for producing the dual action. -/
def toSourceDualDerivationalReductionContext
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    RealizationContext
      (ParentActionDualReductionSourceDescription
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime Derivation)
      (ProducedDualActionDescription DualAction Regime)
      (DualActionProductionBehavior DualAction) where
  realizes := fun source producedDescription =>
    source =
        selectedParentActionDualReductionSourceDescription
          model sourceDerivation ∧
      producedDescription = model.selectedProducedDualDescription ∧
        context.ParentActionReductionSetupAt model
  microSupports := fun source behavior =>
    source =
        selectedParentActionDualReductionSourceDescription
          model sourceDerivation ∧
      behavior = model.selectedDualProductionBehavior ∧
        derivationObtains sourceDerivation ∧
          context.DualReductionCalculationAt model
  macroExhibits := fun producedDescription behavior =>
    producedDescription = model.selectedProducedDualDescription ∧
      behavior = model.selectedDualProductionBehavior ∧
        model.auxiliaryEliminationProducesDualAt
          model.auxiliaryField model.parentAction model.dualAction model.regime

/-- Direct source-sensitive reduction to the recovered original action. -/
def DirectSourceOriginalActionDerivationalReductionAt
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  let reduction :=
    context.toSourceOriginalDerivationalReductionContext
      model sourceDerivation derivationObtains
  reduction.DerivationBridge ∧
    reduction.realizes
        (selectedParentActionDualReductionSourceDescription
          model sourceDerivation)
        model.selectedRecoveredOriginalDescription ∧
      reduction.microSupports
          (selectedParentActionDualReductionSourceDescription
            model sourceDerivation)
          model.selectedOriginalRecoveryBehavior ∧
        reduction.macroExhibits model.selectedRecoveredOriginalDescription
          model.selectedOriginalRecoveryBehavior

/-- Direct source-sensitive reduction to the produced dual action. -/
def DirectSourceDualActionDerivationalReductionAt
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  let reduction :=
    context.toSourceDualDerivationalReductionContext
      model sourceDerivation derivationObtains
  reduction.DerivationBridge ∧
    reduction.realizes
        (selectedParentActionDualReductionSourceDescription
          model sourceDerivation)
        model.selectedProducedDualDescription ∧
      reduction.microSupports
          (selectedParentActionDualReductionSourceDescription
            model sourceDerivation)
          model.selectedDualProductionBehavior ∧
        reduction.macroExhibits model.selectedProducedDualDescription
          model.selectedDualProductionBehavior

/-- Both branches are derived from the same realized paper-local source. -/
def DirectSourceParentActionDualDerivationalReductionsAt
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  context.DirectSourceOriginalActionDerivationalReductionAt
      model sourceDerivation derivationObtains ∧
    context.DirectSourceDualActionDerivationalReductionAt
      model sourceDerivation derivationObtains

def EstablishedParentActionDualReductionAt
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime) : Prop :=
  context.SelectedParentActionSemanticsAt model ∧
    model.NonvacuousParentActionDualReductionAt

theorem established_parent_action_dual_reduction_iff_selected_semantics_and_nonvacuous
    {model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime} :
    context.EstablishedParentActionDualReductionAt model ↔
      context.SelectedParentActionSemanticsAt model ∧
        model.NonvacuousParentActionDualReductionAt := by
  rfl

def ClaimHoldsAt
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime) :
    ParentActionDualReductionClaim -> Prop
  | .selectedParentActionSemantics =>
      context.SelectedParentActionSemanticsAt model
  | .validDescription => model.validAt model.description model.regime
  | .selectedSystem =>
      model.systemDescribedByAt
        model.system model.description model.originalAction model.regime
  | .selectedSymmetry =>
      model.symmetryActsOnOriginalAt
        model.symmetry model.originalAction model.system model.regime
  | .parentGauging =>
      model.parentGaugesSymmetryAt
        model.parentAction model.symmetry model.originalAction model.regime
  | .constraintFlatness =>
      model.constraintImposesAuxiliaryFlatnessAt
        model.constraintField model.auxiliaryField model.parentAction
          model.regime
  | .admissibleGaugeFixing =>
      model.gaugeFixingAdmissibleAt
        model.auxiliaryField model.symmetry model.parentAction model.regime
  | .originalReductionCalculation =>
      context.OriginalReductionCalculationAt model
  | .recoveredOriginal =>
      model.constraintEliminationRecoversOriginalAt
        model.constraintField model.parentAction model.originalAction
          model.regime
  | .dualReductionCalculation => context.DualReductionCalculationAt model
  | .producedDual =>
      model.auxiliaryEliminationProducesDualAt
        model.auxiliaryField model.parentAction model.dualAction model.regime
  | .routeApplicable =>
      context.ParentActionDualReductionRouteApplicableAt model
  | .nonvacuousParentActionDualReduction =>
      model.NonvacuousParentActionDualReductionAt
  | .establishedParentActionDualReduction =>
      context.EstablishedParentActionDualReductionAt model

def parentActionTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime) :
    ParentActionDualReductionTheory
      Theory Description System Symmetry OriginalAction ParentAction DualAction
        AuxiliaryField ConstraintField Regime :=
  ⟨theory, model⟩

def parentActionWorldAt
    {World : Type uWorld}
    (world : World)
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime) :
    ParentActionDualReductionWorld
      World Description System Symmetry OriginalAction ParentAction DualAction
        AuxiliaryField ConstraintField Regime :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ParentActionDualReductionInterpretation
        Theory World Description System Symmetry OriginalAction ParentAction
          DualAction AuxiliaryField ConstraintField Regime) :
    TheoryModelContext
      (ParentActionDualReductionWorld
        World Description System Symmetry OriginalAction ParentAction
          DualAction AuxiliaryField ConstraintField Regime)
      (ParentActionDualReductionTheory
        Theory Description System Symmetry OriginalAction ParentAction
          DualAction AuxiliaryField ConstraintField Regime)
      (ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime)
      ParentActionDualReductionClaim Unit where
  modelOf model theory :=
    model = theory.model ∧
      context.SelectedParentActionSemanticsAt model ∧
        context.ParentActionReductionSetupAt model ∧
          interpretation.theoryUsesParentActionModel theory.theory model
  represents model world _ :=
    model = world.model ∧
      context.SelectedParentActionSemanticsAt model ∧
        context.ParentActionReductionSetupAt model ∧
          interpretation.parentActionModelRepresentsWorld model world.world
  modelEntails model claim _ :=
    context.SelectedParentActionSemanticsAt model ∧
      context.ClaimHoldsAt model claim
  theoryEntails theory claim _ :=
    interpretation.theoryUsesParentActionModel theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _ :=
    interpretation.parentActionModelRepresentsWorld world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ParentActionDualReductionInterpretation
        Theory World Description System Symmetry OriginalAction ParentAction
          DualAction AuxiliaryField ConstraintField Regime)
    (theory : Theory)
    (world : World)
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime) : Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (parentActionTheoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (parentActionWorldAt world model) ()

def TheoryModelGroundedParentActionDualReductionAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ParentActionDualReductionInterpretation
        Theory World Description System Symmetry OriginalAction ParentAction
          DualAction AuxiliaryField ConstraintField Regime)
    (theory : Theory)
    (world : World)
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime) : Prop :=
  context.EstablishedParentActionDualReductionAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ParentActionDualReductionInterpretation
        Theory World Description System Symmetry OriginalAction ParentAction
          DualAction AuxiliaryField ConstraintField Regime)
    {theory : Theory}
    {world : World}
    {model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime}
    (selected : context.SelectedParentActionSemanticsAt model)
    (setup : context.ParentActionReductionSetupAt model)
    (theoryUse : interpretation.theoryUsesParentActionModel theory model)
    (worldRepresentation :
      interpretation.parentActionModelRepresentsWorld model world)
    (theoryTransfer :
      forall claim,
        context.ClaimHoldsAt model claim ->
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      forall claim,
        context.ClaimHoldsAt model claim ->
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (parentActionTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (parentActionWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selected, setup, theoryUse⟩
    · intro claim modelConclusion
      exact ⟨theoryUse, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selected, setup, worldRepresentation⟩
    · intro claim modelConclusion
      exact ⟨worldRepresentation, worldTransfer claim modelConclusion.2⟩

theorem inputs_make_parent_action_route_applicable
    {model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime}
    (setup : context.ParentActionReductionSetupAt model)
    (originalReduction : context.OriginalReductionCalculationAt model)
    (dualReduction : context.DualReductionCalculationAt model) :
    context.ParentActionDualReductionRouteApplicableAt model :=
  ⟨setup, originalReduction, dualReduction⟩

/--
The complete raw parent-action route directly exhibits the valid local setup
and both elimination outputs at one selected model.
-/
theorem
    applicable_route_exhibits_nonvacuous_parent_action_dual_reduction
    {model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime}
    (route : context.ParentActionDualReductionRouteApplicableAt model) :
    model.NonvacuousParentActionDualReductionAt := by
  rcases route with ⟨setup, originalCalculation, dualCalculation⟩
  rcases setup with
    ⟨_selected, valid, described, symmetry, parent, flatness, gauge⟩
  have selectedSetup : context.ParentActionReductionSetupAt model :=
    ⟨_selected, valid, described, symmetry, parent, flatness, gauge⟩
  exact
    ⟨valid, described, symmetry, parent, flatness, gauge,
      originalCalculation selectedSetup, dualCalculation selectedSetup⟩

/--
The complete raw local parent-action route structurally explains the paired
original/dual output without consuming an established endpoint or
derivational reduction.
-/
theorem
    applicable_route_realizes_structural_parent_action_dual_reduction_explanation
    {model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime}
    (route : context.ParentActionDualReductionRouteApplicableAt model) :
    context.DirectStructuralParentActionDualReductionExplanationAt
      model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model)
    model model.selectedParentActionMicrodescription
      model.selectedParentActionDualReductionPhenomenon ()
  · exact ⟨rfl, rfl, rfl, route⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨candidateEq, _constraint, _scope, candidateRoute⟩
    subst candidate
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_nonvacuous_parent_action_dual_reduction
            candidateRoute⟩

/--
A realized typed paper derivation and complete raw route structurally explain
the paired local output without consuming an established endpoint, ordinary
explanation, or derivational reduction.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_parent_action_dual_reduction_explanation
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : context.ParentActionDualReductionRouteApplicableAt model) :
    context.DirectSourceStructuralParentActionDualReductionExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
    (model.selectedParentActionDualReductionExplanationSourceConstraint
      sourceDerivation derivationObtains)
    model.selectedParentActionDualReductionPhenomenon ()
  · exact ⟨rfl, rfl, rfl, sourceRealized, route⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨candidateEq, _constraint, _scope, _sourceRealized,
        candidateRoute⟩
    subst candidate
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_nonvacuous_parent_action_dual_reduction
            candidateRoute⟩

/-- Source-sensitive local parent-action explanation exposes its derivation. -/
theorem
    source_structural_parent_action_dual_reduction_explanation_exposes_derivation
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralParentActionDualReductionExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary local explanation. -/
theorem
    source_structural_parent_action_dual_reduction_explanation_entails_ordinary_explanation
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralParentActionDualReductionExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralParentActionDualReductionExplanationAt
      model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context
      |>.applicable_route_realizes_structural_parent_action_dual_reduction_explanation
        satisfies.2.2.2.2

/-- Structural explanation entails the direct nonvacuous paired output. -/
theorem
    structural_parent_action_dual_reduction_explanation_entails_nonvacuous_result
    {model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime}
    (explanation :
      context.DirectStructuralParentActionDualReductionExplanationAt model) :
    model.NonvacuousParentActionDualReductionAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model)
      model model.selectedParentActionDualReductionPhenomenon () explanation
  exact obtains.2.2.2

/--
A realized paper-local derivation and complete parent-action route directly
realize both derivational reductions. No established or nonvacuous endpoint
is consumed.
-/
theorem
    source_derivation_and_applicable_route_realize_both_derivational_reductions
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : context.ParentActionDualReductionRouteApplicableAt model) :
    context.DirectSourceParentActionDualDerivationalReductionsAt
      model sourceDerivation derivationObtains := by
  rcases route with ⟨setup, originalCalculation, dualCalculation⟩
  constructor
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro source recoveredDescription behavior realizes supports
      exact
        ⟨realizes.2.1, supports.2.1,
          supports.2.2.2 realizes.2.2⟩
    · exact ⟨rfl, rfl, setup⟩
    · exact ⟨rfl, rfl, sourceRealized, originalCalculation⟩
    · exact ⟨rfl, rfl, originalCalculation setup⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro source producedDescription behavior realizes supports
      exact
        ⟨realizes.2.1, supports.2.1,
          supports.2.2.2 realizes.2.2⟩
    · exact ⟨rfl, rfl, setup⟩
    · exact ⟨rfl, rfl, sourceRealized, dualCalculation⟩
    · exact ⟨rfl, rfl, dualCalculation setup⟩

/-- The source-sensitive original branch exposes its paper-local derivation. -/
theorem
    source_original_action_derivational_reduction_exposes_source_derivation
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (reduction :
      context.DirectSourceOriginalActionDerivationalReductionAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation :=
  reduction.2.2.1.2.2.1

/-- The source-sensitive dual branch exposes its paper-local derivation. -/
theorem
    source_dual_action_derivational_reduction_exposes_source_derivation
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (reduction :
      context.DirectSourceDualActionDerivationalReductionAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation :=
  reduction.2.2.1.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary
original-action derivational reduction.
-/
theorem
    source_original_action_derivational_reduction_entails_ordinary_reduction
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (sourceReduction :
      context.DirectSourceOriginalActionDerivationalReductionAt
        model sourceDerivation derivationObtains) :
    model.DirectOriginalActionDerivationalReductionAt := by
  rcases sourceReduction with
    ⟨sourceBridge, sourceRealizes, sourceSupports, sourceExhibits⟩
  rcases sourceRealizes with
    ⟨_selectedSource, _selectedTarget, sourceSetup⟩
  rcases sourceSupports with
    ⟨_selectedSourceAgain, _selectedBehavior, sourceRealized,
      calculation⟩
  have recovered := calculation sourceSetup
  refine
    ⟨?_, ⟨rfl, rfl, sourceSetup.2⟩,
      ⟨rfl, rfl, recovered⟩, sourceExhibits⟩
  intro micro macroDescription behavior realizes supports
  rcases realizes with
    ⟨_ordinarySource, targetEq, candidateSetup⟩
  rcases supports with
    ⟨_ordinarySourceAgain, behaviorEq, _candidateRecovered⟩
  exact
    sourceBridge
      (selectedParentActionDualReductionSourceDescription
        model sourceDerivation)
      macroDescription behavior
      ⟨rfl, targetEq, ⟨sourceSetup.1, candidateSetup⟩⟩
      ⟨rfl, behaviorEq, sourceRealized, calculation⟩

/--
Forgetting paper-local derivation provenance retains the ordinary dual-action
derivational reduction.
-/
theorem
    source_dual_action_derivational_reduction_entails_ordinary_reduction
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (sourceReduction :
      context.DirectSourceDualActionDerivationalReductionAt
        model sourceDerivation derivationObtains) :
    model.DirectDualActionDerivationalReductionAt := by
  rcases sourceReduction with
    ⟨sourceBridge, sourceRealizes, sourceSupports, sourceExhibits⟩
  rcases sourceRealizes with
    ⟨_selectedSource, _selectedTarget, sourceSetup⟩
  rcases sourceSupports with
    ⟨_selectedSourceAgain, _selectedBehavior, sourceRealized,
      calculation⟩
  have produced := calculation sourceSetup
  refine
    ⟨?_, ⟨rfl, rfl, sourceSetup.2⟩,
      ⟨rfl, rfl, produced⟩, sourceExhibits⟩
  intro micro macroDescription behavior realizes supports
  rcases realizes with
    ⟨_ordinarySource, targetEq, candidateSetup⟩
  rcases supports with
    ⟨_ordinarySourceAgain, behaviorEq, _candidateProduced⟩
  exact
    sourceBridge
      (selectedParentActionDualReductionSourceDescription
        model sourceDerivation)
      macroDescription behavior
      ⟨rfl, targetEq, ⟨sourceSetup.1, candidateSetup⟩⟩
      ⟨rfl, behaviorEq, sourceRealized, calculation⟩

/--
Forgetting provenance in both branches retains their ordinary conjunction,
without adding an original-to-dual equivalence conclusion.
-/
theorem
    source_parent_action_dual_derivational_reductions_entail_ordinary_reductions
    (model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (sourceReductions :
      context.DirectSourceParentActionDualDerivationalReductionsAt
        model sourceDerivation derivationObtains) :
    model.DirectParentActionDualDerivationalReductionsAt :=
  ⟨context.source_original_action_derivational_reduction_entails_ordinary_reduction
      model sourceReductions.1,
    context.source_dual_action_derivational_reduction_entails_ordinary_reduction
      model sourceReductions.2⟩

theorem applicable_route_establishes_parent_action_dual_reduction
    {model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime}
    (route : context.ParentActionDualReductionRouteApplicableAt model) :
    context.EstablishedParentActionDualReductionAt model := by
  obtain ⟨setup, originalReduction, dualReduction⟩ := route
  obtain ⟨selected, valid, described, symmetry, parent, flatness, gauge⟩ := setup
  have setup : context.ParentActionReductionSetupAt model :=
    ⟨selected, valid, described, symmetry, parent, flatness, gauge⟩
  exact
    ⟨selected, valid, described, symmetry, parent, flatness, gauge,
      originalReduction setup, dualReduction setup⟩

theorem established_parent_action_reduction_exhibits_nonvacuous_dual_reduction
    {model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime}
    (established : context.EstablishedParentActionDualReductionAt model) :
    model.NonvacuousParentActionDualReductionAt :=
  established.2

theorem established_parent_action_reduction_realizes_both_derivational_reductions
    {model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime}
    (established : context.EstablishedParentActionDualReductionAt model) :
    model.DirectParentActionDualDerivationalReductionsAt :=
  model.nonvacuous_parent_action_reduction_realizes_both_derivational_reductions
    established.2

theorem established_parent_action_reduction_realizes_every_shared_claim
    {model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime}
    (established : context.EstablishedParentActionDualReductionAt model) :
    forall claim, context.ClaimHoldsAt model claim := by
  obtain ⟨selected, direct⟩ := established
  obtain ⟨valid, described, symmetry, parent, flatness, gauge, recovered,
    produced⟩ := direct
  have setup : context.ParentActionReductionSetupAt model :=
    ⟨selected, valid, described, symmetry, parent, flatness, gauge⟩
  have originalReduction : context.OriginalReductionCalculationAt model :=
    fun _setup => recovered
  have dualReduction : context.DualReductionCalculationAt model :=
    fun _setup => produced
  have route : context.ParentActionDualReductionRouteApplicableAt model :=
    ⟨setup, originalReduction, dualReduction⟩
  intro claim
  cases claim with
  | selectedParentActionSemantics => exact selected
  | validDescription => exact valid
  | selectedSystem => exact described
  | selectedSymmetry => exact symmetry
  | parentGauging => exact parent
  | constraintFlatness => exact flatness
  | admissibleGaugeFixing => exact gauge
  | originalReductionCalculation => exact originalReduction
  | recoveredOriginal => exact recovered
  | dualReductionCalculation => exact dualReduction
  | producedDual => exact produced
  | routeApplicable => exact route
  | nonvacuousParentActionDualReduction =>
      exact
        ⟨valid, described, symmetry, parent, flatness, gauge, recovered,
          produced⟩
  | establishedParentActionDualReduction =>
      exact
        ⟨selected, valid, described, symmetry, parent, flatness, gauge,
          recovered, produced⟩

theorem established_parent_action_reduction_exposes_selected_semantics
    {model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime}
    (established : context.EstablishedParentActionDualReductionAt model) :
    context.SelectedParentActionSemanticsAt model :=
  established.1

theorem established_parent_action_reduction_exposes_complete_route
    {model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime}
    (established : context.EstablishedParentActionDualReductionAt model) :
    context.ParentActionDualReductionRouteApplicableAt model := by
  have setup : context.ParentActionReductionSetupAt model :=
    ⟨established.1, established.2.1, established.2.2.1,
      established.2.2.2.1, established.2.2.2.2.1,
      established.2.2.2.2.2.1, established.2.2.2.2.2.2.1⟩
  exact
    ⟨setup,
      (fun _setup => established.2.2.2.2.2.2.2.1),
      (fun _setup => established.2.2.2.2.2.2.2.2)⟩

theorem established_parent_action_reduction_exposes_complete_setup
    {model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime}
    (established : context.EstablishedParentActionDualReductionAt model) :
    context.ParentActionReductionSetupAt model :=
  ⟨established.1, established.2.1, established.2.2.1,
    established.2.2.2.1, established.2.2.2.2.1,
    established.2.2.2.2.2.1, established.2.2.2.2.2.2.1⟩

theorem established_parent_action_reduction_exposes_original_calculation
    {model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime}
    (established : context.EstablishedParentActionDualReductionAt model) :
    context.OriginalReductionCalculationAt model :=
  fun _setup => established.2.2.2.2.2.2.2.1

theorem established_parent_action_reduction_exposes_dual_calculation
    {model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime}
    (established : context.EstablishedParentActionDualReductionAt model) :
    context.DualReductionCalculationAt model :=
  fun _setup => established.2.2.2.2.2.2.2.2

theorem established_parent_action_reduction_recovers_original_action
    {model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime}
    (established : context.EstablishedParentActionDualReductionAt model) :
    model.constraintEliminationRecoversOriginalAt
      model.constraintField model.parentAction model.originalAction
        model.regime :=
  established.2.2.2.2.2.2.2.1

theorem established_parent_action_reduction_produces_dual_action
    {model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime}
    (established : context.EstablishedParentActionDualReductionAt model) :
    model.auxiliaryEliminationProducesDualAt
      model.auxiliaryField model.parentAction model.dualAction model.regime :=
  established.2.2.2.2.2.2.2.2

theorem established_and_grounding_establish_grounded_result
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ParentActionDualReductionInterpretation
        Theory World Description System Symmetry OriginalAction ParentAction
          DualAction AuxiliaryField ConstraintField Regime}
    {theory : Theory}
    {world : World}
    {model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime}
    (established : context.EstablishedParentActionDualReductionAt model)
    (grounding : context.TheoryModelGroundingAt
      interpretation theory world model) :
    context.TheoryModelGroundedParentActionDualReductionAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_parent_action_reduction_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ParentActionDualReductionInterpretation
        Theory World Description System Symmetry OriginalAction ParentAction
          DualAction AuxiliaryField ConstraintField Regime}
    {theory : Theory}
    {world : World}
    {model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime}
    (grounded :
      context.TheoryModelGroundedParentActionDualReductionAt
        interpretation theory world model) :
    context.ParentActionDualReductionRouteApplicableAt model :=
  context.established_parent_action_reduction_exposes_complete_route
    grounded.1

theorem grounded_parent_action_reduction_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ParentActionDualReductionInterpretation
        Theory World Description System Symmetry OriginalAction ParentAction
          DualAction AuxiliaryField ConstraintField Regime}
    {theory : Theory}
    {world : World}
    {model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime}
    (grounded :
      context.TheoryModelGroundedParentActionDualReductionAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_parent_action_reduction_transfers_all_claims
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ParentActionDualReductionInterpretation
        Theory World Description System Symmetry OriginalAction ParentAction
          DualAction AuxiliaryField ConstraintField Regime}
    {theory : Theory}
    {world : World}
    {model :
      ParentActionDualReductionModel
        Description System Symmetry OriginalAction ParentAction DualAction
          AuxiliaryField ConstraintField Regime}
    (grounded :
      context.TheoryModelGroundedParentActionDualReductionAt
        interpretation theory world model) :
    forall claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails (parentActionTheoryAt theory model) claim ()) ∧
      (context.toTheoryModelContext interpretation
        |>.trueIn (parentActionWorldAt world model) claim ()) := by
  intro claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨context.established_parent_action_reduction_exposes_selected_semantics
        grounded.1,
      context.established_parent_action_reduction_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (parentActionTheoryAt theory model) claim () modelConclusion
          grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (parentActionWorldAt world model) claim () modelConclusion
          grounded.2.2⟩

end ParentActionDualReductionContext

namespace ParentActionDualReductionCountermodels

def missingFlatnessContext :
    ParentActionDualReductionContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedSymmetry := ()
  selectedOriginalAction := ()
  selectedParentAction := ()
  selectedDualAction := ()
  selectedAuxiliaryField := ()
  selectedConstraintField := ()
  selectedRegime := ()
  validAt := fun _ _ => True
  systemDescribedByAt := fun _ _ _ _ => True
  symmetryActsOnOriginalAt := fun _ _ _ _ => True
  parentGaugesSymmetryAt := fun _ _ _ _ => True
  constraintImposesAuxiliaryFlatnessAt := fun _ _ _ _ => False
  gaugeFixingAdmissibleAt := fun _ _ _ _ => True
  constraintEliminationRecoversOriginalAt := fun _ _ _ _ => True
  auxiliaryEliminationProducesDualAt := fun _ _ _ _ => True

def missingFlatnessModel := missingFlatnessContext.modelAt

theorem implication_valued_reductions_without_setup_are_not_applicable :
    missingFlatnessContext.OriginalReductionCalculationAt
        missingFlatnessModel ∧
      missingFlatnessContext.DualReductionCalculationAt
          missingFlatnessModel ∧
        ¬missingFlatnessContext.ParentActionDualReductionRouteApplicableAt
          missingFlatnessModel := by
  constructor
  · intro setup
    exact False.elim setup.2.2.2.2.2.1
  constructor
  · intro setup
    exact False.elim setup.2.2.2.2.2.1
  · intro route
    exact route.1.2.2.2.2.2.1

theorem implication_valued_reductions_without_setup_are_not_directly_nonvacuous :
    missingFlatnessContext.OriginalReductionCalculationAt
        missingFlatnessModel ∧
      missingFlatnessContext.DualReductionCalculationAt
          missingFlatnessModel ∧
        ¬missingFlatnessModel.NonvacuousParentActionDualReductionAt := by
  refine
    ⟨implication_valued_reductions_without_setup_are_not_applicable.1,
      implication_valued_reductions_without_setup_are_not_applicable.2.1,
      ?_⟩
  intro direct
  exact direct.2.2.2.2.1

def completeRouteContext :
    ParentActionDualReductionContext
      Bool Bool Bool Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedSystem := false
  selectedSymmetry := false
  selectedOriginalAction := false
  selectedParentAction := false
  selectedDualAction := true
  selectedAuxiliaryField := false
  selectedConstraintField := false
  selectedRegime := false
  validAt := fun _ _ => True
  systemDescribedByAt := fun _ _ _ _ => True
  symmetryActsOnOriginalAt := fun _ _ _ _ => True
  parentGaugesSymmetryAt := fun _ _ _ _ => True
  constraintImposesAuxiliaryFlatnessAt := fun _ _ _ _ => True
  gaugeFixingAdmissibleAt := fun _ _ _ _ => True
  constraintEliminationRecoversOriginalAt := fun _ _ _ _ => True
  auxiliaryEliminationProducesDualAt := fun _ _ _ _ => True

def completeRouteModel := completeRouteContext.modelAt

theorem complete_route_context_establishes_parent_action_dual_reduction :
    completeRouteContext.EstablishedParentActionDualReductionAt
      completeRouteModel := by
  apply completeRouteContext
    |>.applicable_route_establishes_parent_action_dual_reduction
  apply completeRouteContext.inputs_make_parent_action_route_applicable
  · simp [completeRouteModel, completeRouteContext,
      ParentActionDualReductionContext.ParentActionReductionSetupAt,
      ParentActionDualReductionContext.SelectedParentActionSemanticsAt,
      ParentActionDualReductionContext.modelAt]
  · intro _setup
    trivial
  · intro _setup
    trivial

/--
Completed local outputs and their output-led reductions do not reconstruct an
independent paper-local source derivation.
-/
theorem
    completed_outputs_without_source_derivation_do_not_realize_source_sensitive_reductions :
    completeRouteContext.EstablishedParentActionDualReductionAt
        completeRouteModel ∧
      completeRouteModel.DirectParentActionDualDerivationalReductionsAt ∧
        ¬(completeRouteContext
          |>.DirectSourceParentActionDualDerivationalReductionsAt
            completeRouteModel () (fun _ : Unit => False)) := by
  have established :
      completeRouteContext.EstablishedParentActionDualReductionAt
        completeRouteModel :=
    complete_route_context_establishes_parent_action_dual_reduction
  have outputLed :
      completeRouteModel.DirectParentActionDualDerivationalReductionsAt :=
    completeRouteContext
      |>.established_parent_action_reduction_realizes_both_derivational_reductions
        established
  refine ⟨established, outputLed, ?_⟩
  intro sourceSensitive
  rcases sourceSensitive.1.2.2.1 with
    ⟨_selectedSource, _selectedBehavior, sourceRealized, _calculation⟩
  exact sourceRealized

/--
Completed local outputs and ordinary structural explanation still do not
determine which paper-local derivation supplied the parent-action route.
-/
theorem
    completed_outputs_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    completeRouteContext.EstablishedParentActionDualReductionAt
        completeRouteModel ∧
      completeRouteContext.DirectStructuralParentActionDualReductionExplanationAt
        completeRouteModel ∧
        ¬(completeRouteContext
          |>.DirectSourceStructuralParentActionDualReductionExplanationAt
            completeRouteModel () (fun _ : Unit => False)) := by
  have established :
      completeRouteContext.EstablishedParentActionDualReductionAt
        completeRouteModel :=
    complete_route_context_establishes_parent_action_dual_reduction
  have route :=
    completeRouteContext.established_parent_action_reduction_exposes_complete_route
      established
  have ordinary :=
    completeRouteContext
      |>.applicable_route_realizes_structural_parent_action_dual_reduction_explanation
        route
  refine ⟨established, ordinary, ?_⟩
  intro sourced
  exact
    completeRouteContext
      |>.source_structural_parent_action_dual_reduction_explanation_exposes_derivation
        completeRouteModel sourced

def originalOnlyContext :=
  { completeRouteContext with
      auxiliaryEliminationProducesDualAt := fun _ _ _ _ => False }

def originalOnlyModel := originalOnlyContext.modelAt

theorem original_reduction_does_not_supply_dual_reduction :
    originalOnlyContext.ParentActionReductionSetupAt originalOnlyModel ∧
      originalOnlyContext.OriginalReductionCalculationAt originalOnlyModel ∧
        originalOnlyModel.constraintEliminationRecoversOriginalAt
            originalOnlyModel.constraintField originalOnlyModel.parentAction
            originalOnlyModel.originalAction originalOnlyModel.regime ∧
          ¬originalOnlyContext.DualReductionCalculationAt originalOnlyModel ∧
            ¬(originalOnlyContext
              |>.ParentActionDualReductionRouteApplicableAt
                originalOnlyModel) ∧
              ¬(originalOnlyContext
                |>.EstablishedParentActionDualReductionAt
                  originalOnlyModel) := by
  have setup :
      originalOnlyContext.ParentActionReductionSetupAt originalOnlyModel := by
    simp [originalOnlyContext, originalOnlyModel, completeRouteContext,
      ParentActionDualReductionContext.ParentActionReductionSetupAt,
      ParentActionDualReductionContext.SelectedParentActionSemanticsAt,
      ParentActionDualReductionContext.modelAt]
  have originalCalculation :
      originalOnlyContext.OriginalReductionCalculationAt originalOnlyModel := by
    intro _setup
    trivial
  have recovered :
      originalOnlyModel.constraintEliminationRecoversOriginalAt
        originalOnlyModel.constraintField originalOnlyModel.parentAction
        originalOnlyModel.originalAction originalOnlyModel.regime := by
    trivial
  have noDualCalculation :
      ¬originalOnlyContext.DualReductionCalculationAt originalOnlyModel := by
    intro dualCalculation
    exact dualCalculation setup
  have noRoute :
      ¬originalOnlyContext.ParentActionDualReductionRouteApplicableAt
        originalOnlyModel := by
    intro route
    exact noDualCalculation route.2.2
  refine
    ⟨setup, originalCalculation, recovered, noDualCalculation, noRoute, ?_⟩
  intro established
  exact noDualCalculation (fun _setup => established.2.2.2.2.2.2.2.2)

theorem
    original_derivational_reduction_does_not_supply_dual_derivational_reduction :
    originalOnlyModel.DirectOriginalActionDerivationalReductionAt ∧
      ¬originalOnlyModel.DirectDualActionDerivationalReductionAt ∧
        ¬originalOnlyModel.DirectParentActionDualDerivationalReductionsAt := by
  have setup : originalOnlyModel.ReductionSetup :=
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  have recovered :
      originalOnlyModel.constraintEliminationRecoversOriginalAt
        originalOnlyModel.constraintField originalOnlyModel.parentAction
        originalOnlyModel.originalAction originalOnlyModel.regime := by
    trivial
  have original :
      originalOnlyModel.DirectOriginalActionDerivationalReductionAt :=
    originalOnlyModel.original_recovery_realizes_derivational_reduction
      setup recovered
  have noDual :
      ¬originalOnlyModel.DirectDualActionDerivationalReductionAt := by
    intro dual
    exact dual.2.2.1.2.2
  exact ⟨original, noDual, fun both => noDual both.2⟩

def dualOnlyContext :=
  { completeRouteContext with
      constraintEliminationRecoversOriginalAt := fun _ _ _ _ => False }

def dualOnlyModel := dualOnlyContext.modelAt

theorem dual_reduction_does_not_supply_original_reduction :
    dualOnlyContext.ParentActionReductionSetupAt dualOnlyModel ∧
      dualOnlyContext.DualReductionCalculationAt dualOnlyModel ∧
        dualOnlyModel.auxiliaryEliminationProducesDualAt
            dualOnlyModel.auxiliaryField dualOnlyModel.parentAction
            dualOnlyModel.dualAction dualOnlyModel.regime ∧
          ¬dualOnlyContext.OriginalReductionCalculationAt dualOnlyModel ∧
            ¬(dualOnlyContext
              |>.ParentActionDualReductionRouteApplicableAt dualOnlyModel) ∧
              ¬(dualOnlyContext
                |>.EstablishedParentActionDualReductionAt dualOnlyModel) := by
  have setup :
      dualOnlyContext.ParentActionReductionSetupAt dualOnlyModel := by
    simp [dualOnlyContext, dualOnlyModel, completeRouteContext,
      ParentActionDualReductionContext.ParentActionReductionSetupAt,
      ParentActionDualReductionContext.SelectedParentActionSemanticsAt,
      ParentActionDualReductionContext.modelAt]
  have dualCalculation :
      dualOnlyContext.DualReductionCalculationAt dualOnlyModel := by
    intro _setup
    trivial
  have produced :
      dualOnlyModel.auxiliaryEliminationProducesDualAt
        dualOnlyModel.auxiliaryField dualOnlyModel.parentAction
        dualOnlyModel.dualAction dualOnlyModel.regime := by
    trivial
  have noOriginalCalculation :
      ¬dualOnlyContext.OriginalReductionCalculationAt dualOnlyModel := by
    intro originalCalculation
    exact originalCalculation setup
  have noRoute :
      ¬dualOnlyContext.ParentActionDualReductionRouteApplicableAt
        dualOnlyModel := by
    intro route
    exact noOriginalCalculation route.2.1
  refine
    ⟨setup, dualCalculation, produced, noOriginalCalculation, noRoute, ?_⟩
  intro established
  exact noOriginalCalculation (fun _setup => established.2.2.2.2.2.2.2.1)

theorem
    dual_derivational_reduction_does_not_supply_original_derivational_reduction :
    dualOnlyModel.DirectDualActionDerivationalReductionAt ∧
      ¬dualOnlyModel.DirectOriginalActionDerivationalReductionAt ∧
        ¬dualOnlyModel.DirectParentActionDualDerivationalReductionsAt := by
  have setup : dualOnlyModel.ReductionSetup :=
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  have produced :
      dualOnlyModel.auxiliaryEliminationProducesDualAt
        dualOnlyModel.auxiliaryField dualOnlyModel.parentAction
        dualOnlyModel.dualAction dualOnlyModel.regime := by
    trivial
  have dual : dualOnlyModel.DirectDualActionDerivationalReductionAt :=
    dualOnlyModel.dual_production_realizes_derivational_reduction
      setup produced
  have noOriginal :
      ¬dualOnlyModel.DirectOriginalActionDerivationalReductionAt := by
    intro original
    exact original.2.2.1.2.2
  exact ⟨dual, noOriginal, fun both => noOriginal both.1⟩

def localReductionComparison : ComparativeContext Bool Unit Bool where
  hasFeature := fun _ _ _ => True
  physicallyEquivalent := fun _ _ _ => False

theorem common_parent_reduction_does_not_supply_physical_equivalence :
    completeRouteContext.EstablishedParentActionDualReductionAt
        completeRouteModel ∧
      ¬localReductionComparison.physicallyEquivalent
        completeRouteModel.originalAction completeRouteModel.dualAction
          completeRouteModel.regime := by
  refine
    ⟨complete_route_context_establishes_parent_action_dual_reduction, ?_⟩
  intro equivalence
  exact equivalence

theorem recovered_actions_without_complete_setup_do_not_reconstruct_route :
    missingFlatnessModel.constraintEliminationRecoversOriginalAt
        missingFlatnessModel.constraintField missingFlatnessModel.parentAction
        missingFlatnessModel.originalAction missingFlatnessModel.regime ∧
      missingFlatnessModel.auxiliaryEliminationProducesDualAt
          missingFlatnessModel.auxiliaryField missingFlatnessModel.parentAction
          missingFlatnessModel.dualAction missingFlatnessModel.regime ∧
        ¬missingFlatnessContext.ParentActionDualReductionRouteApplicableAt
            missingFlatnessModel ∧
          ¬missingFlatnessContext.EstablishedParentActionDualReductionAt
            missingFlatnessModel := by
  have noRoute :
      ¬missingFlatnessContext.ParentActionDualReductionRouteApplicableAt
        missingFlatnessModel := by
    intro route
    exact route.1.2.2.2.2.2.1
  refine ⟨trivial, trivial, noRoute, ?_⟩
  intro established
  exact established.2.2.2.2.2.1

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def declaredInterpretation :
    ParentActionDualReductionInterpretation
      TestTheory TestWorld Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesParentActionModel := fun _ _ => True
  parentActionModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def declaredBoolInterpretation :
    ParentActionDualReductionInterpretation
      TestTheory TestWorld Bool Bool Bool Bool Bool Bool Bool Bool Bool where
  theoryUsesParentActionModel := fun _ _ => True
  parentActionModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def rejectingInterpretation :
    ParentActionDualReductionInterpretation
      TestTheory TestWorld Bool Bool Bool Bool Bool Bool Bool Bool Bool where
  theoryUsesParentActionModel := fun _ _ => False
  parentActionModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem established_parent_action_reduction_does_not_supply_theory_model_grounding :
    completeRouteContext.EstablishedParentActionDualReductionAt
        completeRouteModel ∧
      ¬completeRouteContext.TheoryModelGroundingAt
        rejectingInterpretation .selected .selected completeRouteModel := by
  refine
    ⟨complete_route_context_establishes_parent_action_dual_reduction, ?_⟩
  intro grounding
  exact grounding.1.1.2.2.2

def setupWithoutReductionOutputsContext :=
  { completeRouteContext with
    constraintEliminationRecoversOriginalAt := fun _ _ _ _ => False
    auxiliaryEliminationProducesDualAt := fun _ _ _ _ => False }

def setupWithoutReductionOutputsModel :=
  setupWithoutReductionOutputsContext.modelAt

def setupWithoutReductionOutputs :
    setupWithoutReductionOutputsContext.ParentActionReductionSetupAt
      setupWithoutReductionOutputsModel := by
  simp [setupWithoutReductionOutputsContext, setupWithoutReductionOutputsModel,
    completeRouteContext,
    ParentActionDualReductionContext.ParentActionReductionSetupAt,
    ParentActionDualReductionContext.SelectedParentActionSemanticsAt,
    ParentActionDualReductionContext.modelAt]

def groundingWithoutTechnicalRoute :
    setupWithoutReductionOutputsContext.TheoryModelGroundingAt
      declaredBoolInterpretation .selected .selected
        setupWithoutReductionOutputsModel := by
  apply setupWithoutReductionOutputsContext.theory_model_inputs_establish_grounding
    declaredBoolInterpretation
  · rfl
  · exact setupWithoutReductionOutputs
  · trivial
  · trivial
  · intro _ _
    trivial
  · intro _ _
    trivial

theorem theory_model_grounding_requires_parent_action_setup :
    ¬missingFlatnessContext.TheoryModelGroundingAt
      declaredInterpretation .selected .selected missingFlatnessModel := by
  intro grounding
  have setup :
      missingFlatnessContext.ParentActionReductionSetupAt missingFlatnessModel :=
    grounding.1.1.2.2.1
  exact setup.2.2.2.2.2.1

theorem theory_model_grounding_does_not_supply_reduction_outputs :
    setupWithoutReductionOutputsContext.TheoryModelGroundingAt
        declaredBoolInterpretation .selected .selected
          setupWithoutReductionOutputsModel ∧
      ¬setupWithoutReductionOutputsModel.constraintEliminationRecoversOriginalAt
          setupWithoutReductionOutputsModel.constraintField
          setupWithoutReductionOutputsModel.parentAction
          setupWithoutReductionOutputsModel.originalAction
          setupWithoutReductionOutputsModel.regime ∧
      ¬setupWithoutReductionOutputsModel.auxiliaryEliminationProducesDualAt
          setupWithoutReductionOutputsModel.auxiliaryField
          setupWithoutReductionOutputsModel.parentAction
          setupWithoutReductionOutputsModel.dualAction
          setupWithoutReductionOutputsModel.regime := by
  refine ⟨groundingWithoutTechnicalRoute, ?_, ?_⟩ <;>
    simp [setupWithoutReductionOutputsModel,
      setupWithoutReductionOutputsContext, completeRouteContext,
      ParentActionDualReductionContext.modelAt]

theorem theory_model_grounding_does_not_supply_parent_action_route :
    setupWithoutReductionOutputsContext.TheoryModelGroundingAt
        declaredBoolInterpretation .selected .selected
          setupWithoutReductionOutputsModel ∧
      ¬setupWithoutReductionOutputsContext.ParentActionDualReductionRouteApplicableAt
        setupWithoutReductionOutputsModel := by
  refine ⟨groundingWithoutTechnicalRoute, ?_⟩
  intro route
  exact theory_model_grounding_does_not_supply_reduction_outputs.2.1
    (route.2.1 route.1)

theorem theory_model_grounding_does_not_supply_nonvacuous_or_established_reduction :
    setupWithoutReductionOutputsContext.TheoryModelGroundingAt
        declaredBoolInterpretation .selected .selected
          setupWithoutReductionOutputsModel ∧
      ¬setupWithoutReductionOutputsModel.NonvacuousParentActionDualReductionAt ∧
      ¬setupWithoutReductionOutputsContext.EstablishedParentActionDualReductionAt
        setupWithoutReductionOutputsModel := by
  refine ⟨groundingWithoutTechnicalRoute, ?_, ?_⟩
  · intro direct
    exact theory_model_grounding_does_not_supply_reduction_outputs.2.1
      direct.2.2.2.2.2.2.1
  · intro established
    exact theory_model_grounding_does_not_supply_reduction_outputs.2.1
      established.2.2.2.2.2.2.2.1

def selectedSemanticsContext :
    ParentActionDualReductionContext
      Bool Bool Bool Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedSystem := false
  selectedSymmetry := false
  selectedOriginalAction := false
  selectedParentAction := false
  selectedDualAction := false
  selectedAuxiliaryField := false
  selectedConstraintField := false
  selectedRegime := false
  validAt := fun description regime =>
    description = false ∧ regime = false
  systemDescribedByAt := fun system description action regime =>
    system = false ∧ description = false ∧ action = false ∧
      regime = false
  symmetryActsOnOriginalAt := fun symmetry action system regime =>
    symmetry = false ∧ action = false ∧ system = false ∧
      regime = false
  parentGaugesSymmetryAt := fun parent symmetry original regime =>
    parent = false ∧ symmetry = false ∧ original = false ∧
      regime = false
  constraintImposesAuxiliaryFlatnessAt :=
    fun constraint auxiliary parent regime =>
      constraint = false ∧ auxiliary = false ∧ parent = false ∧
        regime = false
  gaugeFixingAdmissibleAt := fun auxiliary symmetry parent regime =>
    auxiliary = false ∧ symmetry = false ∧ parent = false ∧
      regime = false
  constraintEliminationRecoversOriginalAt :=
    fun constraint parent original regime =>
      constraint = false ∧ parent = false ∧ original = false ∧
        regime = false
  auxiliaryEliminationProducesDualAt :=
    fun auxiliary parent dual regime =>
      auxiliary = false ∧ parent = false ∧ dual = false ∧
        regime = false

def selectedSemanticsModel := selectedSemanticsContext.modelAt

/--
The retained sensitivity model realizes the complete two-elimination route.
Its activity results below are therefore witnessed on a substantive parent
construction rather than on an empty or implication-vacuous setup.
-/
theorem selected_parent_action_model_has_nonvacuous_route :
    selectedSemanticsContext.ParentActionDualReductionRouteApplicableAt
      selectedSemanticsModel := by
  have setup :
      selectedSemanticsContext.ParentActionReductionSetupAt
        selectedSemanticsModel := by
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [selectedSemanticsModel, selectedSemanticsContext,
        ParentActionDualReductionContext.modelAt]
  refine ⟨setup, ?_, ?_⟩
  · intro _
    simp [selectedSemanticsModel, selectedSemanticsContext,
      ParentActionDualReductionContext.modelAt]
  · intro _
    simp [selectedSemanticsModel, selectedSemanticsContext,
      ParentActionDualReductionContext.modelAt]

def changedDescriptionModel :=
  { selectedSemanticsModel with description := true }
def changedSystemModel :=
  { selectedSemanticsModel with system := true }
def changedSymmetryModel :=
  { selectedSemanticsModel with symmetry := true }
def changedOriginalActionModel :=
  { selectedSemanticsModel with originalAction := true }
def changedParentActionModel :=
  { selectedSemanticsModel with parentAction := true }
def changedDualActionModel :=
  { selectedSemanticsModel with dualAction := true }
def changedAuxiliaryFieldModel :=
  { selectedSemanticsModel with auxiliaryField := true }
def changedConstraintFieldModel :=
  { selectedSemanticsModel with constraintField := true }
def changedRegimeModel :=
  { selectedSemanticsModel with regime := true }

def changedValidAtModel :=
  { selectedSemanticsModel with validAt := fun _ _ => True }
def changedSystemDescribedByAtModel :=
  { selectedSemanticsModel with systemDescribedByAt := fun _ _ _ _ => True }
def changedSymmetryActsAtModel :=
  { selectedSemanticsModel with
      symmetryActsOnOriginalAt := fun _ _ _ _ => True }
def changedParentGaugesAtModel :=
  { selectedSemanticsModel with
      parentGaugesSymmetryAt := fun _ _ _ _ => True }
def changedConstraintFlatnessAtModel :=
  { selectedSemanticsModel with
      constraintImposesAuxiliaryFlatnessAt := fun _ _ _ _ => True }
def changedGaugeFixingAtModel :=
  { selectedSemanticsModel with
      gaugeFixingAdmissibleAt := fun _ _ _ _ => True }
def changedOriginalRecoveryAtModel :=
  { selectedSemanticsModel with
      constraintEliminationRecoversOriginalAt := fun _ _ _ _ => True }
def changedDualProductionAtModel :=
  { selectedSemanticsModel with
      auxiliaryEliminationProducesDualAt := fun _ _ _ _ => True }

/--
Every selected physical index changes a proposition used by the parent-action
route. This is stronger than observing a changed structure by whole-model
equality.
-/
theorem all_nine_selected_parent_action_indices_are_semantically_active :
    (selectedSemanticsModel.validAt
        selectedSemanticsModel.description selectedSemanticsModel.regime ∧
      ¬changedDescriptionModel.validAt
        changedDescriptionModel.description changedDescriptionModel.regime) ∧
    (selectedSemanticsModel.systemDescribedByAt
        selectedSemanticsModel.system selectedSemanticsModel.description
        selectedSemanticsModel.originalAction selectedSemanticsModel.regime ∧
      ¬changedSystemModel.systemDescribedByAt
        changedSystemModel.system changedSystemModel.description
        changedSystemModel.originalAction changedSystemModel.regime) ∧
    (selectedSemanticsModel.symmetryActsOnOriginalAt
        selectedSemanticsModel.symmetry selectedSemanticsModel.originalAction
        selectedSemanticsModel.system selectedSemanticsModel.regime ∧
      ¬changedSymmetryModel.symmetryActsOnOriginalAt
        changedSymmetryModel.symmetry changedSymmetryModel.originalAction
        changedSymmetryModel.system changedSymmetryModel.regime) ∧
    (selectedSemanticsModel.systemDescribedByAt
        selectedSemanticsModel.system selectedSemanticsModel.description
        selectedSemanticsModel.originalAction selectedSemanticsModel.regime ∧
      ¬changedOriginalActionModel.systemDescribedByAt
        changedOriginalActionModel.system changedOriginalActionModel.description
        changedOriginalActionModel.originalAction
        changedOriginalActionModel.regime) ∧
    (selectedSemanticsModel.parentGaugesSymmetryAt
        selectedSemanticsModel.parentAction selectedSemanticsModel.symmetry
        selectedSemanticsModel.originalAction selectedSemanticsModel.regime ∧
      ¬changedParentActionModel.parentGaugesSymmetryAt
        changedParentActionModel.parentAction changedParentActionModel.symmetry
        changedParentActionModel.originalAction changedParentActionModel.regime) ∧
    (selectedSemanticsModel.auxiliaryEliminationProducesDualAt
        selectedSemanticsModel.auxiliaryField selectedSemanticsModel.parentAction
        selectedSemanticsModel.dualAction selectedSemanticsModel.regime ∧
      ¬changedDualActionModel.auxiliaryEliminationProducesDualAt
        changedDualActionModel.auxiliaryField changedDualActionModel.parentAction
        changedDualActionModel.dualAction changedDualActionModel.regime) ∧
    (selectedSemanticsModel.constraintImposesAuxiliaryFlatnessAt
        selectedSemanticsModel.constraintField
        selectedSemanticsModel.auxiliaryField selectedSemanticsModel.parentAction
        selectedSemanticsModel.regime ∧
      ¬changedAuxiliaryFieldModel.constraintImposesAuxiliaryFlatnessAt
        changedAuxiliaryFieldModel.constraintField
        changedAuxiliaryFieldModel.auxiliaryField
        changedAuxiliaryFieldModel.parentAction
        changedAuxiliaryFieldModel.regime) ∧
    (selectedSemanticsModel.constraintImposesAuxiliaryFlatnessAt
        selectedSemanticsModel.constraintField
        selectedSemanticsModel.auxiliaryField selectedSemanticsModel.parentAction
        selectedSemanticsModel.regime ∧
      ¬changedConstraintFieldModel.constraintImposesAuxiliaryFlatnessAt
        changedConstraintFieldModel.constraintField
        changedConstraintFieldModel.auxiliaryField
        changedConstraintFieldModel.parentAction
        changedConstraintFieldModel.regime) ∧
    (selectedSemanticsModel.validAt
        selectedSemanticsModel.description selectedSemanticsModel.regime ∧
      ¬changedRegimeModel.validAt
        changedRegimeModel.description changedRegimeModel.regime) := by
  simp [selectedSemanticsModel, selectedSemanticsContext,
    changedDescriptionModel, changedSystemModel, changedSymmetryModel,
    changedOriginalActionModel, changedParentActionModel,
    changedDualActionModel, changedAuxiliaryFieldModel,
    changedConstraintFieldModel, changedRegimeModel,
    ParentActionDualReductionContext.modelAt]

theorem selected_parent_action_indices_are_distinct :
    selectedSemanticsModel ≠ changedDescriptionModel ∧
      selectedSemanticsModel ≠ changedSystemModel ∧
      selectedSemanticsModel ≠ changedSymmetryModel ∧
      selectedSemanticsModel ≠ changedOriginalActionModel ∧
      selectedSemanticsModel ≠ changedParentActionModel ∧
      selectedSemanticsModel ≠ changedDualActionModel ∧
      selectedSemanticsModel ≠ changedAuxiliaryFieldModel ∧
      selectedSemanticsModel ≠ changedConstraintFieldModel ∧
      selectedSemanticsModel ≠ changedRegimeModel := by
  let differentAt :
      (ParentActionDualReductionModel
        Bool Bool Bool Bool Bool Bool Bool Bool Bool -> Bool) ->
      ParentActionDualReductionModel
        Bool Bool Bool Bool Bool Bool Bool Bool Bool -> Prop :=
    fun projection changed =>
      projection selectedSemanticsModel = false ∧ projection changed = true
  have distinct
      (projection :
        ParentActionDualReductionModel
          Bool Bool Bool Bool Bool Bool Bool Bool Bool -> Bool)
      (changed :
        ParentActionDualReductionModel
          Bool Bool Bool Bool Bool Bool Bool Bool Bool)
      (witness : differentAt projection changed) :
      selectedSemanticsModel ≠ changed := by
    intro equality
    have projected := congrArg projection equality
    rw [witness.1, witness.2] at projected
    exact Bool.noConfusion projected
  exact
    ⟨distinct (fun model => model.description) changedDescriptionModel
        (by decide),
      distinct (fun model => model.system) changedSystemModel (by decide),
      distinct (fun model => model.symmetry) changedSymmetryModel (by decide),
      distinct (fun model => model.originalAction) changedOriginalActionModel
        (by decide),
      distinct (fun model => model.parentAction) changedParentActionModel
        (by decide),
      distinct (fun model => model.dualAction) changedDualActionModel
        (by decide),
      distinct (fun model => model.auxiliaryField) changedAuxiliaryFieldModel
        (by decide),
      distinct (fun model => model.constraintField) changedConstraintFieldModel
        (by decide),
      distinct (fun model => model.regime) changedRegimeModel (by decide)⟩

private theorem changed_relation_is_not_selected
    (changed :
      ParentActionDualReductionModel
        Bool Bool Bool Bool Bool Bool Bool Bool Bool)
    (observe :
      ParentActionDualReductionModel
        Bool Bool Bool Bool Bool Bool Bool Bool Bool -> Prop)
    (changedTrue : observe changed)
    (selectedFalse : ¬observe selectedSemanticsModel) :
    ¬selectedSemanticsContext.SelectedParentActionSemanticsAt changed := by
  intro selected
  have observed := congrArg observe selected
  exact selectedFalse (Eq.mp observed changedTrue)

theorem selected_parent_action_relations_are_not_semantically_inert :
    (¬selectedSemanticsContext.SelectedParentActionSemanticsAt
        changedValidAtModel) ∧
      (¬selectedSemanticsContext.SelectedParentActionSemanticsAt
        changedSystemDescribedByAtModel) ∧
      (¬selectedSemanticsContext.SelectedParentActionSemanticsAt
        changedSymmetryActsAtModel) ∧
      (¬selectedSemanticsContext.SelectedParentActionSemanticsAt
        changedParentGaugesAtModel) ∧
      (¬selectedSemanticsContext.SelectedParentActionSemanticsAt
        changedConstraintFlatnessAtModel) ∧
      (¬selectedSemanticsContext.SelectedParentActionSemanticsAt
        changedGaugeFixingAtModel) ∧
      (¬selectedSemanticsContext.SelectedParentActionSemanticsAt
        changedOriginalRecoveryAtModel) ∧
      (¬selectedSemanticsContext.SelectedParentActionSemanticsAt
        changedDualProductionAtModel) := by
  exact
    ⟨changed_relation_is_not_selected changedValidAtModel
        (fun model => model.validAt true true) (by trivial)
        (by simp [selectedSemanticsModel, selectedSemanticsContext,
          ParentActionDualReductionContext.modelAt]),
      changed_relation_is_not_selected changedSystemDescribedByAtModel
        (fun model => model.systemDescribedByAt true true true true)
        (by trivial)
        (by simp [selectedSemanticsModel, selectedSemanticsContext,
          ParentActionDualReductionContext.modelAt]),
      changed_relation_is_not_selected changedSymmetryActsAtModel
        (fun model => model.symmetryActsOnOriginalAt true true true true)
        (by trivial)
        (by simp [selectedSemanticsModel, selectedSemanticsContext,
          ParentActionDualReductionContext.modelAt]),
      changed_relation_is_not_selected changedParentGaugesAtModel
        (fun model => model.parentGaugesSymmetryAt true true true true)
        (by trivial)
        (by simp [selectedSemanticsModel, selectedSemanticsContext,
          ParentActionDualReductionContext.modelAt]),
      changed_relation_is_not_selected changedConstraintFlatnessAtModel
        (fun model =>
          model.constraintImposesAuxiliaryFlatnessAt true true true true)
        (by trivial)
        (by simp [selectedSemanticsModel, selectedSemanticsContext,
          ParentActionDualReductionContext.modelAt]),
      changed_relation_is_not_selected changedGaugeFixingAtModel
        (fun model => model.gaugeFixingAdmissibleAt true true true true)
        (by trivial)
        (by simp [selectedSemanticsModel, selectedSemanticsContext,
          ParentActionDualReductionContext.modelAt]),
      changed_relation_is_not_selected changedOriginalRecoveryAtModel
        (fun model =>
          model.constraintEliminationRecoversOriginalAt true true true true)
        (by trivial)
        (by simp [selectedSemanticsModel, selectedSemanticsContext,
          ParentActionDualReductionContext.modelAt]),
      changed_relation_is_not_selected changedDualProductionAtModel
        (fun model =>
          model.auxiliaryEliminationProducesDualAt true true true true)
        (by trivial)
        (by simp [selectedSemanticsModel, selectedSemanticsContext,
          ParentActionDualReductionContext.modelAt])⟩

theorem selected_parent_action_model_retains_every_component :
    (selectedSemanticsModel ≠ changedDescriptionModel ∧
      selectedSemanticsModel ≠ changedSystemModel ∧
      selectedSemanticsModel ≠ changedSymmetryModel ∧
      selectedSemanticsModel ≠ changedOriginalActionModel ∧
      selectedSemanticsModel ≠ changedParentActionModel ∧
      selectedSemanticsModel ≠ changedDualActionModel ∧
      selectedSemanticsModel ≠ changedAuxiliaryFieldModel ∧
      selectedSemanticsModel ≠ changedConstraintFieldModel ∧
      selectedSemanticsModel ≠ changedRegimeModel) ∧
    ((¬selectedSemanticsContext.SelectedParentActionSemanticsAt
        changedValidAtModel) ∧
      (¬selectedSemanticsContext.SelectedParentActionSemanticsAt
        changedSystemDescribedByAtModel) ∧
      (¬selectedSemanticsContext.SelectedParentActionSemanticsAt
        changedSymmetryActsAtModel) ∧
      (¬selectedSemanticsContext.SelectedParentActionSemanticsAt
        changedParentGaugesAtModel) ∧
      (¬selectedSemanticsContext.SelectedParentActionSemanticsAt
        changedConstraintFlatnessAtModel) ∧
      (¬selectedSemanticsContext.SelectedParentActionSemanticsAt
        changedGaugeFixingAtModel) ∧
      (¬selectedSemanticsContext.SelectedParentActionSemanticsAt
        changedOriginalRecoveryAtModel) ∧
      (¬selectedSemanticsContext.SelectedParentActionSemanticsAt
        changedDualProductionAtModel)) :=
  ⟨selected_parent_action_indices_are_distinct,
    selected_parent_action_relations_are_not_semantically_inert⟩

inductive DirectParentActionIndex where
  | description
  | system
  | symmetry
  | originalAction
  | parentAction
  | dualAction
  | auxiliaryField
  | constraintField
  | regime
deriving DecidableEq, Repr

inductive DirectParentActionRelation where
  | validity
  | systemDescription
  | symmetryAction
  | parentGauging
  | constraintFlatness
  | gaugeFixing
  | originalRecovery
  | dualProduction
deriving DecidableEq, Repr

def modelWithChangedDirectParentActionIndex
    (index : DirectParentActionIndex) :
    ParentActionDualReductionModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  match index with
  | .description => changedDescriptionModel
  | .system => changedSystemModel
  | .symmetry => changedSymmetryModel
  | .originalAction => changedOriginalActionModel
  | .parentAction => changedParentActionModel
  | .dualAction => changedDualActionModel
  | .auxiliaryField => changedAuxiliaryFieldModel
  | .constraintField => changedConstraintFieldModel
  | .regime => changedRegimeModel

def modelWithChangedDirectParentActionRelation
    (relation : DirectParentActionRelation) :
    ParentActionDualReductionModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  match relation with
  | .validity =>
      { selectedSemanticsModel with validAt := fun _ _ => False }
  | .systemDescription =>
      {
        selectedSemanticsModel with
        systemDescribedByAt := fun _ _ _ _ => False
      }
  | .symmetryAction =>
      {
        selectedSemanticsModel with
        symmetryActsOnOriginalAt := fun _ _ _ _ => False
      }
  | .parentGauging =>
      {
        selectedSemanticsModel with
        parentGaugesSymmetryAt := fun _ _ _ _ => False
      }
  | .constraintFlatness =>
      {
        selectedSemanticsModel with
        constraintImposesAuxiliaryFlatnessAt := fun _ _ _ _ => False
      }
  | .gaugeFixing =>
      {
        selectedSemanticsModel with
        gaugeFixingAdmissibleAt := fun _ _ _ _ => False
      }
  | .originalRecovery =>
      {
        selectedSemanticsModel with
        constraintEliminationRecoversOriginalAt := fun _ _ _ _ => False
      }
  | .dualProduction =>
      {
        selectedSemanticsModel with
        auxiliaryEliminationProducesDualAt := fun _ _ _ _ => False
      }

theorem selected_parent_action_model_exhibits_nonvacuous_dual_reduction :
    selectedSemanticsModel.NonvacuousParentActionDualReductionAt := by
  simp [ParentActionDualReductionModel.NonvacuousParentActionDualReductionAt,
    selectedSemanticsModel, selectedSemanticsContext,
    ParentActionDualReductionContext.modelAt]

theorem every_selected_parent_action_index_directly_changes_nonvacuous_reduction :
    ∀ index : DirectParentActionIndex,
      selectedSemanticsModel.NonvacuousParentActionDualReductionAt ∧
        ¬(modelWithChangedDirectParentActionIndex index
          |>.NonvacuousParentActionDualReductionAt) := by
  intro index
  constructor
  · exact selected_parent_action_model_exhibits_nonvacuous_dual_reduction
  · cases index <;>
      simp [ParentActionDualReductionModel.NonvacuousParentActionDualReductionAt,
        modelWithChangedDirectParentActionIndex, changedDescriptionModel,
        changedSystemModel, changedSymmetryModel, changedOriginalActionModel,
        changedParentActionModel, changedDualActionModel,
        changedAuxiliaryFieldModel, changedConstraintFieldModel,
        changedRegimeModel, selectedSemanticsModel, selectedSemanticsContext,
        ParentActionDualReductionContext.modelAt]

theorem every_parent_action_relation_directly_changes_nonvacuous_reduction :
    ∀ relation : DirectParentActionRelation,
      selectedSemanticsModel.NonvacuousParentActionDualReductionAt ∧
        ¬(modelWithChangedDirectParentActionRelation relation
          |>.NonvacuousParentActionDualReductionAt) := by
  intro relation
  constructor
  · exact selected_parent_action_model_exhibits_nonvacuous_dual_reduction
  · cases relation <;>
      simp [ParentActionDualReductionModel.NonvacuousParentActionDualReductionAt,
        modelWithChangedDirectParentActionRelation, selectedSemanticsModel,
        selectedSemanticsContext, ParentActionDualReductionContext.modelAt]

theorem all_seventeen_parent_action_model_components_directly_change_nonvacuous_reduction :
    selectedSemanticsModel.NonvacuousParentActionDualReductionAt ∧
      (∀ index : DirectParentActionIndex,
        ¬(modelWithChangedDirectParentActionIndex index
          |>.NonvacuousParentActionDualReductionAt)) ∧
        ∀ relation : DirectParentActionRelation,
          ¬(modelWithChangedDirectParentActionRelation relation
            |>.NonvacuousParentActionDualReductionAt) := by
  constructor
  · exact selected_parent_action_model_exhibits_nonvacuous_dual_reduction
  constructor
  · intro index
    exact
      (every_selected_parent_action_index_directly_changes_nonvacuous_reduction
        index).2
  · intro relation
    exact
      (every_parent_action_relation_directly_changes_nonvacuous_reduction
        relation).2

inductive PhysicalParentActionDualitySource where
  | rocekVerlinde1991AbelianCircle
  | deLaOssaQuevedo1992NonabelianGroup
deriving DecidableEq, Repr

structure PhysicalParentActionDualityReadout where
  source : PhysicalParentActionDualitySource
  isometryGroupDimension : Nat
  structureConstantCoefficient : Int
  fieldStrengthDerivativeContribution : Int
  fieldStrengthCommutatorContribution : Int
  originalIsometryMetricComponent : Real
  dualIsometryMetricComponent : Real
  functionalDeterminant : Real
  originalDilaton : Real
  dualDilaton : Real
  dilatonLogarithmSign : Int
  selectedHolonomySectors : Nat
  compactMultiplierPeriodicityRetained : Bool
  multiplierEnforcesFlatness : Bool
  gaugeFieldEliminationRecoversOriginalAction : Bool
  multiplierEliminationProducesDualAction : Bool
  determinantJacobianRetained : Bool
  separateGlobalCompletionSupplied : Bool
  globalCFTEquivalenceDerivedFromLocalParentAlone : Bool

noncomputable def physicalRocekVerlinde1991AbelianParent :
    PhysicalParentActionDualityReadout where
  source := .rocekVerlinde1991AbelianCircle
  isometryGroupDimension := 1
  structureConstantCoefficient := 0
  fieldStrengthDerivativeContribution := 0
  fieldStrengthCommutatorContribution := 0
  originalIsometryMetricComponent := 4
  dualIsometryMetricComponent := 1 / 4
  functionalDeterminant := 4
  originalDilaton := 0
  dualDilaton := Real.log 4
  dilatonLogarithmSign := 1
  selectedHolonomySectors := 3
  compactMultiplierPeriodicityRetained := true
  multiplierEnforcesFlatness := true
  gaugeFieldEliminationRecoversOriginalAction := true
  multiplierEliminationProducesDualAction := true
  determinantJacobianRetained := true
  separateGlobalCompletionSupplied := true
  globalCFTEquivalenceDerivedFromLocalParentAlone := false

noncomputable def physicalDeLaOssaQuevedo1992NonabelianParent :
    PhysicalParentActionDualityReadout where
  source := .deLaOssaQuevedo1992NonabelianGroup
  isometryGroupDimension := 3
  structureConstantCoefficient := 1
  fieldStrengthDerivativeContribution := -1
  fieldStrengthCommutatorContribution := 1
  originalIsometryMetricComponent := 2
  dualIsometryMetricComponent := 1 / 2
  functionalDeterminant := 2
  originalDilaton := 0
  dualDilaton := -(Real.log 2)
  dilatonLogarithmSign := -1
  selectedHolonomySectors := 0
  compactMultiplierPeriodicityRetained := false
  multiplierEnforcesFlatness := true
  gaugeFieldEliminationRecoversOriginalAction := true
  multiplierEliminationProducesDualAction := true
  determinantJacobianRetained := true
  separateGlobalCompletionSupplied := false
  globalCFTEquivalenceDerivedFromLocalParentAlone := false

def PhysicalRocekVerlindeAbelianParentAt
    (readout : PhysicalParentActionDualityReadout) : Prop :=
  readout.source = .rocekVerlinde1991AbelianCircle ∧
    readout.isometryGroupDimension = 1 ∧
      readout.structureConstantCoefficient = 0 ∧
        readout.fieldStrengthCommutatorContribution = 0 ∧
          readout.originalIsometryMetricComponent > 0 ∧
            readout.originalIsometryMetricComponent *
                readout.dualIsometryMetricComponent = 1 ∧
              readout.functionalDeterminant =
                  readout.originalIsometryMetricComponent ∧
                readout.dilatonLogarithmSign = 1 ∧
                  readout.dualDilaton =
                      readout.originalDilaton +
                        Real.log readout.originalIsometryMetricComponent ∧
                    readout.selectedHolonomySectors > 1 ∧
                      readout.compactMultiplierPeriodicityRetained = true ∧
                        readout.multiplierEnforcesFlatness = true ∧
                          readout.gaugeFieldEliminationRecoversOriginalAction =
                              true ∧
                            readout.multiplierEliminationProducesDualAction =
                                true ∧
                              readout.determinantJacobianRetained = true ∧
                                readout.separateGlobalCompletionSupplied =
                                    true ∧
                                  readout.globalCFTEquivalenceDerivedFromLocalParentAlone =
                                    false

def PhysicalDeLaOssaQuevedoNonabelianParentAt
    (readout : PhysicalParentActionDualityReadout) : Prop :=
  readout.source = .deLaOssaQuevedo1992NonabelianGroup ∧
    readout.isometryGroupDimension = 3 ∧
      readout.structureConstantCoefficient ≠ 0 ∧
        readout.fieldStrengthCommutatorContribution ≠ 0 ∧
          readout.fieldStrengthDerivativeContribution +
              readout.fieldStrengthCommutatorContribution = 0 ∧
            readout.functionalDeterminant > 0 ∧
              readout.dilatonLogarithmSign = -1 ∧
                readout.dualDilaton =
                    readout.originalDilaton -
                      Real.log readout.functionalDeterminant ∧
                  readout.multiplierEnforcesFlatness = true ∧
                    readout.gaugeFieldEliminationRecoversOriginalAction =
                        true ∧
                      readout.multiplierEliminationProducesDualAction =
                          true ∧
                        readout.determinantJacobianRetained = true ∧
                          readout.separateGlobalCompletionSupplied = false ∧
                            readout.globalCFTEquivalenceDerivedFromLocalParentAlone =
                              false

theorem physical_rocek_verlinde_abelian_parent_is_nonvacuous :
    PhysicalRocekVerlindeAbelianParentAt
      physicalRocekVerlinde1991AbelianParent := by
  norm_num [PhysicalRocekVerlindeAbelianParentAt,
    physicalRocekVerlinde1991AbelianParent]
  rfl

theorem physical_de_la_ossa_quevedo_nonabelian_parent_is_nonvacuous :
    PhysicalDeLaOssaQuevedoNonabelianParentAt
      physicalDeLaOssaQuevedo1992NonabelianParent := by
  norm_num [PhysicalDeLaOssaQuevedoNonabelianParentAt,
    physicalDeLaOssaQuevedo1992NonabelianParent]

noncomputable def physicalRocekVerlindeWrongDualMetric :
    PhysicalParentActionDualityReadout :=
  { physicalRocekVerlinde1991AbelianParent with
    dualIsometryMetricComponent := 4 }

noncomputable def physicalRocekVerlindeMissingGlobalHolonomies :
    PhysicalParentActionDualityReadout :=
  { physicalRocekVerlinde1991AbelianParent with
    selectedHolonomySectors := 1 }

noncomputable def physicalDeLaOssaMissingNonabelianCommutator :
    PhysicalParentActionDualityReadout :=
  { physicalDeLaOssaQuevedo1992NonabelianParent with
    fieldStrengthCommutatorContribution := 0 }

noncomputable def physicalDeLaOssaWrongDilatonShiftSign :
    PhysicalParentActionDualityReadout :=
  { physicalDeLaOssaQuevedo1992NonabelianParent with
    dilatonLogarithmSign := 1 }

noncomputable def physicalDeLaOssaGlobalDualityOverclaim :
    PhysicalParentActionDualityReadout :=
  { physicalDeLaOssaQuevedo1992NonabelianParent with
    globalCFTEquivalenceDerivedFromLocalParentAlone := true }

theorem physical_parent_actions_reject_wrong_metrics_commutators_and_global_claims :
    ¬PhysicalRocekVerlindeAbelianParentAt
        physicalRocekVerlindeWrongDualMetric ∧
      ¬PhysicalRocekVerlindeAbelianParentAt
        physicalRocekVerlindeMissingGlobalHolonomies ∧
        ¬PhysicalDeLaOssaQuevedoNonabelianParentAt
          physicalDeLaOssaMissingNonabelianCommutator ∧
          ¬PhysicalDeLaOssaQuevedoNonabelianParentAt
            physicalDeLaOssaWrongDilatonShiftSign ∧
            ¬PhysicalDeLaOssaQuevedoNonabelianParentAt
              physicalDeLaOssaGlobalDualityOverclaim := by
  norm_num [PhysicalRocekVerlindeAbelianParentAt,
    PhysicalDeLaOssaQuevedoNonabelianParentAt,
    physicalRocekVerlindeWrongDualMetric,
    physicalRocekVerlindeMissingGlobalHolonomies,
    physicalDeLaOssaMissingNonabelianCommutator,
    physicalDeLaOssaWrongDilatonShiftSign,
    physicalDeLaOssaGlobalDualityOverclaim,
    physicalRocekVerlinde1991AbelianParent,
    physicalDeLaOssaQuevedo1992NonabelianParent]

theorem
    parent_actions_distinguish_abelian_radius_inversion_nonabelian_curvature_and_global_scope :
    PhysicalRocekVerlindeAbelianParentAt
        physicalRocekVerlinde1991AbelianParent ∧
      PhysicalDeLaOssaQuevedoNonabelianParentAt
        physicalDeLaOssaQuevedo1992NonabelianParent ∧
        physicalRocekVerlinde1991AbelianParent.isometryGroupDimension = 1 ∧
          physicalRocekVerlinde1991AbelianParent.dilatonLogarithmSign = 1 ∧
            physicalDeLaOssaQuevedo1992NonabelianParent.isometryGroupDimension =
                3 ∧
              physicalDeLaOssaQuevedo1992NonabelianParent.fieldStrengthCommutatorContribution =
                  1 ∧
                physicalDeLaOssaQuevedo1992NonabelianParent.dilatonLogarithmSign =
                    -1 ∧
                  ¬PhysicalRocekVerlindeAbelianParentAt
                    physicalRocekVerlindeMissingGlobalHolonomies ∧
                    ¬PhysicalDeLaOssaQuevedoNonabelianParentAt
                      physicalDeLaOssaGlobalDualityOverclaim := by
  norm_num [PhysicalRocekVerlindeAbelianParentAt,
    PhysicalDeLaOssaQuevedoNonabelianParentAt,
    physicalRocekVerlindeMissingGlobalHolonomies,
    physicalDeLaOssaGlobalDualityOverclaim,
    physicalRocekVerlinde1991AbelianParent,
    physicalDeLaOssaQuevedo1992NonabelianParent]
  rfl

end ParentActionDualReductionCountermodels

end PhysicsLogic.Framework
