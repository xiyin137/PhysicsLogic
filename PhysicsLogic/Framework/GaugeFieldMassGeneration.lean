import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.SymmetryBreakingAndAnomaly
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Tactic

/-!
# Gauge-Field Mass Generation in a Broken Vacuum

Englert-Brout 1964 and Higgs 1964 independently realize this narrow shared
inference. A locally gauge-invariant system has a nonzero broken-vacuum order
parameter. A paper-local calculation gives a mass to the gauge field associated
with a generator that moves the vacuum while preserving gauge invariance. A
field associated with a generator that preserves the vacuum remains massless,
and a paper-local bridge identifies the broken-vacuum mode supplying the new
longitudinal response.

Englert-Brout's lowest-order Abelian vacuum-polarization calculation and
Higgs's linearized U(1) classical field-equation calculation remain distinct
paper-local predecessor routes. Their adapters separately retain the
compact-group or semisimple component-mass calculation selected for this
shared model; the simple-model mass is not identified with that group-level
mass. Their actual calculation and scope predicates preserve those
distinctions; the shared model does not replace them by a route label. This
module supplies neither an all-orders quantum theorem nor the paper-local
polarization tensor, Lagrangian, Ward identity, field redefinition, or mass
formula.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.SymmetryBreakingAndAnomaly

universe
  uSystem uGroup uGenerator uVacuum uOrder uGaugeField uMode uMass uRegime
  uDerivation uTheory uWorld

/-- A selected gauge field associated with a vacuum-moving generator. -/
structure BrokenDirectionGaugeFieldComponent
    (System : Type uSystem) (SymmetryGroup : Type uGroup)
    (Generator : Type uGenerator) (GaugeField : Type uGaugeField) where
  system : System
  symmetryGroup : SymmetryGroup
  brokenGenerator : Generator
  gaugeField : GaugeField

/-- The broken-vacuum longitudinal-response activity and selected mass datum. -/
structure BrokenVacuumMassGenerationActivity
    (System : Type uSystem) (Generator : Type uGenerator)
    (OrderParameter : Type uOrder) (GaugeField : Type uGaugeField)
    (Mode : Type uMode) (Mass : Type uMass) where
  system : System
  brokenGenerator : Generator
  vacuumOrder : OrderParameter
  gaugeField : GaugeField
  longitudinalModeSource : Mode
  generatedMass : Mass

/-- A locally gauge-invariant broken vacuum with broken and residual roles. -/
structure BrokenResidualVacuumOrganization
    (System : Type uSystem) (SymmetryGroup : Type uGroup)
    (Generator : Type uGenerator) (Vacuum : Type uVacuum)
    (OrderParameter : Type uOrder) (GaugeField : Type uGaugeField) where
  system : System
  symmetryGroup : SymmetryGroup
  brokenGenerator : Generator
  residualGenerator : Generator
  vacuum : Vacuum
  vacuumOrder : OrderParameter
  massiveGaugeField : GaugeField
  residualGaugeField : GaugeField

/-- Selective mass generation with a massless residual gauge direction. -/
structure SelectiveGaugeFieldMassGenerationPhenomenon
    (System : Type uSystem) (SymmetryGroup : Type uGroup)
    (Generator : Type uGenerator) (GaugeField : Type uGaugeField)
    (Mode : Type uMode) (Mass : Type uMass) where
  system : System
  symmetryGroup : SymmetryGroup
  brokenGenerator : Generator
  residualGenerator : Generator
  massiveGaugeField : GaugeField
  residualGaugeField : GaugeField
  longitudinalModeSource : Mode
  generatedMass : Mass

structure GaugeFieldMassGenerationModel
    (System : Type uSystem)
    (SymmetryGroup : Type uGroup)
    (Generator : Type uGenerator)
    (Vacuum : Type uVacuum)
    (OrderParameter : Type uOrder)
    (GaugeField : Type uGaugeField)
    (Mode : Type uMode)
    (Mass : Type uMass)
    (Regime : Type uRegime) where
  system : System
  symmetryGroup : SymmetryGroup
  brokenGenerator : Generator
  residualGenerator : Generator
  vacuum : Vacuum
  vacuumOrder : OrderParameter
  massiveGaugeField : GaugeField
  residualGaugeField : GaugeField
  longitudinalModeSource : Mode
  generatedMass : Mass
  regime : Regime
  validAt : System -> Regime -> Prop
  systemSelectedAt : System -> Regime -> Prop
  localGaugeInvariantAt : SymmetryGroup -> System -> Regime -> Prop
  brokenVacuumSelectedAt :
    Vacuum -> SymmetryGroup -> System -> Regime -> Prop
  nonzeroOrderAt :
    OrderParameter -> Vacuum -> System -> Regime -> Prop
  brokenGeneratorRotatesVacuumAt :
    Generator -> Vacuum -> OrderParameter -> System -> Regime -> Prop
  residualGeneratorStabilizesVacuumAt :
    Generator -> Vacuum -> System -> Regime -> Prop
  gaugeFieldAssociatedToGeneratorAt :
    GaugeField -> Generator -> SymmetryGroup -> System -> Regime -> Prop
  massGenerationCalculatedAt :
    Mass -> GaugeField -> OrderParameter -> System -> Regime -> Prop
  gaugeInvarianceMaintainedAt :
    SymmetryGroup -> GaugeField -> Mass -> System -> Regime -> Prop
  brokenDirectionGaugeFieldMassiveAt :
    GaugeField -> Generator -> Mass -> System -> Regime -> Prop
  residualDirectionGaugeFieldMasslessAt :
    GaugeField -> Generator -> System -> Regime -> Prop
  brokenVacuumModeSuppliesLongitudinalResponseAt :
    Mode -> GaugeField -> Generator -> System -> Regime -> Prop
  scopeQualifiedAt : System -> Regime -> Prop

/--
Proof-free ordinary constraint for one selected broken-vacuum gauge-mass
route. It retains the shared physical indices but no proof that the route
applies and no generated-mass output.
-/
structure GaugeFieldMassGenerationConstraint
    (System : Type uSystem)
    (SymmetryGroup : Type uGroup)
    (Generator : Type uGenerator)
    (Vacuum : Type uVacuum)
    (OrderParameter : Type uOrder)
    (GaugeField : Type uGaugeField)
    (Mode : Type uMode)
    (Mass : Type uMass)
    (Regime : Type uRegime) where
  system : System
  symmetryGroup : SymmetryGroup
  brokenGenerator : Generator
  residualGenerator : Generator
  vacuum : Vacuum
  vacuumOrder : OrderParameter
  massiveGaugeField : GaugeField
  residualGaugeField : GaugeField
  longitudinalModeSource : Mode
  generatedMass : Mass
  regime : Regime

/--
Proof-free source constraint for one paper-local gauge-mass derivation. It
retains the ordinary gauge-mass constraint, a typed derivation token, and a
proposition-valued interpretation of that token, but no proof or generated
mass output.
-/
structure GaugeFieldMassGenerationSourceConstraint
    (System : Type uSystem)
    (SymmetryGroup : Type uGroup)
    (Generator : Type uGenerator)
    (Vacuum : Type uVacuum)
    (OrderParameter : Type uOrder)
    (GaugeField : Type uGaugeField)
    (Mode : Type uMode)
    (Mass : Type uMass)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  massConstraint :
    GaugeFieldMassGenerationConstraint System SymmetryGroup Generator Vacuum
      OrderParameter GaugeField Mode Mass Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

namespace GaugeFieldMassGenerationModel

variable
  {System : Type uSystem}
  {SymmetryGroup : Type uGroup}
  {Generator : Type uGenerator}
  {Vacuum : Type uVacuum}
  {OrderParameter : Type uOrder}
  {GaugeField : Type uGaugeField}
  {Mode : Type uMode}
  {Mass : Type uMass}
  {Regime : Type uRegime}

def selectedBrokenDirectionGaugeFieldComponent
    (model :
      GaugeFieldMassGenerationModel System SymmetryGroup Generator Vacuum
        OrderParameter GaugeField Mode Mass Regime) :
    BrokenDirectionGaugeFieldComponent
      System SymmetryGroup Generator GaugeField where
  system := model.system
  symmetryGroup := model.symmetryGroup
  brokenGenerator := model.brokenGenerator
  gaugeField := model.massiveGaugeField

def selectedBrokenVacuumMassGenerationActivity
    (model :
      GaugeFieldMassGenerationModel System SymmetryGroup Generator Vacuum
        OrderParameter GaugeField Mode Mass Regime) :
    BrokenVacuumMassGenerationActivity
      System Generator OrderParameter GaugeField Mode Mass where
  system := model.system
  brokenGenerator := model.brokenGenerator
  vacuumOrder := model.vacuumOrder
  gaugeField := model.massiveGaugeField
  longitudinalModeSource := model.longitudinalModeSource
  generatedMass := model.generatedMass

def selectedBrokenResidualVacuumOrganization
    (model :
      GaugeFieldMassGenerationModel System SymmetryGroup Generator Vacuum
        OrderParameter GaugeField Mode Mass Regime) :
    BrokenResidualVacuumOrganization
      System SymmetryGroup Generator Vacuum OrderParameter GaugeField where
  system := model.system
  symmetryGroup := model.symmetryGroup
  brokenGenerator := model.brokenGenerator
  residualGenerator := model.residualGenerator
  vacuum := model.vacuum
  vacuumOrder := model.vacuumOrder
  massiveGaugeField := model.massiveGaugeField
  residualGaugeField := model.residualGaugeField

def selectedSelectiveGaugeFieldMassGenerationPhenomenon
    (model :
      GaugeFieldMassGenerationModel System SymmetryGroup Generator Vacuum
        OrderParameter GaugeField Mode Mass Regime) :
    SelectiveGaugeFieldMassGenerationPhenomenon
      System SymmetryGroup Generator GaugeField Mode Mass where
  system := model.system
  symmetryGroup := model.symmetryGroup
  brokenGenerator := model.brokenGenerator
  residualGenerator := model.residualGenerator
  massiveGaugeField := model.massiveGaugeField
  residualGaugeField := model.residualGaugeField
  longitudinalModeSource := model.longitudinalModeSource
  generatedMass := model.generatedMass

/-- Shared physical indices constraining the selected gauge-mass route. -/
def selectedGaugeFieldMassGenerationConstraint
    (model :
      GaugeFieldMassGenerationModel System SymmetryGroup Generator Vacuum
        OrderParameter GaugeField Mode Mass Regime) :
    GaugeFieldMassGenerationConstraint System SymmetryGroup Generator Vacuum
      OrderParameter GaugeField Mode Mass Regime where
  system := model.system
  symmetryGroup := model.symmetryGroup
  brokenGenerator := model.brokenGenerator
  residualGenerator := model.residualGenerator
  vacuum := model.vacuum
  vacuumOrder := model.vacuumOrder
  massiveGaugeField := model.massiveGaugeField
  residualGaugeField := model.residualGaugeField
  longitudinalModeSource := model.longitudinalModeSource
  generatedMass := model.generatedMass
  regime := model.regime

/-- Exact proof-free source constraint selected by a model and derivation. -/
def selectedGaugeFieldMassGenerationSourceConstraint
    (model :
      GaugeFieldMassGenerationModel System SymmetryGroup Generator Vacuum
        OrderParameter GaugeField Mode Mass Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    GaugeFieldMassGenerationSourceConstraint
      System SymmetryGroup Generator Vacuum OrderParameter GaugeField Mode Mass
        Regime Derivation where
  massConstraint := model.selectedGaugeFieldMassGenerationConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-!
The explanatory projection is conditional on the selected broken vacuum. The
gauge field in the broken direction is the component; the broken-vacuum mode
supplying longitudinal response is the activity; the locally gauge-invariant vacuum
with distinct broken and residual directions is the organization; and the
selective massive/massless gauge-field pattern is the phenomenon. It does not
explain why the vacuum broke, and it adds no all-orders or quantized-theory
claim. The separate mass calculation belongs to prediction, not physical
activity.
-/
def toMechanisticExplanationContext
    (model :
      GaugeFieldMassGenerationModel System SymmetryGroup Generator Vacuum
        OrderParameter GaugeField Mode Mass Regime) :
    MechanisticExplanationContext
      (BrokenDirectionGaugeFieldComponent
        System SymmetryGroup Generator GaugeField)
      (BrokenVacuumMassGenerationActivity
        System Generator OrderParameter GaugeField Mode Mass)
      (BrokenResidualVacuumOrganization
        System SymmetryGroup Generator Vacuum OrderParameter GaugeField)
      (SelectiveGaugeFieldMassGenerationPhenomenon
        System SymmetryGroup Generator GaugeField Mode Mass)
      Regime where
  componentIn := fun component organization regime =>
    component = model.selectedBrokenDirectionGaugeFieldComponent ∧
      organization = model.selectedBrokenResidualVacuumOrganization ∧
        regime = model.regime ∧
          component.system = organization.system ∧
            component.symmetryGroup = organization.symmetryGroup ∧
              component.brokenGenerator = organization.brokenGenerator ∧
                component.gaugeField = organization.massiveGaugeField ∧
                  model.gaugeFieldAssociatedToGeneratorAt
                    component.gaugeField component.brokenGenerator
                      component.symmetryGroup component.system regime
  activityOf := fun activity component regime =>
    activity = model.selectedBrokenVacuumMassGenerationActivity ∧
      component = model.selectedBrokenDirectionGaugeFieldComponent ∧
        regime = model.regime ∧
          activity.system = component.system ∧
            activity.brokenGenerator = component.brokenGenerator ∧
              activity.gaugeField = component.gaugeField ∧
                model.brokenVacuumModeSuppliesLongitudinalResponseAt
                  activity.longitudinalModeSource activity.gaugeField
                    activity.brokenGenerator activity.system regime
  organizedAs := fun organization regime =>
    organization = model.selectedBrokenResidualVacuumOrganization ∧
      regime = model.regime ∧
        model.validAt organization.system regime ∧
          model.systemSelectedAt organization.system regime ∧
            model.localGaugeInvariantAt
                organization.symmetryGroup organization.system regime ∧
              model.brokenVacuumSelectedAt
                  organization.vacuum organization.symmetryGroup
                    organization.system regime ∧
                model.nonzeroOrderAt
                    organization.vacuumOrder organization.vacuum
                      organization.system regime ∧
                  model.brokenGeneratorRotatesVacuumAt
                      organization.brokenGenerator organization.vacuum
                        organization.vacuumOrder organization.system regime ∧
                    model.residualGeneratorStabilizesVacuumAt
                        organization.residualGenerator organization.vacuum
                          organization.system regime ∧
                      model.gaugeFieldAssociatedToGeneratorAt
                          organization.massiveGaugeField
                            organization.brokenGenerator
                              organization.symmetryGroup organization.system
                                regime ∧
                        model.gaugeFieldAssociatedToGeneratorAt
                            organization.residualGaugeField
                              organization.residualGenerator
                                organization.symmetryGroup organization.system
                                  regime ∧
                          organization.brokenGenerator ≠
                              organization.residualGenerator ∧
                            organization.massiveGaugeField ≠
                              organization.residualGaugeField
  organizationProduces := fun organization phenomenon regime =>
    organization = model.selectedBrokenResidualVacuumOrganization ∧
      phenomenon =
        model.selectedSelectiveGaugeFieldMassGenerationPhenomenon ∧
        regime = model.regime ∧
          phenomenon.system = organization.system ∧
            phenomenon.symmetryGroup = organization.symmetryGroup ∧
              phenomenon.brokenGenerator = organization.brokenGenerator ∧
                phenomenon.residualGenerator =
                    organization.residualGenerator ∧
                  phenomenon.massiveGaugeField =
                      organization.massiveGaugeField ∧
                    phenomenon.residualGaugeField =
                        organization.residualGaugeField ∧
                      model.gaugeInvarianceMaintainedAt
                          phenomenon.symmetryGroup
                            phenomenon.massiveGaugeField
                              phenomenon.generatedMass phenomenon.system
                                regime ∧
                        model.brokenDirectionGaugeFieldMassiveAt
                            phenomenon.massiveGaugeField
                              phenomenon.brokenGenerator
                                phenomenon.generatedMass phenomenon.system
                                  regime ∧
                          model.residualDirectionGaugeFieldMasslessAt
                            phenomenon.residualGaugeField
                              phenomenon.residualGenerator phenomenon.system
                                regime
  predictsPhenomenon := fun phenomenon regime =>
    phenomenon =
        model.selectedSelectiveGaugeFieldMassGenerationPhenomenon ∧
      regime = model.regime ∧
        model.massGenerationCalculatedAt
            phenomenon.generatedMass phenomenon.massiveGaugeField
              model.vacuumOrder phenomenon.system regime ∧
          model.brokenDirectionGaugeFieldMassiveAt
              phenomenon.massiveGaugeField phenomenon.brokenGenerator
                phenomenon.generatedMass phenomenon.system regime ∧
            model.residualDirectionGaugeFieldMasslessAt
                phenomenon.residualGaugeField phenomenon.residualGenerator
                  phenomenon.system regime ∧
              model.brokenVacuumModeSuppliesLongitudinalResponseAt
                  phenomenon.longitudinalModeSource
                    phenomenon.massiveGaugeField phenomenon.brokenGenerator
                      phenomenon.system regime ∧
                model.scopeQualifiedAt phenomenon.system regime

/-- The selected broken-vacuum route mechanistically explains its mass pattern. -/
def DirectMechanisticGaugeFieldMassGenerationExplanationAt
    (model :
      GaugeFieldMassGenerationModel System SymmetryGroup Generator Vacuum
        OrderParameter GaugeField Mode Mass Regime) : Prop :=
  model.toMechanisticExplanationContext.MechanisticallyExplains
    model.selectedSelectiveGaugeFieldMassGenerationPhenomenon model.regime

/-- Direct occurrence of the selected selective gauge-mass phenomenon. -/
def SelectedSelectiveGaugeFieldMassGenerationPhenomenonAt
    (model :
      GaugeFieldMassGenerationModel System SymmetryGroup Generator Vacuum
        OrderParameter GaugeField Mode Mass Regime) : Prop :=
  model.toMechanisticExplanationContext.predictsPhenomenon
    model.selectedSelectiveGaugeFieldMassGenerationPhenomenon model.regime

end GaugeFieldMassGenerationModel

structure GaugeFieldMassGenerationTheory
    (Theory : Type uTheory)
    (System : Type uSystem)
    (SymmetryGroup : Type uGroup)
    (Generator : Type uGenerator)
    (Vacuum : Type uVacuum)
    (OrderParameter : Type uOrder)
    (GaugeField : Type uGaugeField)
    (Mode : Type uMode)
    (Mass : Type uMass)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    GaugeFieldMassGenerationModel System SymmetryGroup Generator Vacuum
      OrderParameter GaugeField Mode Mass Regime

structure GaugeFieldMassGenerationWorld
    (World : Type uWorld)
    (System : Type uSystem)
    (SymmetryGroup : Type uGroup)
    (Generator : Type uGenerator)
    (Vacuum : Type uVacuum)
    (OrderParameter : Type uOrder)
    (GaugeField : Type uGaugeField)
    (Mode : Type uMode)
    (Mass : Type uMass)
    (Regime : Type uRegime) where
  world : World
  model :
    GaugeFieldMassGenerationModel System SymmetryGroup Generator Vacuum
      OrderParameter GaugeField Mode Mass Regime

inductive GaugeFieldMassGenerationClaim where
  | selectedGaugeMassSemantics
  | selectedGaugeMassSetup
  | validRegime
  | selectedSystem
  | localGaugeInvariance
  | selectedBrokenVacuum
  | nonzeroVacuumOrder
  | brokenAndResidualGenerators
  | associatedGaugeFields
  | calculatedGaugeFieldMass
  | maintainedGaugeInvariance
  | massiveBrokenDirection
  | masslessResidualDirection
  | longitudinalModeResponse
  | qualifiedScope
  | routeApplicable
  | establishedGaugeFieldMassGeneration
deriving DecidableEq, Repr

structure GaugeFieldMassGenerationInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (System : Type uSystem)
    (SymmetryGroup : Type uGroup)
    (Generator : Type uGenerator)
    (Vacuum : Type uVacuum)
    (OrderParameter : Type uOrder)
    (GaugeField : Type uGaugeField)
    (Mode : Type uMode)
    (Mass : Type uMass)
    (Regime : Type uRegime) where
  theoryUsesGaugeMassModel :
    Theory ->
      GaugeFieldMassGenerationModel System SymmetryGroup Generator Vacuum
        OrderParameter GaugeField Mode Mass Regime -> Prop
  gaugeMassModelRepresentsWorld :
    GaugeFieldMassGenerationModel System SymmetryGroup Generator Vacuum
        OrderParameter GaugeField Mode Mass Regime -> World -> Prop
  theoryClaim :
    Theory ->
      GaugeFieldMassGenerationModel System SymmetryGroup Generator Vacuum
          OrderParameter GaugeField Mode Mass Regime ->
        GaugeFieldMassGenerationClaim -> Prop
  physicalClaim :
    World ->
      GaugeFieldMassGenerationModel System SymmetryGroup Generator Vacuum
          OrderParameter GaugeField Mode Mass Regime ->
        GaugeFieldMassGenerationClaim -> Prop

structure GaugeFieldMassGenerationContext
    (System : Type uSystem)
    (SymmetryGroup : Type uGroup)
    (Generator : Type uGenerator)
    (Vacuum : Type uVacuum)
    (OrderParameter : Type uOrder)
    (GaugeField : Type uGaugeField)
    (Mode : Type uMode)
    (Mass : Type uMass)
    (Regime : Type uRegime) where
  selectedSystem : System
  selectedSymmetryGroup : SymmetryGroup
  selectedBrokenGenerator : Generator
  selectedResidualGenerator : Generator
  selectedVacuum : Vacuum
  selectedVacuumOrder : OrderParameter
  selectedMassiveGaugeField : GaugeField
  selectedResidualGaugeField : GaugeField
  selectedLongitudinalModeSource : Mode
  selectedGeneratedMass : Mass
  selectedRegime : Regime
  validAt : System -> Regime -> Prop
  systemSelectedAt : System -> Regime -> Prop
  localGaugeInvariantAt : SymmetryGroup -> System -> Regime -> Prop
  brokenVacuumSelectedAt :
    Vacuum -> SymmetryGroup -> System -> Regime -> Prop
  nonzeroOrderAt :
    OrderParameter -> Vacuum -> System -> Regime -> Prop
  brokenGeneratorRotatesVacuumAt :
    Generator -> Vacuum -> OrderParameter -> System -> Regime -> Prop
  residualGeneratorStabilizesVacuumAt :
    Generator -> Vacuum -> System -> Regime -> Prop
  gaugeFieldAssociatedToGeneratorAt :
    GaugeField -> Generator -> SymmetryGroup -> System -> Regime -> Prop
  massGenerationCalculatedAt :
    Mass -> GaugeField -> OrderParameter -> System -> Regime -> Prop
  gaugeInvarianceMaintainedAt :
    SymmetryGroup -> GaugeField -> Mass -> System -> Regime -> Prop
  brokenDirectionGaugeFieldMassiveAt :
    GaugeField -> Generator -> Mass -> System -> Regime -> Prop
  residualDirectionGaugeFieldMasslessAt :
    GaugeField -> Generator -> System -> Regime -> Prop
  brokenVacuumModeSuppliesLongitudinalResponseAt :
    Mode -> GaugeField -> Generator -> System -> Regime -> Prop
  scopeQualifiedAt : System -> Regime -> Prop

namespace GaugeFieldMassGenerationContext

variable
  {System : Type uSystem}
  {SymmetryGroup : Type uGroup}
  {Generator : Type uGenerator}
  {Vacuum : Type uVacuum}
  {OrderParameter : Type uOrder}
  {GaugeField : Type uGaugeField}
  {Mode : Type uMode}
  {Mass : Type uMass}
  {Regime : Type uRegime}
  (context : GaugeFieldMassGenerationContext System SymmetryGroup Generator
    Vacuum OrderParameter GaugeField Mode Mass Regime)

def modelAt
    (system : System)
    (symmetryGroup : SymmetryGroup)
    (brokenGenerator residualGenerator : Generator)
    (vacuum : Vacuum)
    (vacuumOrder : OrderParameter)
    (massiveGaugeField residualGaugeField : GaugeField)
    (longitudinalModeSource : Mode)
    (generatedMass : Mass)
    (regime : Regime) :
    GaugeFieldMassGenerationModel System SymmetryGroup Generator Vacuum
      OrderParameter GaugeField Mode Mass Regime where
  system := system
  symmetryGroup := symmetryGroup
  brokenGenerator := brokenGenerator
  residualGenerator := residualGenerator
  vacuum := vacuum
  vacuumOrder := vacuumOrder
  massiveGaugeField := massiveGaugeField
  residualGaugeField := residualGaugeField
  longitudinalModeSource := longitudinalModeSource
  generatedMass := generatedMass
  regime := regime
  validAt := context.validAt
  systemSelectedAt := context.systemSelectedAt
  localGaugeInvariantAt := context.localGaugeInvariantAt
  brokenVacuumSelectedAt := context.brokenVacuumSelectedAt
  nonzeroOrderAt := context.nonzeroOrderAt
  brokenGeneratorRotatesVacuumAt := context.brokenGeneratorRotatesVacuumAt
  residualGeneratorStabilizesVacuumAt :=
    context.residualGeneratorStabilizesVacuumAt
  gaugeFieldAssociatedToGeneratorAt := context.gaugeFieldAssociatedToGeneratorAt
  massGenerationCalculatedAt := context.massGenerationCalculatedAt
  gaugeInvarianceMaintainedAt := context.gaugeInvarianceMaintainedAt
  brokenDirectionGaugeFieldMassiveAt :=
    context.brokenDirectionGaugeFieldMassiveAt
  residualDirectionGaugeFieldMasslessAt :=
    context.residualDirectionGaugeFieldMasslessAt
  brokenVacuumModeSuppliesLongitudinalResponseAt :=
    context.brokenVacuumModeSuppliesLongitudinalResponseAt
  scopeQualifiedAt := context.scopeQualifiedAt

/--
The unique gauge-mass model fixed by the context's eleven selected physical
values and fourteen route-defining relation families.
-/
def selectedModel :
    GaugeFieldMassGenerationModel System SymmetryGroup Generator Vacuum
      OrderParameter GaugeField Mode Mass Regime :=
  context.modelAt context.selectedSystem context.selectedSymmetryGroup
    context.selectedBrokenGenerator context.selectedResidualGenerator
      context.selectedVacuum context.selectedVacuumOrder
        context.selectedMassiveGaugeField context.selectedResidualGaugeField
          context.selectedLongitudinalModeSource context.selectedGeneratedMass
            context.selectedRegime

/--
Exact selected semantics is equality with the context-owned model. A candidate
cannot select its own physical values.
-/
def SelectedGaugeMassSemanticsAt
    (model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime) : Prop :=
  model = context.selectedModel

def GaugeMassSetupAt
    (_context : GaugeFieldMassGenerationContext System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime)
    (model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime) : Prop :=
  model.validAt model.system model.regime ∧
    model.systemSelectedAt model.system model.regime ∧
      model.localGaugeInvariantAt
          model.symmetryGroup model.system model.regime ∧
        model.brokenVacuumSelectedAt
            model.vacuum model.symmetryGroup model.system model.regime ∧
          model.nonzeroOrderAt
              model.vacuumOrder model.vacuum model.system model.regime ∧
            model.brokenGeneratorRotatesVacuumAt
                model.brokenGenerator model.vacuum model.vacuumOrder
                  model.system model.regime ∧
              model.residualGeneratorStabilizesVacuumAt
                  model.residualGenerator model.vacuum model.system
                    model.regime ∧
                model.gaugeFieldAssociatedToGeneratorAt
                    model.massiveGaugeField model.brokenGenerator
                      model.symmetryGroup model.system model.regime ∧
                  model.gaugeFieldAssociatedToGeneratorAt
                      model.residualGaugeField model.residualGenerator
                        model.symmetryGroup model.system model.regime ∧
                    model.brokenGenerator ≠ model.residualGenerator ∧
                      model.massiveGaugeField ≠ model.residualGaugeField

def MassGenerationCalculationAt
    (model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime) : Prop :=
  context.GaugeMassSetupAt model ->
    model.massGenerationCalculatedAt
        model.generatedMass model.massiveGaugeField model.vacuumOrder
          model.system model.regime ∧
      model.gaugeInvarianceMaintainedAt
        model.symmetryGroup model.massiveGaugeField model.generatedMass
          model.system model.regime

def BrokenDirectionMassBridgeAt
    (model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime) : Prop :=
  context.GaugeMassSetupAt model ->
    model.massGenerationCalculatedAt
        model.generatedMass model.massiveGaugeField model.vacuumOrder
          model.system model.regime ->
      model.brokenDirectionGaugeFieldMassiveAt
          model.massiveGaugeField model.brokenGenerator model.generatedMass
            model.system model.regime ∧
        model.brokenVacuumModeSuppliesLongitudinalResponseAt
          model.longitudinalModeSource model.massiveGaugeField
            model.brokenGenerator model.system model.regime

def ResidualMasslessnessCalculationAt
    (model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime) : Prop :=
  context.GaugeMassSetupAt model ->
    model.residualDirectionGaugeFieldMasslessAt
      model.residualGaugeField model.residualGenerator model.system model.regime

def ScopeAssessmentAt
    (model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime) : Prop :=
  context.GaugeMassSetupAt model ->
    model.scopeQualifiedAt model.system model.regime

def TechnicalRouteApplicableAt
    (model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime) : Prop :=
  context.GaugeMassSetupAt model ∧
    context.MassGenerationCalculationAt model ∧
      context.BrokenDirectionMassBridgeAt model ∧
        context.ResidualMasslessnessCalculationAt model ∧
          context.ScopeAssessmentAt model

def GaugeFieldMassGenerationRouteApplicableAt
    (model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime) : Prop :=
  context.SelectedGaugeMassSemanticsAt model ∧
    context.TechnicalRouteApplicableAt model

/--
Direct physical content of one gauge-mass result. It retains the actual
broken-vacuum setup, all six consumed outputs, qualified scope, and genuinely
different broken and residual directions. It stores no implication-valued
calculation or bridge contract.
-/
def NonvacuousGaugeFieldMassGenerationAt
    (model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime) : Prop :=
  context.GaugeMassSetupAt model ∧
    model.massGenerationCalculatedAt
        model.generatedMass model.massiveGaugeField model.vacuumOrder
          model.system model.regime ∧
      model.gaugeInvarianceMaintainedAt
          model.symmetryGroup model.massiveGaugeField model.generatedMass
            model.system model.regime ∧
        model.brokenDirectionGaugeFieldMassiveAt
            model.massiveGaugeField model.brokenGenerator model.generatedMass
              model.system model.regime ∧
          model.residualDirectionGaugeFieldMasslessAt
              model.residualGaugeField model.residualGenerator model.system
                model.regime ∧
              model.brokenVacuumModeSuppliesLongitudinalResponseAt
                model.longitudinalModeSource model.massiveGaugeField
                  model.brokenGenerator model.system model.regime ∧
              model.scopeQualifiedAt model.system model.regime

theorem nonvacuous_gauge_mass_generation_realizes_mechanistic_explanation
    (model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime)
    (result : context.NonvacuousGaugeFieldMassGenerationAt model) :
    model.DirectMechanisticGaugeFieldMassGenerationExplanationAt := by
  rcases result with
    ⟨setup, mass, invariant, massive, residual, longitudinal, scope⟩
  rcases setup with
    ⟨valid, selected, localGauge, brokenVacuum, nonzeroOrder,
      brokenGenerator, residualGenerator, massiveAssociated,
      residualAssociated, distinctGenerators, distinctGaugeFields⟩
  apply organized_production_and_prediction_yield_mechanistic_explanation
  · refine
      ⟨model.selectedBrokenDirectionGaugeFieldComponent,
        model.selectedBrokenVacuumMassGenerationActivity,
        model.selectedBrokenResidualVacuumOrganization, ?_, ?_, ?_, ?_⟩
    · exact
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, massiveAssociated⟩
    · exact
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, longitudinal⟩
    · exact
        ⟨rfl, rfl, valid, selected, localGauge, brokenVacuum,
          nonzeroOrder, brokenGenerator, residualGenerator,
          massiveAssociated, residualAssociated, distinctGenerators,
          distinctGaugeFields⟩
    · exact
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, invariant,
          massive, residual⟩
  · exact
      ⟨rfl, rfl, mass, massive, residual, longitudinal, scope⟩

def EstablishedGaugeFieldMassGenerationAt
    (model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime) : Prop :=
  context.SelectedGaugeMassSemanticsAt model ∧
    context.NonvacuousGaugeFieldMassGenerationAt model

/--
Ordinary structural semantics for the complete selected gauge-mass route.
Satisfaction requires the exact selected model, its proof-free physical
constraint, and the complete route, while intentionally forgetting which
paper-local derivation supplied that route.
-/
def toStructuralExplanationContext
    (model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime) :
    StructuralExplanationContext
      (GaugeFieldMassGenerationModel System SymmetryGroup Generator Vacuum
        OrderParameter GaugeField Mode Mass Regime)
      (GaugeFieldMassGenerationConstraint System SymmetryGroup Generator
        Vacuum OrderParameter GaugeField Mode Mass Regime)
      (SelectiveGaugeFieldMassGenerationPhenomenon System SymmetryGroup
        Generator GaugeField Mode Mass)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedGaugeFieldMassGenerationConstraint ∧
        regime = model.regime ∧
          context.GaugeFieldMassGenerationRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedSelectiveGaugeFieldMassGenerationPhenomenon ∧
        regime = model.regime ∧
          candidate.SelectedSelectiveGaugeFieldMassGenerationPhenomenonAt

/-- Ordinary structural explanation of the selective gauge-mass pattern. -/
def DirectStructuralGaugeFieldMassGenerationExplanationAt
    (model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime) : Prop :=
  (context.toStructuralExplanationContext model)
    |>.StructurallyExplains model
      model.selectedSelectiveGaugeFieldMassGenerationPhenomenon model.regime

/-!
The source-sensitive structural projection retains one independently realized
paper derivation in addition to the ordinary physical constraint and complete
shared gauge-mass route. The explained phenomenon is exactly the selective
massive-broken/massless-residual pattern already used by the mechanistic and
ordinary structural projections.
-/
def toSourceStructuralExplanationContext
    (model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (GaugeFieldMassGenerationModel System SymmetryGroup Generator Vacuum
        OrderParameter GaugeField Mode Mass Regime)
      (GaugeFieldMassGenerationSourceConstraint System SymmetryGroup Generator
        Vacuum OrderParameter GaugeField Mode Mass Regime Derivation)
      (SelectiveGaugeFieldMassGenerationPhenomenon System SymmetryGroup
        Generator GaugeField Mode Mass)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedGaugeFieldMassGenerationSourceConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedGaugeFieldMassGenerationConstraint
                regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/-- Source-sensitive explanation by one typed paper-local derivation. -/
def SourceStructuralGaugeFieldMassGenerationExplanationAt
    (model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedSelectiveGaugeFieldMassGenerationPhenomenon model.regime

theorem established_gauge_mass_iff_selected_and_nonvacuous
    {model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime} :
    context.EstablishedGaugeFieldMassGenerationAt model ↔
      context.SelectedGaugeMassSemanticsAt model ∧
        context.NonvacuousGaugeFieldMassGenerationAt model :=
  Iff.rfl

def SharedClaimHoldsAt
    (model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime) :
    GaugeFieldMassGenerationClaim -> Prop
  | .selectedGaugeMassSemantics => context.SelectedGaugeMassSemanticsAt model
  | .selectedGaugeMassSetup => context.GaugeMassSetupAt model
  | .validRegime => model.validAt model.system model.regime
  | .selectedSystem => model.systemSelectedAt model.system model.regime
  | .localGaugeInvariance =>
      model.localGaugeInvariantAt model.symmetryGroup model.system model.regime
  | .selectedBrokenVacuum =>
      model.brokenVacuumSelectedAt
        model.vacuum model.symmetryGroup model.system model.regime
  | .nonzeroVacuumOrder =>
      model.nonzeroOrderAt
        model.vacuumOrder model.vacuum model.system model.regime
  | .brokenAndResidualGenerators =>
      model.brokenGeneratorRotatesVacuumAt
          model.brokenGenerator model.vacuum model.vacuumOrder model.system
            model.regime ∧
        model.residualGeneratorStabilizesVacuumAt
          model.residualGenerator model.vacuum model.system model.regime
  | .associatedGaugeFields =>
      model.gaugeFieldAssociatedToGeneratorAt
          model.massiveGaugeField model.brokenGenerator model.symmetryGroup
            model.system model.regime ∧
        model.gaugeFieldAssociatedToGeneratorAt
          model.residualGaugeField model.residualGenerator model.symmetryGroup
            model.system model.regime
  | .calculatedGaugeFieldMass =>
      model.massGenerationCalculatedAt
        model.generatedMass model.massiveGaugeField model.vacuumOrder
          model.system model.regime
  | .maintainedGaugeInvariance =>
      model.gaugeInvarianceMaintainedAt
        model.symmetryGroup model.massiveGaugeField model.generatedMass
          model.system model.regime
  | .massiveBrokenDirection =>
      model.brokenDirectionGaugeFieldMassiveAt
        model.massiveGaugeField model.brokenGenerator model.generatedMass
          model.system model.regime
  | .masslessResidualDirection =>
      model.residualDirectionGaugeFieldMasslessAt
        model.residualGaugeField model.residualGenerator model.system
          model.regime
  | .longitudinalModeResponse =>
      model.brokenVacuumModeSuppliesLongitudinalResponseAt
        model.longitudinalModeSource model.massiveGaugeField
          model.brokenGenerator model.system model.regime
  | .qualifiedScope =>
      model.scopeQualifiedAt model.system model.regime
  | .routeApplicable =>
      context.GaugeFieldMassGenerationRouteApplicableAt model
  | .establishedGaugeFieldMassGeneration =>
      context.EstablishedGaugeFieldMassGenerationAt model

def gaugeMassTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime) :
    GaugeFieldMassGenerationTheory Theory System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime :=
  ⟨theory, model⟩

def gaugeMassWorldAt
    {World : Type uWorld}
    (world : World)
    (model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime) :
    GaugeFieldMassGenerationWorld World System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : GaugeFieldMassGenerationInterpretation Theory World
      System SymmetryGroup Generator Vacuum OrderParameter GaugeField Mode
        Mass Regime) :
    TheoryModelContext
      (GaugeFieldMassGenerationWorld World System SymmetryGroup Generator
        Vacuum OrderParameter GaugeField Mode Mass Regime)
      (GaugeFieldMassGenerationTheory Theory System SymmetryGroup Generator
        Vacuum OrderParameter GaugeField Mode Mass Regime)
      (GaugeFieldMassGenerationModel System SymmetryGroup Generator Vacuum
        OrderParameter GaugeField Mode Mass Regime)
      GaugeFieldMassGenerationClaim Unit where
  modelOf model theoryUse :=
    theoryUse.model = model ∧
      context.SelectedGaugeMassSemanticsAt model ∧
        context.GaugeMassSetupAt model ∧
          interpretation.theoryUsesGaugeMassModel theoryUse.theory model
  represents model representedWorld _ :=
    representedWorld.model = model ∧
      context.SelectedGaugeMassSemanticsAt model ∧
        context.GaugeMassSetupAt model ∧
          interpretation.gaugeMassModelRepresentsWorld
            model representedWorld.world
  modelEntails model claim _ :=
    context.SelectedGaugeMassSemanticsAt model ∧
      context.SharedClaimHoldsAt model claim
  theoryEntails theoryUse claim _ :=
    interpretation.theoryUsesGaugeMassModel theoryUse.theory theoryUse.model ∧
      interpretation.theoryClaim theoryUse.theory theoryUse.model claim
  trueIn representedWorld claim _ :=
    interpretation.gaugeMassModelRepresentsWorld
        representedWorld.model representedWorld.world ∧
      interpretation.physicalClaim
        representedWorld.world representedWorld.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : GaugeFieldMassGenerationInterpretation Theory World
      System SymmetryGroup Generator Vacuum OrderParameter GaugeField Mode
        Mass Regime)
    (theory : Theory) (world : World)
    (model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime) : Prop :=
  let theoryUse := gaugeMassTheoryAt theory model
  let representedWorld := gaugeMassWorldAt world model
  (context.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory model theoryUse ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound model representedWorld ())

def TheoryModelGroundedGaugeFieldMassGenerationAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : GaugeFieldMassGenerationInterpretation Theory World
      System SymmetryGroup Generator Vacuum OrderParameter GaugeField Mode
        Mass Regime)
    (theory : Theory) (world : World)
    (model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime) : Prop :=
  context.EstablishedGaugeFieldMassGenerationAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_and_calculations_make_gauge_mass_route_applicable
    {model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime}
    (selected : context.SelectedGaugeMassSemanticsAt model)
    (setup : context.GaugeMassSetupAt model)
    (massCalculation : context.MassGenerationCalculationAt model)
    (brokenBridge : context.BrokenDirectionMassBridgeAt model)
    (residual : context.ResidualMasslessnessCalculationAt model)
    (scope : context.ScopeAssessmentAt model) :
    context.GaugeFieldMassGenerationRouteApplicableAt model :=
  ⟨selected, setup, massCalculation, brokenBridge, residual, scope⟩

/--
The applicable route directly exhibits the complete model-native physical
result without passing through the established endpoint.
-/
theorem applicable_route_exhibits_nonvacuous_gauge_field_mass_generation
    {model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime}
    (applicable : context.GaugeFieldMassGenerationRouteApplicableAt model) :
    context.NonvacuousGaugeFieldMassGenerationAt model := by
  rcases applicable with
    ⟨_selected, setup, massCalculation, brokenBridge, residualCalculation,
      scopeAssessment⟩
  rcases massCalculation setup with ⟨mass, invariant⟩
  rcases brokenBridge setup mass with ⟨massive, longitudinal⟩
  exact
    ⟨setup, mass, invariant, massive, residualCalculation setup,
      longitudinal, scopeAssessment setup⟩

theorem applicable_route_establishes_gauge_field_mass_generation
    {model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime}
    (applicable : context.GaugeFieldMassGenerationRouteApplicableAt model) :
    context.EstablishedGaugeFieldMassGenerationAt model := by
  exact
    ⟨applicable.1,
      context
        |>.applicable_route_exhibits_nonvacuous_gauge_field_mass_generation
          applicable⟩

/--
The raw applicable route realizes the mature mechanistic explanation without
consuming an established or nonvacuous theorem premise.
-/
theorem applicable_route_realizes_mechanistic_gauge_field_mass_generation
    {model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime}
    (applicable : context.GaugeFieldMassGenerationRouteApplicableAt model) :
    model.DirectMechanisticGaugeFieldMassGenerationExplanationAt :=
  context.nonvacuous_gauge_mass_generation_realizes_mechanistic_explanation
    model
      (context
        |>.applicable_route_exhibits_nonvacuous_gauge_field_mass_generation
          applicable)

/-- The applicable route directly exhibits its selected phenomenon. -/
theorem applicable_route_exhibits_selective_gauge_field_mass_generation
    {model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime}
    (applicable : context.GaugeFieldMassGenerationRouteApplicableAt model) :
    model.SelectedSelectiveGaugeFieldMassGenerationPhenomenonAt := by
  have result :=
    context
      |>.applicable_route_exhibits_nonvacuous_gauge_field_mass_generation
        applicable
  exact
    ⟨rfl, rfl, result.2.1, result.2.2.2.1, result.2.2.2.2.1,
      result.2.2.2.2.2.1, result.2.2.2.2.2.2⟩

/--
The raw applicable route structurally explains the selective gauge-mass
pattern without naming a paper-local derivation or consuming a terminal
result.
-/
theorem
    applicable_route_realizes_structural_gauge_field_mass_generation_explanation
    {model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime}
    (route : context.GaugeFieldMassGenerationRouteApplicableAt model) :
    context.DirectStructuralGaugeFieldMassGenerationExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model)
    model model.selectedGaugeFieldMassGenerationConstraint
    model.selectedSelectiveGaugeFieldMassGenerationPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, route⟩
  · intro candidate satisfied
    rcases satisfied with
      ⟨rfl, _selectedConstraint, _selectedRegime, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context.applicable_route_exhibits_selective_gauge_field_mass_generation
          candidateRoute⟩

/--
A realized paper derivation and the raw applicable gauge-mass route explain
the selective mass pattern without consuming an established or nonvacuous
endpoint.
-/
theorem
    source_derivation_and_applicable_route_realize_structural_gauge_field_mass_generation_explanation
    {model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : context.GaugeFieldMassGenerationRouteApplicableAt model) :
    context.SourceStructuralGaugeFieldMassGenerationExplanationAt model
      sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    model
    (model.selectedGaugeFieldMassGenerationSourceConstraint
      sourceDerivation derivationObtains)
    model.selectedSelectiveGaugeFieldMassGenerationPhenomenon model.regime
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        rfl, rfl, rfl, route⟩
  · intro candidate satisfied
    rcases satisfied with
      ⟨rfl, _selectedConstraint, _selectedRegime, _source,
        _ordinaryCandidate, _ordinaryConstraint, _ordinaryRegime,
          candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context.applicable_route_exhibits_selective_gauge_field_mass_generation
          candidateRoute⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_gauge_field_mass_generation_explanation_exposes_derivation
    {model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation : context.SourceStructuralGaugeFieldMassGenerationExplanationAt
      model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary selective
gauge-mass structural explanation.
-/
theorem
    source_structural_gauge_field_mass_generation_explanation_entails_ordinary_explanation
    {model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation : context.SourceStructuralGaugeFieldMassGenerationExplanationAt
      model sourceDerivation derivationObtains) :
    context.DirectStructuralGaugeFieldMassGenerationExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  have ordinarySatisfies := satisfied.2.2.2.2
  exact
    context
      |>.applicable_route_realizes_structural_gauge_field_mass_generation_explanation
        ordinarySatisfies.2.2.2

/-- Source-sensitive explanation entails the exact selective mass pattern. -/
theorem source_structural_gauge_field_mass_generation_explanation_entails_phenomenon
    {model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation : context.SourceStructuralGaugeFieldMassGenerationExplanationAt
      model sourceDerivation derivationObtains) :
    model.SelectedSelectiveGaugeFieldMassGenerationPhenomenonAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toSourceStructuralExplanationContext model
        sourceDerivation derivationObtains)
      model model.selectedSelectiveGaugeFieldMassGenerationPhenomenon
        model.regime explanation
  exact obtains.2.2.2

theorem established_gauge_mass_exhibits_nonvacuous_generation
    {model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime}
    (established : context.EstablishedGaugeFieldMassGenerationAt model) :
    context.NonvacuousGaugeFieldMassGenerationAt model :=
  established.2

theorem established_gauge_mass_realizes_mechanistic_explanation
    {model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime}
    (established : context.EstablishedGaugeFieldMassGenerationAt model) :
    model.DirectMechanisticGaugeFieldMassGenerationExplanationAt :=
  context.nonvacuous_gauge_mass_generation_realizes_mechanistic_explanation
    model established.2

theorem established_gauge_mass_exposes_selected_setup
    {model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime}
    (established : context.EstablishedGaugeFieldMassGenerationAt model) :
    context.SelectedGaugeMassSemanticsAt model ∧
      context.GaugeMassSetupAt model :=
  ⟨established.1, established.2.1⟩

theorem established_gauge_mass_exposes_complete_route
    {model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime}
    (established : context.EstablishedGaugeFieldMassGenerationAt model) :
    context.GaugeFieldMassGenerationRouteApplicableAt model :=
  ⟨established.1, established.2.1,
    (fun _setup => ⟨established.2.2.1, established.2.2.2.1⟩),
    (fun _setup _mass =>
      ⟨established.2.2.2.2.1, established.2.2.2.2.2.2.1⟩),
    (fun _setup => established.2.2.2.2.2.1),
    (fun _setup => established.2.2.2.2.2.2.2)⟩

theorem established_gauge_mass_exposes_mass_residual_and_longitudinal_outputs
    {model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime}
    (established : context.EstablishedGaugeFieldMassGenerationAt model) :
    model.brokenDirectionGaugeFieldMassiveAt
          model.massiveGaugeField model.brokenGenerator model.generatedMass
            model.system model.regime ∧
      model.residualDirectionGaugeFieldMasslessAt
          model.residualGaugeField model.residualGenerator model.system
            model.regime ∧
        model.brokenVacuumModeSuppliesLongitudinalResponseAt
          model.longitudinalModeSource model.massiveGaugeField
            model.brokenGenerator model.system model.regime :=
  ⟨established.2.2.2.2.1, established.2.2.2.2.2.1,
    established.2.2.2.2.2.2.1⟩

theorem established_gauge_mass_realizes_every_shared_claim
    {model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime}
    (established : context.EstablishedGaugeFieldMassGenerationAt model) :
    forall claim, context.SharedClaimHoldsAt model claim := by
  rcases established with
    ⟨selected, setup, mass, invariant, massive, residual, longitudinal, scope⟩
  rcases setup with
    ⟨valid, systemSelected, localGauge, brokenVacuum,
      nonzeroOrder, brokenGenerator, residualGenerator, massiveAssociated,
      residualAssociated, distinctGenerators, distinctGaugeFields⟩
  intro claim
  cases claim with
  | selectedGaugeMassSemantics => exact selected
  | selectedGaugeMassSetup =>
      exact
        ⟨valid, systemSelected, localGauge, brokenVacuum,
          nonzeroOrder, brokenGenerator, residualGenerator,
          massiveAssociated, residualAssociated, distinctGenerators,
          distinctGaugeFields⟩
  | validRegime => exact valid
  | selectedSystem => exact systemSelected
  | localGaugeInvariance => exact localGauge
  | selectedBrokenVacuum => exact brokenVacuum
  | nonzeroVacuumOrder => exact nonzeroOrder
  | brokenAndResidualGenerators =>
      exact ⟨brokenGenerator, residualGenerator⟩
  | associatedGaugeFields =>
      exact ⟨massiveAssociated, residualAssociated⟩
  | calculatedGaugeFieldMass => exact mass
  | maintainedGaugeInvariance => exact invariant
  | massiveBrokenDirection => exact massive
  | masslessResidualDirection => exact residual
  | longitudinalModeResponse => exact longitudinal
  | qualifiedScope => exact scope
  | routeApplicable =>
      exact
        ⟨selected,
          ⟨valid, systemSelected, localGauge, brokenVacuum,
            nonzeroOrder, brokenGenerator, residualGenerator,
            massiveAssociated, residualAssociated, distinctGenerators,
            distinctGaugeFields⟩,
          (fun _setup => ⟨mass, invariant⟩),
          (fun _setup _mass => ⟨massive, longitudinal⟩),
          (fun _setup => residual),
          (fun _setup => scope)⟩
  | establishedGaugeFieldMassGeneration =>
      exact
        ⟨selected,
          ⟨⟨valid, systemSelected, localGauge, brokenVacuum,
              nonzeroOrder, brokenGenerator, residualGenerator,
              massiveAssociated, residualAssociated, distinctGenerators,
              distinctGaugeFields⟩,
            mass, invariant, massive, residual, longitudinal, scope⟩⟩

theorem established_gauge_mass_integrates_with_spontaneous_breaking
    {model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime}
    (established : context.EstablishedGaugeFieldMassGenerationAt model)
    (breaking : BreakingContext Generator Vacuum Regime Mode)
    (continuous : breaking.continuousSymmetry model.brokenGenerator)
    (exactLaw : breaking.exactLawSymmetry model.brokenGenerator)
    (vacuumInRegime : breaking.stateInPhase model.vacuum model.regime)
    (rotationRealizesAction :
      model.brokenGeneratorRotatesVacuumAt
          model.brokenGenerator model.vacuum model.vacuumOrder model.system
            model.regime ->
        ∃ transformedVacuum,
          breaking.stateInPhase transformedVacuum model.regime ∧
            breaking.symmetryActs
                model.brokenGenerator model.vacuum transformedVacuum ∧
              transformedVacuum ≠ model.vacuum)
    (goldstoneBridge : breaking.GoldstoneBridge) :
    context.SharedClaimHoldsAt model .massiveBrokenDirection ∧
      context.SharedClaimHoldsAt model .longitudinalModeResponse ∧
        breaking.SpontaneouslyBrokenIn
            model.brokenGenerator model.regime ∧
          breaking.HasGoldstoneMode model.brokenGenerator model.regime := by
  have generatorClaims :=
    context.established_gauge_mass_realizes_every_shared_claim
      established .brokenAndResidualGenerators
  rcases rotationRealizesAction generatorClaims.1 with
    ⟨transformedVacuum, transformedInRegime, acts, distinct⟩
  have broken :
      breaking.SpontaneouslyBrokenIn
        model.brokenGenerator model.regime :=
    ⟨continuous, exactLaw, model.vacuum, transformedVacuum,
      vacuumInRegime, transformedInRegime, acts, distinct⟩
  have goldstone :=
    broken_continuous_symmetry_has_gapless_mode_through_bridge
      breaking model.brokenGenerator model.regime broken goldstoneBridge
  exact
    ⟨context.established_gauge_mass_realizes_every_shared_claim
        established .massiveBrokenDirection,
      context.established_gauge_mass_realizes_every_shared_claim
        established .longitudinalModeResponse,
      broken, goldstone⟩

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : GaugeFieldMassGenerationInterpretation Theory World
      System SymmetryGroup Generator Vacuum OrderParameter GaugeField Mode
        Mass Regime)
    {theory : Theory} {world : World}
    {model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime}
    (selected : context.SelectedGaugeMassSemanticsAt model)
    (setup : context.GaugeMassSetupAt model)
    (theoryUse : interpretation.theoryUsesGaugeMassModel theory model)
    (worldRepresentation :
      interpretation.gaugeMassModelRepresentsWorld model world)
    (theoryTransfer :
      forall claim,
        context.SharedClaimHoldsAt model claim ->
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      forall claim,
        context.SharedClaimHoldsAt model claim ->
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (gaugeMassTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (gaugeMassWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selected, setup, theoryUse⟩
    · intro claim modelClaim
      exact ⟨theoryUse, theoryTransfer claim modelClaim.2⟩
  · constructor
    · exact ⟨rfl, selected, setup, worldRepresentation⟩
    · intro claim modelClaim
      exact ⟨worldRepresentation, worldTransfer claim modelClaim.2⟩

theorem theory_model_grounding_exposes_selected_setup
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation : GaugeFieldMassGenerationInterpretation Theory World
      System SymmetryGroup Generator Vacuum OrderParameter GaugeField Mode
        Mass Regime}
    {theory : Theory} {world : World}
    {model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedGaugeMassSemanticsAt model ∧
      context.GaugeMassSetupAt model :=
  ⟨grounding.1.1.2.1, grounding.1.1.2.2.1⟩

theorem established_gauge_mass_and_grounding_establish_grounded_result
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : GaugeFieldMassGenerationInterpretation Theory World
      System SymmetryGroup Generator Vacuum OrderParameter GaugeField Mode
        Mass Regime)
    {theory : Theory} {world : World}
    {model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime}
    (established : context.EstablishedGaugeFieldMassGenerationAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedGaugeFieldMassGenerationAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_gauge_mass_exposes_complete_technical_route
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation : GaugeFieldMassGenerationInterpretation Theory World
      System SymmetryGroup Generator Vacuum OrderParameter GaugeField Mode
        Mass Regime}
    {theory : Theory} {world : World}
    {model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime}
    (grounded :
      context.TheoryModelGroundedGaugeFieldMassGenerationAt
        interpretation theory world model) :
    context.GaugeFieldMassGenerationRouteApplicableAt model :=
  context.established_gauge_mass_exposes_complete_route grounded.1

theorem grounded_gauge_mass_exposes_theory_and_world_bridges
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation : GaugeFieldMassGenerationInterpretation Theory World
      System SymmetryGroup Generator Vacuum OrderParameter GaugeField Mode
        Mass Regime}
    {theory : Theory} {world : World}
    {model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime}
    (grounded :
      context.TheoryModelGroundedGaugeFieldMassGenerationAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_gauge_mass_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : GaugeFieldMassGenerationInterpretation Theory World
      System SymmetryGroup Generator Vacuum OrderParameter GaugeField Mode
        Mass Regime)
    {theory : Theory} {world : World}
    {model : GaugeFieldMassGenerationModel System SymmetryGroup Generator
      Vacuum OrderParameter GaugeField Mode Mass Regime}
    (grounded :
      context.TheoryModelGroundedGaugeFieldMassGenerationAt
        interpretation theory world model) :
    forall claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (gaugeMassTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (gaugeMassWorldAt world model) claim () := by
  intro claim
  have modelClaim :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨grounded.1.1,
      context.established_gauge_mass_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨grounded.2.1.2 claim modelClaim,
      grounded.2.2.2 claim modelClaim⟩

namespace Countermodels

def brokenVacuumWithoutMassContext :
    GaugeFieldMassGenerationContext Bool Bool Bool Bool Bool Bool Bool Bool
      Bool where
  selectedSystem := false
  selectedSymmetryGroup := false
  selectedBrokenGenerator := false
  selectedResidualGenerator := true
  selectedVacuum := false
  selectedVacuumOrder := true
  selectedMassiveGaugeField := false
  selectedResidualGaugeField := true
  selectedLongitudinalModeSource := false
  selectedGeneratedMass := true
  selectedRegime := false
  validAt := fun _ _ => True
  systemSelectedAt := fun _ _ => True
  localGaugeInvariantAt := fun _ _ _ => True
  brokenVacuumSelectedAt := fun _ _ _ _ => True
  nonzeroOrderAt := fun _ _ _ _ => True
  brokenGeneratorRotatesVacuumAt := fun _ _ _ _ _ => True
  residualGeneratorStabilizesVacuumAt := fun _ _ _ _ => True
  gaugeFieldAssociatedToGeneratorAt := fun _ _ _ _ _ => True
  massGenerationCalculatedAt := fun _ _ _ _ _ => False
  gaugeInvarianceMaintainedAt := fun _ _ _ _ _ => False
  brokenDirectionGaugeFieldMassiveAt := fun _ _ _ _ _ => False
  residualDirectionGaugeFieldMasslessAt := fun _ _ _ _ => True
  brokenVacuumModeSuppliesLongitudinalResponseAt :=
    fun _ _ _ _ _ => False
  scopeQualifiedAt := fun _ _ => True

def brokenVacuumWithoutMassModel :=
  brokenVacuumWithoutMassContext.selectedModel

theorem broken_vacuum_does_not_supply_a_mass_calculation :
    brokenVacuumWithoutMassContext.GaugeMassSetupAt
        brokenVacuumWithoutMassModel ∧
      ¬brokenVacuumWithoutMassContext.MassGenerationCalculationAt
        brokenVacuumWithoutMassModel := by
  simp [brokenVacuumWithoutMassModel, brokenVacuumWithoutMassContext,
    GaugeMassSetupAt, MassGenerationCalculationAt, selectedModel, modelAt]

def massiveBrokenWithoutResidualContext :
    GaugeFieldMassGenerationContext Unit Unit Unit Unit Unit Unit Unit Unit
      Unit where
  selectedSystem := ()
  selectedSymmetryGroup := ()
  selectedBrokenGenerator := ()
  selectedResidualGenerator := ()
  selectedVacuum := ()
  selectedVacuumOrder := ()
  selectedMassiveGaugeField := ()
  selectedResidualGaugeField := ()
  selectedLongitudinalModeSource := ()
  selectedGeneratedMass := ()
  selectedRegime := ()
  validAt := fun _ _ => True
  systemSelectedAt := fun _ _ => True
  localGaugeInvariantAt := fun _ _ _ => True
  brokenVacuumSelectedAt := fun _ _ _ _ => True
  nonzeroOrderAt := fun _ _ _ _ => True
  brokenGeneratorRotatesVacuumAt := fun _ _ _ _ _ => True
  residualGeneratorStabilizesVacuumAt := fun _ _ _ _ => True
  gaugeFieldAssociatedToGeneratorAt := fun _ _ _ _ _ => True
  massGenerationCalculatedAt := fun _ _ _ _ _ => True
  gaugeInvarianceMaintainedAt := fun _ _ _ _ _ => True
  brokenDirectionGaugeFieldMassiveAt := fun _ _ _ _ _ => True
  residualDirectionGaugeFieldMasslessAt := fun _ _ _ _ => False
  brokenVacuumModeSuppliesLongitudinalResponseAt := fun _ _ _ _ _ => True
  scopeQualifiedAt := fun _ _ => True

def massiveBrokenWithoutResidualModel :=
  massiveBrokenWithoutResidualContext.selectedModel

theorem a_massive_broken_direction_does_not_make_residual_fields_massive :
    massiveBrokenWithoutResidualModel.brokenDirectionGaugeFieldMassiveAt
        () () () () () ∧
      ¬(massiveBrokenWithoutResidualModel
        |>.residualDirectionGaugeFieldMasslessAt () () () ()) :=
  ⟨trivial, id⟩

def massWithoutLongitudinalContext :
    GaugeFieldMassGenerationContext Unit Unit Unit Unit Unit Unit Unit Unit
      Unit :=
  { massiveBrokenWithoutResidualContext with
    residualDirectionGaugeFieldMasslessAt := fun _ _ _ _ => True
    brokenVacuumModeSuppliesLongitudinalResponseAt :=
      fun _ _ _ _ _ => False }

def massWithoutLongitudinalModel :=
  massWithoutLongitudinalContext.selectedModel

theorem a_mass_output_does_not_supply_the_longitudinal_mode_bridge :
    massWithoutLongitudinalModel.massGenerationCalculatedAt () () () () () ∧
      ¬(massWithoutLongitudinalModel
        |>.brokenVacuumModeSuppliesLongitudinalResponseAt () () () () ()) :=
  ⟨trivial, id⟩

def completedContext :
    GaugeFieldMassGenerationContext Bool Bool Bool Bool Bool Bool Bool Bool
      Bool where
  selectedSystem := false
  selectedSymmetryGroup := false
  selectedBrokenGenerator := false
  selectedResidualGenerator := true
  selectedVacuum := false
  selectedVacuumOrder := true
  selectedMassiveGaugeField := false
  selectedResidualGaugeField := true
  selectedLongitudinalModeSource := false
  selectedGeneratedMass := true
  selectedRegime := false
  validAt := fun _ _ => True
  systemSelectedAt := fun _ _ => True
  localGaugeInvariantAt := fun _ _ _ => True
  brokenVacuumSelectedAt := fun _ _ _ _ => True
  nonzeroOrderAt := fun _ _ _ _ => True
  brokenGeneratorRotatesVacuumAt := fun _ _ _ _ _ => True
  residualGeneratorStabilizesVacuumAt := fun _ _ _ _ => True
  gaugeFieldAssociatedToGeneratorAt := fun _ _ _ _ _ => True
  massGenerationCalculatedAt := fun _ _ _ _ _ => True
  gaugeInvarianceMaintainedAt := fun _ _ _ _ _ => True
  brokenDirectionGaugeFieldMassiveAt := fun _ _ _ _ _ => True
  residualDirectionGaugeFieldMasslessAt := fun _ _ _ _ => True
  brokenVacuumModeSuppliesLongitudinalResponseAt := fun _ _ _ _ _ => True
  scopeQualifiedAt := fun _ _ => True

def completedModel :=
  completedContext.selectedModel

def completedRoute :
    completedContext.GaugeFieldMassGenerationRouteApplicableAt
      completedModel :=
  ⟨rfl,
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, Bool.false_ne_true, Bool.false_ne_true⟩,
    fun _ => ⟨trivial, trivial⟩,
    fun _ _ => ⟨trivial, trivial⟩,
    fun _ => trivial,
    fun _ => trivial⟩

def completedResult :
    completedContext.EstablishedGaugeFieldMassGenerationAt completedModel := by
  exact
    completedContext.applicable_route_establishes_gauge_field_mass_generation
      completedRoute

/--
A complete shared gauge-mass route, its ordinary structural explanation, and
its selective mass pattern do not manufacture a paper-local derivation. The
lowest-order polarization and linearized classical field-equation routes
therefore remain source-distinct.
-/
theorem
    completed_gauge_mass_route_without_source_derivation_has_no_source_structural_explanation :
    completedContext.EstablishedGaugeFieldMassGenerationAt completedModel ∧
      completedContext.GaugeFieldMassGenerationRouteApplicableAt
          completedModel ∧
        ((completedContext.toSourceStructuralExplanationContext
            completedModel () (fun _ : Unit => False))
          |>.phenomenonObtains completedModel
            completedModel.selectedSelectiveGaugeFieldMassGenerationPhenomenon
              completedModel.regime) ∧
          completedContext.DirectStructuralGaugeFieldMassGenerationExplanationAt
              completedModel ∧
            ¬(completedContext.SourceStructuralGaugeFieldMassGenerationExplanationAt
              completedModel () (fun _ : Unit => False)) := by
  have phenomenon :
      (completedContext.toSourceStructuralExplanationContext
          completedModel () (fun _ : Unit => False))
        |>.phenomenonObtains completedModel
          completedModel.selectedSelectiveGaugeFieldMassGenerationPhenomenon
            completedModel.regime :=
    ⟨rfl, rfl, rfl,
      completedContext
        |>.applicable_route_exhibits_selective_gauge_field_mass_generation
          completedRoute⟩
  have ordinaryExplanation :
      completedContext.DirectStructuralGaugeFieldMassGenerationExplanationAt
        completedModel :=
    completedContext
      |>.applicable_route_realizes_structural_gauge_field_mass_generation_explanation
        completedRoute
  refine
    ⟨completedResult, completedRoute, phenomenon, ordinaryExplanation, ?_⟩
  intro explanation
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

def allClaimsDeclaredTrue :
    GaugeFieldMassGenerationInterpretation Unit Unit Bool Bool Bool Bool Bool
      Bool Bool Bool Bool where
  theoryUsesGaugeMassModel := fun _ _ => True
  gaugeMassModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def rejectingInterpretation :
    GaugeFieldMassGenerationInterpretation Unit Unit Bool Bool Bool Bool Bool
      Bool Bool Bool Bool where
  theoryUsesGaugeMassModel := fun _ _ => False
  gaugeMassModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => False
  physicalClaim := fun _ _ _ => False

theorem completed_technical_route_does_not_supply_grounding :
    completedContext.EstablishedGaugeFieldMassGenerationAt completedModel ∧
      ¬completedContext.TheoryModelGroundingAt
        rejectingInterpretation () () completedModel := by
  constructor
  · exact completedResult
  · intro grounding
    exact grounding.1.1.2.2.2

def groundingWithoutRouteContext :
    GaugeFieldMassGenerationContext Bool Bool Bool Bool Bool Bool Bool Bool
      Bool :=
  { completedContext with
    massGenerationCalculatedAt := fun _ _ _ _ _ => False }

def groundingWithoutRouteModel :=
  groundingWithoutRouteContext.selectedModel

def groundingWithoutTechnicalRoute :
    groundingWithoutRouteContext.TheoryModelGroundingAt
      allClaimsDeclaredTrue () () groundingWithoutRouteModel := by
  apply groundingWithoutRouteContext.theory_model_inputs_establish_grounding
  · rfl
  · simp [GaugeMassSetupAt, groundingWithoutRouteModel,
      groundingWithoutRouteContext, completedContext, selectedModel, modelAt]
  · trivial
  · trivial
  · intro _ _
    trivial
  · intro _ _
    trivial

theorem theory_model_grounding_does_not_supply_the_technical_route :
    groundingWithoutRouteContext.TheoryModelGroundingAt
        allClaimsDeclaredTrue () () groundingWithoutRouteModel ∧
      ¬(groundingWithoutRouteContext
        |>.GaugeFieldMassGenerationRouteApplicableAt
          groundingWithoutRouteModel) := by
  constructor
  · exact groundingWithoutTechnicalRoute
  · intro route
    exact (route.2.2.1 route.2.1).1

theorem theory_and_world_claims_do_not_reconstruct_the_technical_route :
    (forall claim,
      allClaimsDeclaredTrue.theoryClaim
          () groundingWithoutRouteModel claim ∧
        allClaimsDeclaredTrue.physicalClaim
          () groundingWithoutRouteModel claim) ∧
      ¬(groundingWithoutRouteContext
        |>.GaugeFieldMassGenerationRouteApplicableAt
          groundingWithoutRouteModel) := by
  constructor
  · intro _
    exact ⟨trivial, trivial⟩
  · exact theory_model_grounding_does_not_supply_the_technical_route.2

def outputsWithoutGaugeSetupContext :
    GaugeFieldMassGenerationContext Bool Bool Bool Bool Bool Bool Bool Bool
      Bool where
  selectedSystem := false
  selectedSymmetryGroup := false
  selectedBrokenGenerator := false
  selectedResidualGenerator := true
  selectedVacuum := false
  selectedVacuumOrder := true
  selectedMassiveGaugeField := false
  selectedResidualGaugeField := true
  selectedLongitudinalModeSource := false
  selectedGeneratedMass := true
  selectedRegime := false
  validAt := fun _ _ => False
  systemSelectedAt := fun _ _ => True
  localGaugeInvariantAt := fun _ _ _ => True
  brokenVacuumSelectedAt := fun _ _ _ _ => True
  nonzeroOrderAt := fun _ _ _ _ => True
  brokenGeneratorRotatesVacuumAt := fun _ _ _ _ _ => True
  residualGeneratorStabilizesVacuumAt := fun _ _ _ _ => True
  gaugeFieldAssociatedToGeneratorAt := fun _ _ _ _ _ => True
  massGenerationCalculatedAt := fun _ _ _ _ _ => True
  gaugeInvarianceMaintainedAt := fun _ _ _ _ _ => True
  brokenDirectionGaugeFieldMassiveAt := fun _ _ _ _ _ => True
  residualDirectionGaugeFieldMasslessAt := fun _ _ _ _ => True
  brokenVacuumModeSuppliesLongitudinalResponseAt :=
    fun _ _ _ _ _ => True
  scopeQualifiedAt := fun _ _ => True

def outputsWithoutGaugeSetupModel :=
  outputsWithoutGaugeSetupContext.selectedModel

theorem absent_broken_vacuum_setup_cannot_supply_theory_model_grounding :
    ¬outputsWithoutGaugeSetupContext.TheoryModelGroundingAt
      allClaimsDeclaredTrue () () outputsWithoutGaugeSetupModel := by
  intro grounding
  exact
    (outputsWithoutGaugeSetupContext
      |>.theory_model_grounding_exposes_selected_setup grounding).2.1

/--
The calculation and interpretation contracts are implication-valued. They can
all hold with no valid broken-vacuum setup, but the direct endpoint rejects
that vacuous case even when its selected directions and gauge fields differ.
-/
theorem
    implication_valued_gauge_mass_contracts_without_setup_are_not_directly_nonvacuous :
    outputsWithoutGaugeSetupContext.MassGenerationCalculationAt
        outputsWithoutGaugeSetupModel ∧
      outputsWithoutGaugeSetupContext.BrokenDirectionMassBridgeAt
          outputsWithoutGaugeSetupModel ∧
        outputsWithoutGaugeSetupContext.ResidualMasslessnessCalculationAt
            outputsWithoutGaugeSetupModel ∧
          outputsWithoutGaugeSetupContext.ScopeAssessmentAt
              outputsWithoutGaugeSetupModel ∧
            ¬(outputsWithoutGaugeSetupContext
              |>.NonvacuousGaugeFieldMassGenerationAt
                outputsWithoutGaugeSetupModel) := by
  simp [outputsWithoutGaugeSetupModel, outputsWithoutGaugeSetupContext,
    NonvacuousGaugeFieldMassGenerationAt, GaugeMassSetupAt,
    MassGenerationCalculationAt, BrokenDirectionMassBridgeAt,
    ResidualMasslessnessCalculationAt, ScopeAssessmentAt, selectedModel,
    modelAt]

/-!
All selected mass, residual, longitudinal, and scope outputs can hold while
the declared system is invalid. Even the component, activity, production, and
prediction relations then remain true, but there is no organized broken
vacuum and hence no mechanistic explanation.
-/
theorem
    gauge_mass_outputs_without_broken_vacuum_organization_do_not_realize_mechanistic_explanation :
    let model := outputsWithoutGaugeSetupModel
    let mechanism := model.toMechanisticExplanationContext
    mechanism.componentIn model.selectedBrokenDirectionGaugeFieldComponent
        model.selectedBrokenResidualVacuumOrganization model.regime ∧
      mechanism.activityOf
          model.selectedBrokenVacuumMassGenerationActivity
            model.selectedBrokenDirectionGaugeFieldComponent model.regime ∧
        mechanism.organizationProduces
            model.selectedBrokenResidualVacuumOrganization
              model.selectedSelectiveGaugeFieldMassGenerationPhenomenon
                model.regime ∧
          mechanism.predictsPhenomenon
              model.selectedSelectiveGaugeFieldMassGenerationPhenomenon
                model.regime ∧
            ¬model.DirectMechanisticGaugeFieldMassGenerationExplanationAt := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  · exact
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial,
        trivial, trivial⟩
  · exact
      ⟨rfl, rfl, trivial, trivial, trivial, trivial, trivial⟩
  · intro explanation
    rcases explanation.1 with
      ⟨_component, _activity, organization, _componentIn, _activityOf,
        organized, _produces⟩
    have invalid :
        outputsWithoutGaugeSetupModel.validAt
          outputsWithoutGaugeSetupModel.system
            outputsWithoutGaugeSetupModel.regime := by
      simpa [organized.1,
        GaugeFieldMassGenerationModel.selectedBrokenResidualVacuumOrganization]
        using organized.2.2.1
    simp [outputsWithoutGaugeSetupModel, outputsWithoutGaugeSetupContext,
      selectedModel, modelAt] at invalid

namespace ModelSensitivity

def sensitivityContext :
    GaugeFieldMassGenerationContext Bool Bool Bool Bool Bool Bool Bool Bool
      Bool where
  selectedSystem := false
  selectedSymmetryGroup := false
  selectedBrokenGenerator := false
  selectedResidualGenerator := true
  selectedVacuum := false
  selectedVacuumOrder := true
  selectedMassiveGaugeField := false
  selectedResidualGaugeField := true
  selectedLongitudinalModeSource := false
  selectedGeneratedMass := true
  selectedRegime := false
  validAt := fun system regime => system = false ∧ regime = false
  systemSelectedAt := fun system regime => system = false ∧ regime = false
  localGaugeInvariantAt := fun group system regime =>
    group = false ∧ system = false ∧ regime = false
  brokenVacuumSelectedAt := fun vacuum group system regime =>
    vacuum = false ∧ group = false ∧ system = false ∧ regime = false
  nonzeroOrderAt := fun order vacuum system regime =>
    order = true ∧ vacuum = false ∧ system = false ∧ regime = false
  brokenGeneratorRotatesVacuumAt := fun generator vacuum order system regime =>
    generator = false ∧ vacuum = false ∧ order = true ∧
      system = false ∧ regime = false
  residualGeneratorStabilizesVacuumAt := fun generator vacuum system regime =>
    generator = true ∧ vacuum = false ∧ system = false ∧ regime = false
  gaugeFieldAssociatedToGeneratorAt := fun field generator group system regime =>
    ((field = false ∧ generator = false) ∨
      (field = true ∧ generator = true)) ∧
        group = false ∧ system = false ∧ regime = false
  massGenerationCalculatedAt := fun mass field order system regime =>
    mass = true ∧ field = false ∧ order = true ∧
      system = false ∧ regime = false
  gaugeInvarianceMaintainedAt := fun group field mass system regime =>
    group = false ∧ field = false ∧ mass = true ∧
      system = false ∧ regime = false
  brokenDirectionGaugeFieldMassiveAt := fun field generator mass system regime =>
    field = false ∧ generator = false ∧ mass = true ∧
      system = false ∧ regime = false
  residualDirectionGaugeFieldMasslessAt := fun field generator system regime =>
    field = true ∧ generator = true ∧ system = false ∧ regime = false
  brokenVacuumModeSuppliesLongitudinalResponseAt :=
    fun mode field generator system regime =>
      mode = false ∧ field = false ∧ generator = false ∧
        system = false ∧ regime = false
  scopeQualifiedAt := fun system regime => system = false ∧ regime = false

def sensitivityModel := sensitivityContext.selectedModel

def changedSystemModel := { sensitivityModel with system := true }
def changedGroupModel := { sensitivityModel with symmetryGroup := true }
def changedBrokenGeneratorModel :=
  { sensitivityModel with brokenGenerator := true }
def changedResidualGeneratorModel :=
  { sensitivityModel with residualGenerator := false }
def changedVacuumModel := { sensitivityModel with vacuum := true }
def changedOrderModel := { sensitivityModel with vacuumOrder := false }
def changedMassiveGaugeFieldModel :=
  { sensitivityModel with massiveGaugeField := true }
def changedResidualGaugeFieldModel :=
  { sensitivityModel with residualGaugeField := false }
def changedModeSourceModel :=
  { sensitivityModel with longitudinalModeSource := true }
def changedMassModel := { sensitivityModel with generatedMass := false }
def changedRegimeModel := { sensitivityModel with regime := true }

theorem selected_semantics_model_has_nonvacuous_gauge_mass_generation :
    sensitivityContext.NonvacuousGaugeFieldMassGenerationAt
      sensitivityModel := by
  simp [NonvacuousGaugeFieldMassGenerationAt,
    GaugeMassSetupAt,
    sensitivityModel, sensitivityContext, selectedModel, modelAt]

theorem all_eleven_selected_indices_are_observable :
    sensitivityContext.SelectedGaugeMassSemanticsAt sensitivityModel ∧
      (¬sensitivityContext.SelectedGaugeMassSemanticsAt changedSystemModel) ∧
      (¬sensitivityContext.SelectedGaugeMassSemanticsAt changedGroupModel) ∧
      (¬sensitivityContext.SelectedGaugeMassSemanticsAt
        changedBrokenGeneratorModel) ∧
      (¬sensitivityContext.SelectedGaugeMassSemanticsAt
        changedResidualGeneratorModel) ∧
      (¬sensitivityContext.SelectedGaugeMassSemanticsAt changedVacuumModel) ∧
      (¬sensitivityContext.SelectedGaugeMassSemanticsAt changedOrderModel) ∧
      (¬sensitivityContext.SelectedGaugeMassSemanticsAt
        changedMassiveGaugeFieldModel) ∧
      (¬sensitivityContext.SelectedGaugeMassSemanticsAt
        changedResidualGaugeFieldModel) ∧
      (¬sensitivityContext.SelectedGaugeMassSemanticsAt changedModeSourceModel) ∧
      (¬sensitivityContext.SelectedGaugeMassSemanticsAt changedMassModel) ∧
      ¬sensitivityContext.SelectedGaugeMassSemanticsAt changedRegimeModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    exact Bool.noConfusion (congrArg (fun model => model.system) selected)
  · intro selected
    exact Bool.noConfusion
      (congrArg (fun model => model.symmetryGroup) selected)
  · intro selected
    exact Bool.noConfusion
      (congrArg (fun model => model.brokenGenerator) selected)
  · intro selected
    exact Bool.noConfusion
      (congrArg (fun model => model.residualGenerator) selected)
  · intro selected
    exact Bool.noConfusion (congrArg (fun model => model.vacuum) selected)
  · intro selected
    exact Bool.noConfusion
      (congrArg (fun model => model.vacuumOrder) selected)
  · intro selected
    exact Bool.noConfusion
      (congrArg (fun model => model.massiveGaugeField) selected)
  · intro selected
    exact Bool.noConfusion
      (congrArg (fun model => model.residualGaugeField) selected)
  · intro selected
    exact Bool.noConfusion
      (congrArg (fun model => model.longitudinalModeSource) selected)
  · intro selected
    exact Bool.noConfusion
      (congrArg (fun model => model.generatedMass) selected)
  · intro selected
    exact Bool.noConfusion (congrArg (fun model => model.regime) selected)

/--
Every selected physical value occurs in a route-used predicate independently
of exact-model equality.
-/
theorem selected_gauge_mass_data_are_semantically_active :
    (sensitivityModel.validAt
        sensitivityModel.system sensitivityModel.regime ∧
      ¬changedSystemModel.validAt
        changedSystemModel.system changedSystemModel.regime) ∧
    (sensitivityModel.localGaugeInvariantAt
        sensitivityModel.symmetryGroup sensitivityModel.system
          sensitivityModel.regime ∧
      ¬changedGroupModel.localGaugeInvariantAt
        changedGroupModel.symmetryGroup changedGroupModel.system
          changedGroupModel.regime) ∧
    (sensitivityModel.brokenGeneratorRotatesVacuumAt
        sensitivityModel.brokenGenerator sensitivityModel.vacuum
          sensitivityModel.vacuumOrder sensitivityModel.system
            sensitivityModel.regime ∧
      ¬changedBrokenGeneratorModel.brokenGeneratorRotatesVacuumAt
        changedBrokenGeneratorModel.brokenGenerator
          changedBrokenGeneratorModel.vacuum
            changedBrokenGeneratorModel.vacuumOrder
              changedBrokenGeneratorModel.system
                changedBrokenGeneratorModel.regime) ∧
    (sensitivityModel.residualGeneratorStabilizesVacuumAt
        sensitivityModel.residualGenerator sensitivityModel.vacuum
          sensitivityModel.system sensitivityModel.regime ∧
      ¬changedResidualGeneratorModel.residualGeneratorStabilizesVacuumAt
        changedResidualGeneratorModel.residualGenerator
          changedResidualGeneratorModel.vacuum
            changedResidualGeneratorModel.system
              changedResidualGeneratorModel.regime) ∧
    (sensitivityModel.brokenVacuumSelectedAt
        sensitivityModel.vacuum sensitivityModel.symmetryGroup
          sensitivityModel.system sensitivityModel.regime ∧
      ¬changedVacuumModel.brokenVacuumSelectedAt
        changedVacuumModel.vacuum changedVacuumModel.symmetryGroup
          changedVacuumModel.system changedVacuumModel.regime) ∧
    (sensitivityModel.nonzeroOrderAt
        sensitivityModel.vacuumOrder sensitivityModel.vacuum
          sensitivityModel.system sensitivityModel.regime ∧
      ¬changedOrderModel.nonzeroOrderAt
        changedOrderModel.vacuumOrder changedOrderModel.vacuum
          changedOrderModel.system changedOrderModel.regime) ∧
    (sensitivityModel.gaugeFieldAssociatedToGeneratorAt
        sensitivityModel.massiveGaugeField sensitivityModel.brokenGenerator
          sensitivityModel.symmetryGroup sensitivityModel.system
            sensitivityModel.regime ∧
      ¬changedMassiveGaugeFieldModel.gaugeFieldAssociatedToGeneratorAt
        changedMassiveGaugeFieldModel.massiveGaugeField
          changedMassiveGaugeFieldModel.brokenGenerator
            changedMassiveGaugeFieldModel.symmetryGroup
              changedMassiveGaugeFieldModel.system
                changedMassiveGaugeFieldModel.regime) ∧
    (sensitivityModel.gaugeFieldAssociatedToGeneratorAt
        sensitivityModel.residualGaugeField sensitivityModel.residualGenerator
          sensitivityModel.symmetryGroup sensitivityModel.system
            sensitivityModel.regime ∧
      ¬changedResidualGaugeFieldModel.gaugeFieldAssociatedToGeneratorAt
        changedResidualGaugeFieldModel.residualGaugeField
          changedResidualGaugeFieldModel.residualGenerator
            changedResidualGaugeFieldModel.symmetryGroup
              changedResidualGaugeFieldModel.system
                changedResidualGaugeFieldModel.regime) ∧
    (sensitivityModel.brokenVacuumModeSuppliesLongitudinalResponseAt
        sensitivityModel.longitudinalModeSource
          sensitivityModel.massiveGaugeField sensitivityModel.brokenGenerator
            sensitivityModel.system sensitivityModel.regime ∧
      ¬changedModeSourceModel.brokenVacuumModeSuppliesLongitudinalResponseAt
        changedModeSourceModel.longitudinalModeSource
          changedModeSourceModel.massiveGaugeField
            changedModeSourceModel.brokenGenerator
              changedModeSourceModel.system changedModeSourceModel.regime) ∧
    (sensitivityModel.massGenerationCalculatedAt
        sensitivityModel.generatedMass sensitivityModel.massiveGaugeField
          sensitivityModel.vacuumOrder sensitivityModel.system
            sensitivityModel.regime ∧
      ¬changedMassModel.massGenerationCalculatedAt
        changedMassModel.generatedMass changedMassModel.massiveGaugeField
          changedMassModel.vacuumOrder changedMassModel.system
            changedMassModel.regime) ∧
    (sensitivityModel.scopeQualifiedAt
        sensitivityModel.system sensitivityModel.regime ∧
      ¬changedRegimeModel.scopeQualifiedAt
        changedRegimeModel.system changedRegimeModel.regime) := by
  simp [changedSystemModel, changedGroupModel, changedBrokenGeneratorModel,
    changedResidualGeneratorModel, changedVacuumModel, changedOrderModel,
    changedMassiveGaugeFieldModel, changedResidualGaugeFieldModel,
    changedModeSourceModel, changedMassModel, changedRegimeModel,
    sensitivityModel, sensitivityContext, selectedModel, modelAt]

def changedValidityModel :=
  { sensitivityModel with validAt := fun _ _ => False }
def changedSystemSelectionModel :=
  { sensitivityModel with systemSelectedAt := fun _ _ => False }
def changedLocalGaugeModel :=
  { sensitivityModel with localGaugeInvariantAt := fun _ _ _ => False }
def changedBrokenVacuumModel :=
  { sensitivityModel with brokenVacuumSelectedAt := fun _ _ _ _ => False }
def changedNonzeroOrderModel :=
  { sensitivityModel with nonzeroOrderAt := fun _ _ _ _ => False }
def changedBrokenGeneratorRelationModel :=
  { sensitivityModel with brokenGeneratorRotatesVacuumAt :=
      fun _ _ _ _ _ => False }
def changedResidualGeneratorRelationModel :=
  { sensitivityModel with residualGeneratorStabilizesVacuumAt :=
      fun _ _ _ _ => False }
def changedAssociationModel :=
  { sensitivityModel with gaugeFieldAssociatedToGeneratorAt :=
      fun _ _ _ _ _ => False }
def changedMassCalculationModel :=
  { sensitivityModel with massGenerationCalculatedAt :=
      fun _ _ _ _ _ => False }
def changedGaugeInvarianceModel :=
  { sensitivityModel with gaugeInvarianceMaintainedAt :=
      fun _ _ _ _ _ => False }
def changedBrokenMassModel :=
  { sensitivityModel with brokenDirectionGaugeFieldMassiveAt :=
      fun _ _ _ _ _ => False }
def changedResidualMasslessnessModel :=
  { sensitivityModel with residualDirectionGaugeFieldMasslessAt :=
      fun _ _ _ _ => False }
def changedLongitudinalBridgeModel :=
  { sensitivityModel with
      brokenVacuumModeSuppliesLongitudinalResponseAt :=
        fun _ _ _ _ _ => False }
def changedScopeModel :=
  { sensitivityModel with scopeQualifiedAt := fun _ _ => False }

inductive DirectSelectedGaugeMassIndex where
  | system
  | symmetryGroup
  | brokenGenerator
  | residualGenerator
  | vacuum
  | vacuumOrder
  | massiveGaugeField
  | residualGaugeField
  | longitudinalModeSource
  | generatedMass
  | regime
deriving DecidableEq, Repr

def mutateSelectedGaugeMassIndex :
    DirectSelectedGaugeMassIndex ->
      GaugeFieldMassGenerationModel Bool Bool Bool Bool Bool Bool Bool Bool
        Bool
  | .system => changedSystemModel
  | .symmetryGroup => changedGroupModel
  | .brokenGenerator => changedBrokenGeneratorModel
  | .residualGenerator => changedResidualGeneratorModel
  | .vacuum => changedVacuumModel
  | .vacuumOrder => changedOrderModel
  | .massiveGaugeField => changedMassiveGaugeFieldModel
  | .residualGaugeField => changedResidualGaugeFieldModel
  | .longitudinalModeSource => changedModeSourceModel
  | .generatedMass => changedMassModel
  | .regime => changedRegimeModel

inductive DirectGaugeMassRelationFamily where
  | validity
  | systemSelection
  | localGaugeInvariance
  | brokenVacuum
  | nonzeroOrder
  | brokenGenerator
  | residualGenerator
  | gaugeFieldAssociation
  | massCalculation
  | gaugeInvariance
  | brokenMass
  | residualMasslessness
  | longitudinalBridge
  | qualifiedScope
deriving DecidableEq, Repr

def mutateGaugeMassRelationFamily :
    DirectGaugeMassRelationFamily ->
      GaugeFieldMassGenerationModel Bool Bool Bool Bool Bool Bool Bool Bool
        Bool
  | .validity => changedValidityModel
  | .systemSelection => changedSystemSelectionModel
  | .localGaugeInvariance => changedLocalGaugeModel
  | .brokenVacuum => changedBrokenVacuumModel
  | .nonzeroOrder => changedNonzeroOrderModel
  | .brokenGenerator => changedBrokenGeneratorRelationModel
  | .residualGenerator => changedResidualGeneratorRelationModel
  | .gaugeFieldAssociation => changedAssociationModel
  | .massCalculation => changedMassCalculationModel
  | .gaugeInvariance => changedGaugeInvarianceModel
  | .brokenMass => changedBrokenMassModel
  | .residualMasslessness => changedResidualMasslessnessModel
  | .longitudinalBridge => changedLongitudinalBridgeModel
  | .qualifiedScope => changedScopeModel

private theorem changed_relation_breaks_selected_semantics
    (changed : GaugeFieldMassGenerationModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool)
    (observe :
      GaugeFieldMassGenerationModel
          Bool Bool Bool Bool Bool Bool Bool Bool Bool -> Prop)
    (changedFalse : ¬observe changed)
    (selectedTrue :
      observe sensitivityContext.selectedModel) :
    ¬sensitivityContext.SelectedGaugeMassSemanticsAt changed := by
  intro selected
  exact changedFalse (selected.symm ▸ selectedTrue)

theorem all_fourteen_relation_families_are_observable :
    ¬sensitivityContext.SelectedGaugeMassSemanticsAt changedValidityModel ∧
      ¬sensitivityContext.SelectedGaugeMassSemanticsAt
          changedSystemSelectionModel ∧
        ¬sensitivityContext.SelectedGaugeMassSemanticsAt
            changedLocalGaugeModel ∧
          ¬sensitivityContext.SelectedGaugeMassSemanticsAt
              changedBrokenVacuumModel ∧
            ¬sensitivityContext.SelectedGaugeMassSemanticsAt
                changedNonzeroOrderModel ∧
              ¬sensitivityContext.SelectedGaugeMassSemanticsAt
                  changedBrokenGeneratorRelationModel ∧
                ¬sensitivityContext.SelectedGaugeMassSemanticsAt
                    changedResidualGeneratorRelationModel ∧
                  ¬sensitivityContext.SelectedGaugeMassSemanticsAt
                      changedAssociationModel ∧
                    ¬sensitivityContext.SelectedGaugeMassSemanticsAt
                        changedMassCalculationModel ∧
                      ¬sensitivityContext.SelectedGaugeMassSemanticsAt
                          changedGaugeInvarianceModel ∧
                        ¬sensitivityContext.SelectedGaugeMassSemanticsAt
                            changedBrokenMassModel ∧
                          ¬sensitivityContext.SelectedGaugeMassSemanticsAt
                              changedResidualMasslessnessModel ∧
                            ¬sensitivityContext.SelectedGaugeMassSemanticsAt
                                changedLongitudinalBridgeModel ∧
                              ¬sensitivityContext.SelectedGaugeMassSemanticsAt
                                changedScopeModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply changed_relation_breaks_selected_semantics changedValidityModel
      (fun model => model.validAt false false)
    · simp [changedValidityModel, sensitivityModel, sensitivityContext,
        selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedSystemSelectionModel
        (fun model => model.systemSelectedAt false false)
    · simp [changedSystemSelectionModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics changedLocalGaugeModel
      (fun model => model.localGaugeInvariantAt false false false)
    · simp [changedLocalGaugeModel, sensitivityModel, sensitivityContext,
        selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics changedBrokenVacuumModel
      (fun model => model.brokenVacuumSelectedAt false false false false)
    · simp [changedBrokenVacuumModel, sensitivityModel, sensitivityContext,
        selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics changedNonzeroOrderModel
      (fun model => model.nonzeroOrderAt true false false false)
    · simp [changedNonzeroOrderModel, sensitivityModel, sensitivityContext,
        selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedBrokenGeneratorRelationModel
        (fun model => model.brokenGeneratorRotatesVacuumAt
          false false true false false)
    · simp [changedBrokenGeneratorRelationModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedResidualGeneratorRelationModel
        (fun model => model.residualGeneratorStabilizesVacuumAt
          true false false false)
    · simp [changedResidualGeneratorRelationModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics changedAssociationModel
      (fun model => model.gaugeFieldAssociatedToGeneratorAt
        false false false false false)
    · simp [changedAssociationModel, sensitivityModel, sensitivityContext,
        selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedMassCalculationModel
        (fun model => model.massGenerationCalculatedAt
          true false true false false)
    · simp [changedMassCalculationModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedGaugeInvarianceModel
        (fun model => model.gaugeInvarianceMaintainedAt
          false false true false false)
    · simp [changedGaugeInvarianceModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics changedBrokenMassModel
      (fun model => model.brokenDirectionGaugeFieldMassiveAt
        false false true false false)
    · simp [changedBrokenMassModel, sensitivityModel, sensitivityContext,
        selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedResidualMasslessnessModel
        (fun model => model.residualDirectionGaugeFieldMasslessAt
          true true false false)
    · simp [changedResidualMasslessnessModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedLongitudinalBridgeModel
        (fun model => model.brokenVacuumModeSuppliesLongitudinalResponseAt
          false false false false false)
    · simp [changedLongitudinalBridgeModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics changedScopeModel
      (fun model => model.scopeQualifiedAt false false)
    · simp [changedScopeModel, sensitivityModel, sensitivityContext,
        selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]

/--
Each relation family is consumed by a specific route stage. This is stronger
than observing that changing a relation changes exact model equality.
-/
theorem all_fourteen_relation_families_change_route_used_semantics :
    sensitivityContext.GaugeFieldMassGenerationRouteApplicableAt
        sensitivityModel ∧
      (¬sensitivityContext.GaugeMassSetupAt changedValidityModel) ∧
      (¬sensitivityContext.GaugeMassSetupAt changedSystemSelectionModel) ∧
      (¬sensitivityContext.GaugeMassSetupAt changedLocalGaugeModel) ∧
      (¬sensitivityContext.GaugeMassSetupAt changedBrokenVacuumModel) ∧
      (¬sensitivityContext.GaugeMassSetupAt changedNonzeroOrderModel) ∧
      (¬sensitivityContext.GaugeMassSetupAt
        changedBrokenGeneratorRelationModel) ∧
      (¬sensitivityContext.GaugeMassSetupAt
        changedResidualGeneratorRelationModel) ∧
      (¬sensitivityContext.GaugeMassSetupAt changedAssociationModel) ∧
      (¬sensitivityContext.MassGenerationCalculationAt
        changedMassCalculationModel) ∧
      (¬sensitivityContext.MassGenerationCalculationAt
        changedGaugeInvarianceModel) ∧
      (¬sensitivityContext.BrokenDirectionMassBridgeAt
        changedBrokenMassModel) ∧
      (¬sensitivityContext.ResidualMasslessnessCalculationAt
        changedResidualMasslessnessModel) ∧
      (¬sensitivityContext.BrokenDirectionMassBridgeAt
        changedLongitudinalBridgeModel) ∧
      ¬sensitivityContext.ScopeAssessmentAt changedScopeModel := by
  simp [GaugeFieldMassGenerationRouteApplicableAt, TechnicalRouteApplicableAt,
    GaugeMassSetupAt,
    MassGenerationCalculationAt, BrokenDirectionMassBridgeAt,
    ResidualMasslessnessCalculationAt, ScopeAssessmentAt,
    SelectedGaugeMassSemanticsAt, changedValidityModel,
    changedSystemSelectionModel, changedLocalGaugeModel,
    changedBrokenVacuumModel, changedNonzeroOrderModel,
    changedBrokenGeneratorRelationModel,
    changedResidualGeneratorRelationModel, changedAssociationModel,
    changedMassCalculationModel, changedGaugeInvarianceModel,
    changedBrokenMassModel, changedResidualMasslessnessModel,
    changedLongitudinalBridgeModel, changedScopeModel, sensitivityModel,
    sensitivityContext, selectedModel, modelAt]

theorem
    every_selected_gauge_mass_index_directly_changes_nonvacuous_generation
    (index : DirectSelectedGaugeMassIndex) :
    sensitivityContext.NonvacuousGaugeFieldMassGenerationAt
        sensitivityModel ∧
      ¬sensitivityContext.NonvacuousGaugeFieldMassGenerationAt
        (mutateSelectedGaugeMassIndex index) := by
  refine
    ⟨selected_semantics_model_has_nonvacuous_gauge_mass_generation, ?_⟩
  cases index <;>
    simp [NonvacuousGaugeFieldMassGenerationAt,
      GaugeMassSetupAt,
      mutateSelectedGaugeMassIndex, changedSystemModel, changedGroupModel,
      changedBrokenGeneratorModel, changedResidualGeneratorModel,
      changedVacuumModel, changedOrderModel,
      changedMassiveGaugeFieldModel, changedResidualGaugeFieldModel,
      changedModeSourceModel, changedMassModel, changedRegimeModel,
      sensitivityModel, sensitivityContext, selectedModel, modelAt]

theorem
    every_gauge_mass_relation_family_directly_changes_nonvacuous_generation
    (relation : DirectGaugeMassRelationFamily) :
    sensitivityContext.NonvacuousGaugeFieldMassGenerationAt
        sensitivityModel ∧
      ¬sensitivityContext.NonvacuousGaugeFieldMassGenerationAt
        (mutateGaugeMassRelationFamily relation) := by
  refine
    ⟨selected_semantics_model_has_nonvacuous_gauge_mass_generation, ?_⟩
  cases relation <;>
    simp [NonvacuousGaugeFieldMassGenerationAt,
      GaugeMassSetupAt,
      mutateGaugeMassRelationFamily, changedValidityModel,
      changedSystemSelectionModel, changedLocalGaugeModel,
      changedBrokenVacuumModel, changedNonzeroOrderModel,
      changedBrokenGeneratorRelationModel,
      changedResidualGeneratorRelationModel, changedAssociationModel,
      changedMassCalculationModel, changedGaugeInvarianceModel,
      changedBrokenMassModel, changedResidualMasslessnessModel,
      changedLongitudinalBridgeModel, changedScopeModel, sensitivityModel,
      sensitivityContext, selectedModel, modelAt]

theorem
    all_twenty_five_gauge_mass_components_directly_change_nonvacuous_generation :
    (forall index : DirectSelectedGaugeMassIndex,
      sensitivityContext.NonvacuousGaugeFieldMassGenerationAt
          sensitivityModel ∧
        ¬sensitivityContext.NonvacuousGaugeFieldMassGenerationAt
          (mutateSelectedGaugeMassIndex index)) ∧
      forall relation : DirectGaugeMassRelationFamily,
        sensitivityContext.NonvacuousGaugeFieldMassGenerationAt
            sensitivityModel ∧
          ¬sensitivityContext.NonvacuousGaugeFieldMassGenerationAt
            (mutateGaugeMassRelationFamily relation) :=
  ⟨every_selected_gauge_mass_index_directly_changes_nonvacuous_generation,
    every_gauge_mass_relation_family_directly_changes_nonvacuous_generation⟩

end ModelSensitivity

inductive PhysicalGaugeMassSystem where
  | englertBroutCompactGaugeMatter
  | higgsSemisimpleScalarTheory
deriving DecidableEq

inductive PhysicalGaugeMassSymmetry where
  | compactVacuumSymmetry
  | semisimpleScalarSymmetry
deriving DecidableEq

inductive PhysicalGaugeMassGenerator where
  | compactBrokenDirection
  | compactResidualDirection
  | semisimpleBrokenDirection
  | semisimpleResidualDirection
deriving DecidableEq

inductive PhysicalGaugeMassVacuum where
  | degenerateMatterVacuum
  | brokenScalarVacuum
deriving DecidableEq

inductive PhysicalGaugeVacuumOrder where
  | matterVacuumOrder
  | scalarVacuumOrder
deriving DecidableEq

inductive PhysicalGaugeMassField where
  | compactMassiveVector
  | compactResidualVector
  | semisimpleMassiveVector
  | semisimpleResidualVector
deriving DecidableEq

inductive PhysicalGaugeLongitudinalMode where
  | brokenVacuumPolarizationPole
  | convertedGoldstoneMode
deriving DecidableEq

inductive PhysicalGeneratedGaugeMass where
  | compactPolarizationMass
  | linearizedScalarVectorMass
deriving DecidableEq

inductive PhysicalGaugeMassRegime where
  | lowestOrderCompactVacuum
  | classicalSemisimpleExtension
deriving DecidableEq

def physicalEnglertBroutGaugeMassContext :
    GaugeFieldMassGenerationContext
      PhysicalGaugeMassSystem PhysicalGaugeMassSymmetry
      PhysicalGaugeMassGenerator PhysicalGaugeMassVacuum
      PhysicalGaugeVacuumOrder PhysicalGaugeMassField
      PhysicalGaugeLongitudinalMode PhysicalGeneratedGaugeMass
      PhysicalGaugeMassRegime where
  selectedSystem := .englertBroutCompactGaugeMatter
  selectedSymmetryGroup := .compactVacuumSymmetry
  selectedBrokenGenerator := .compactBrokenDirection
  selectedResidualGenerator := .compactResidualDirection
  selectedVacuum := .degenerateMatterVacuum
  selectedVacuumOrder := .matterVacuumOrder
  selectedMassiveGaugeField := .compactMassiveVector
  selectedResidualGaugeField := .compactResidualVector
  selectedLongitudinalModeSource := .brokenVacuumPolarizationPole
  selectedGeneratedMass := .compactPolarizationMass
  selectedRegime := .lowestOrderCompactVacuum
  validAt := fun system regime =>
    match system, regime with
    | .englertBroutCompactGaugeMatter, .lowestOrderCompactVacuum => True
    | .higgsSemisimpleScalarTheory, .classicalSemisimpleExtension => True
    | _, _ => False
  systemSelectedAt := fun system regime =>
    match system, regime with
    | .englertBroutCompactGaugeMatter, .lowestOrderCompactVacuum => True
    | .higgsSemisimpleScalarTheory, .classicalSemisimpleExtension => True
    | _, _ => False
  localGaugeInvariantAt := fun symmetry system regime =>
    match symmetry, system, regime with
    | .compactVacuumSymmetry, .englertBroutCompactGaugeMatter,
        .lowestOrderCompactVacuum => True
    | .semisimpleScalarSymmetry, .higgsSemisimpleScalarTheory,
        .classicalSemisimpleExtension => True
    | _, _, _ => False
  brokenVacuumSelectedAt := fun vacuum symmetry system regime =>
    match vacuum, symmetry, system, regime with
    | .degenerateMatterVacuum, .compactVacuumSymmetry,
        .englertBroutCompactGaugeMatter, .lowestOrderCompactVacuum => True
    | .brokenScalarVacuum, .semisimpleScalarSymmetry,
        .higgsSemisimpleScalarTheory, .classicalSemisimpleExtension => True
    | _, _, _, _ => False
  nonzeroOrderAt := fun order vacuum system regime =>
    match order, vacuum, system, regime with
    | .matterVacuumOrder, .degenerateMatterVacuum,
        .englertBroutCompactGaugeMatter, .lowestOrderCompactVacuum => True
    | .scalarVacuumOrder, .brokenScalarVacuum,
        .higgsSemisimpleScalarTheory, .classicalSemisimpleExtension => True
    | _, _, _, _ => False
  brokenGeneratorRotatesVacuumAt := fun generator vacuum order system regime =>
    match generator, vacuum, order, system, regime with
    | .compactBrokenDirection, .degenerateMatterVacuum, .matterVacuumOrder,
        .englertBroutCompactGaugeMatter, .lowestOrderCompactVacuum => True
    | .semisimpleBrokenDirection, .brokenScalarVacuum, .scalarVacuumOrder,
        .higgsSemisimpleScalarTheory, .classicalSemisimpleExtension => True
    | _, _, _, _, _ => False
  residualGeneratorStabilizesVacuumAt := fun generator vacuum system regime =>
    match generator, vacuum, system, regime with
    | .compactResidualDirection, .degenerateMatterVacuum,
        .englertBroutCompactGaugeMatter, .lowestOrderCompactVacuum => True
    | .semisimpleResidualDirection, .brokenScalarVacuum,
        .higgsSemisimpleScalarTheory, .classicalSemisimpleExtension => True
    | _, _, _, _ => False
  gaugeFieldAssociatedToGeneratorAt :=
    fun gaugeField generator symmetry system regime =>
      match gaugeField, generator, symmetry, system, regime with
      | .compactMassiveVector, .compactBrokenDirection,
          .compactVacuumSymmetry, .englertBroutCompactGaugeMatter,
          .lowestOrderCompactVacuum => True
      | .compactResidualVector, .compactResidualDirection,
          .compactVacuumSymmetry, .englertBroutCompactGaugeMatter,
          .lowestOrderCompactVacuum => True
      | .semisimpleMassiveVector, .semisimpleBrokenDirection,
          .semisimpleScalarSymmetry, .higgsSemisimpleScalarTheory,
          .classicalSemisimpleExtension => True
      | .semisimpleResidualVector, .semisimpleResidualDirection,
          .semisimpleScalarSymmetry, .higgsSemisimpleScalarTheory,
          .classicalSemisimpleExtension => True
      | _, _, _, _, _ => False
  massGenerationCalculatedAt := fun mass gaugeField order system regime =>
    match mass, gaugeField, order, system, regime with
    | .compactPolarizationMass, .compactMassiveVector, .matterVacuumOrder,
        .englertBroutCompactGaugeMatter, .lowestOrderCompactVacuum => True
    | .linearizedScalarVectorMass, .semisimpleMassiveVector,
        .scalarVacuumOrder, .higgsSemisimpleScalarTheory,
        .classicalSemisimpleExtension => True
    | _, _, _, _, _ => False
  gaugeInvarianceMaintainedAt := fun symmetry gaugeField mass system regime =>
    match symmetry, gaugeField, mass, system, regime with
    | .compactVacuumSymmetry, .compactMassiveVector,
        .compactPolarizationMass, .englertBroutCompactGaugeMatter,
        .lowestOrderCompactVacuum => True
    | .semisimpleScalarSymmetry, .semisimpleMassiveVector,
        .linearizedScalarVectorMass, .higgsSemisimpleScalarTheory,
        .classicalSemisimpleExtension => True
    | _, _, _, _, _ => False
  brokenDirectionGaugeFieldMassiveAt :=
    fun gaugeField generator mass system regime =>
      match gaugeField, generator, mass, system, regime with
      | .compactMassiveVector, .compactBrokenDirection,
          .compactPolarizationMass, .englertBroutCompactGaugeMatter,
          .lowestOrderCompactVacuum => True
      | .semisimpleMassiveVector, .semisimpleBrokenDirection,
          .linearizedScalarVectorMass, .higgsSemisimpleScalarTheory,
          .classicalSemisimpleExtension => True
      | _, _, _, _, _ => False
  residualDirectionGaugeFieldMasslessAt :=
    fun gaugeField generator system regime =>
      match gaugeField, generator, system, regime with
      | .compactResidualVector, .compactResidualDirection,
          .englertBroutCompactGaugeMatter, .lowestOrderCompactVacuum => True
      | .semisimpleResidualVector, .semisimpleResidualDirection,
          .higgsSemisimpleScalarTheory, .classicalSemisimpleExtension => True
      | _, _, _, _ => False
  brokenVacuumModeSuppliesLongitudinalResponseAt :=
    fun mode gaugeField generator system regime =>
      match mode, gaugeField, generator, system, regime with
      | .brokenVacuumPolarizationPole, .compactMassiveVector,
          .compactBrokenDirection, .englertBroutCompactGaugeMatter,
          .lowestOrderCompactVacuum => True
      | .convertedGoldstoneMode, .semisimpleMassiveVector,
          .semisimpleBrokenDirection, .higgsSemisimpleScalarTheory,
          .classicalSemisimpleExtension => True
      | _, _, _, _, _ => False
  scopeQualifiedAt := fun system regime =>
    match system, regime with
    | .englertBroutCompactGaugeMatter, .lowestOrderCompactVacuum => True
    | .higgsSemisimpleScalarTheory, .classicalSemisimpleExtension => True
    | _, _ => False

def physicalEnglertBroutGaugeMassModel :=
  physicalEnglertBroutGaugeMassContext.selectedModel

def physicalBrokenVacuumWithoutGaugeMassContext :=
  { physicalEnglertBroutGaugeMassContext with
    massGenerationCalculatedAt := fun mass gaugeField order system regime =>
      match mass, gaugeField, order, system, regime with
      | .linearizedScalarVectorMass, .semisimpleMassiveVector,
          .scalarVacuumOrder, .higgsSemisimpleScalarTheory,
          .classicalSemisimpleExtension => True
      | _, _, _, _, _ => False }

def physicalBrokenVacuumWithoutGaugeMassModel :=
  physicalBrokenVacuumWithoutGaugeMassContext.selectedModel

def physicalGaugeMassWithoutLongitudinalContext :=
  { physicalEnglertBroutGaugeMassContext with
    brokenVacuumModeSuppliesLongitudinalResponseAt :=
      fun mode gaugeField generator system regime =>
        match mode, gaugeField, generator, system, regime with
        | .convertedGoldstoneMode, .semisimpleMassiveVector,
            .semisimpleBrokenDirection, .higgsSemisimpleScalarTheory,
            .classicalSemisimpleExtension => True
        | _, _, _, _, _ => False }

def physicalGaugeMassWithoutLongitudinalModel :=
  physicalGaugeMassWithoutLongitudinalContext.selectedModel

def physicalGaugeMassWithoutQualifiedScopeContext :=
  { physicalEnglertBroutGaugeMassContext with
    scopeQualifiedAt := fun system regime =>
      match system, regime with
      | .higgsSemisimpleScalarTheory, .classicalSemisimpleExtension => True
      | _, _ => False }

def physicalGaugeMassWithoutQualifiedScopeModel :=
  physicalGaugeMassWithoutQualifiedScopeContext.selectedModel

def higgsSemisimpleGaugeMassControlContext :
    GaugeFieldMassGenerationContext
      PhysicalGaugeMassSystem PhysicalGaugeMassSymmetry
      PhysicalGaugeMassGenerator PhysicalGaugeMassVacuum
      PhysicalGaugeVacuumOrder PhysicalGaugeMassField
      PhysicalGaugeLongitudinalMode PhysicalGeneratedGaugeMass
      PhysicalGaugeMassRegime :=
  { physicalEnglertBroutGaugeMassContext with
    selectedSystem := .higgsSemisimpleScalarTheory
    selectedSymmetryGroup := .semisimpleScalarSymmetry
    selectedBrokenGenerator := .semisimpleBrokenDirection
    selectedResidualGenerator := .semisimpleResidualDirection
    selectedVacuum := .brokenScalarVacuum
    selectedVacuumOrder := .scalarVacuumOrder
    selectedMassiveGaugeField := .semisimpleMassiveVector
    selectedResidualGaugeField := .semisimpleResidualVector
    selectedLongitudinalModeSource := .convertedGoldstoneMode
    selectedGeneratedMass := .linearizedScalarVectorMass
    selectedRegime := .classicalSemisimpleExtension }

def higgsSemisimpleGaugeMassControlModel :=
  higgsSemisimpleGaugeMassControlContext.selectedModel

theorem
    gauge_mass_distinguishes_symmetries_generators_modes_residual_fields_and_scoped_controls :
    physicalEnglertBroutGaugeMassModel.system ≠
        higgsSemisimpleGaugeMassControlModel.system ∧
      physicalEnglertBroutGaugeMassModel.symmetryGroup ≠
          higgsSemisimpleGaugeMassControlModel.symmetryGroup ∧
        physicalEnglertBroutGaugeMassModel.brokenGenerator ≠
            physicalEnglertBroutGaugeMassModel.residualGenerator ∧
          physicalEnglertBroutGaugeMassModel.massiveGaugeField ≠
              physicalEnglertBroutGaugeMassModel.residualGaugeField ∧
            physicalEnglertBroutGaugeMassModel.longitudinalModeSource ≠
                higgsSemisimpleGaugeMassControlModel.longitudinalModeSource ∧
              ¬physicalBrokenVacuumWithoutGaugeMassModel.massGenerationCalculatedAt
                  .compactPolarizationMass .compactMassiveVector
                    .matterVacuumOrder .englertBroutCompactGaugeMatter
                      .lowestOrderCompactVacuum ∧
                physicalGaugeMassWithoutLongitudinalModel.massGenerationCalculatedAt
                    .compactPolarizationMass .compactMassiveVector
                      .matterVacuumOrder .englertBroutCompactGaugeMatter
                        .lowestOrderCompactVacuum ∧
                  ¬physicalGaugeMassWithoutLongitudinalModel.brokenVacuumModeSuppliesLongitudinalResponseAt
                      .brokenVacuumPolarizationPole .compactMassiveVector
                        .compactBrokenDirection .englertBroutCompactGaugeMatter
                          .lowestOrderCompactVacuum ∧
                    ¬physicalGaugeMassWithoutQualifiedScopeModel.scopeQualifiedAt
                        .englertBroutCompactGaugeMatter
                          .lowestOrderCompactVacuum ∧
                      ¬physicalGaugeMassWithoutQualifiedScopeContext.NonvacuousGaugeFieldMassGenerationAt
                          physicalGaugeMassWithoutQualifiedScopeModel ∧
                        physicalEnglertBroutGaugeMassContext.EstablishedGaugeFieldMassGenerationAt
                            physicalEnglertBroutGaugeMassModel ∧
                          higgsSemisimpleGaugeMassControlContext.EstablishedGaugeFieldMassGenerationAt
                              higgsSemisimpleGaugeMassControlModel := by
  simp [physicalEnglertBroutGaugeMassModel,
    higgsSemisimpleGaugeMassControlModel,
    physicalBrokenVacuumWithoutGaugeMassModel,
    physicalGaugeMassWithoutLongitudinalModel,
    physicalGaugeMassWithoutQualifiedScopeModel,
    physicalEnglertBroutGaugeMassContext,
    physicalBrokenVacuumWithoutGaugeMassContext,
    physicalGaugeMassWithoutLongitudinalContext,
    physicalGaugeMassWithoutQualifiedScopeContext,
    higgsSemisimpleGaugeMassControlContext,
    EstablishedGaugeFieldMassGenerationAt,
    SelectedGaugeMassSemanticsAt,
    NonvacuousGaugeFieldMassGenerationAt,
    GaugeMassSetupAt, selectedModel, modelAt]

open PhysicsLogic.Philosophy.EpistemicStatus

noncomputable section

inductive PhysicalGaugeMassSource where
  | englertBrout1964
  | higgs1964
deriving DecidableEq, Repr

inductive PhysicalGaugeMassDerivation where
  | abelianLowestOrderPolarization
  | compactGroupBrokenAndResidualGenerators
  | chiralPseudovectorWardPole
  | classicalU1LinearizedFieldRedefinition
  | classicalZeroCouplingLimit
  | classicalSemisimpleExtension
deriving DecidableEq, Repr

inductive PhysicalGaugeMassBranch where
  | transverseAbelianPolarizationTensor
  | abelianVacuumMass
  | compactBrokenAndResidualMasses
  | chiralMassivePseudovectorAndMasslessVector
  | gaugeInvariantVectorRedefinition
  | transverseMassiveFieldEquation
  | separateRadialAndVectorMasses
  | uncoupledGoldstoneModeRecovery
  | semisimpleBrokenAndResidualDirections
deriving DecidableEq, Repr

inductive PhysicalGaugeMassScopeClaim where
  | lowestOrderAbelianPolarizationIsTransverseAndMassive
  | compactResidualGeneratorRetainsAMasslessGaugeField
  | chiralWardPoleSelectsPseudovectorRatherThanVectorMass
  | classicalVectorRedefinitionRetainsGaugeInvariance
  | radialScalarAndVectorMassesRemainDifferent
  | zeroCouplingRestoresTheUncoupledGoldstoneMode
  | lowestOrderPolarizationProvesAnAllOrdersQuantumResult
  | nonzeroGaugeBosonMassBreaksLocalGaugeRedundancy
  | compactResidualGeneratorIsNecessarilyMassive
  | higgsClassicalArgumentProvesTheFullQuantumTheory
  | radialScalarMassMustEqualGaugeBosonMass
deriving DecidableEq, Repr

structure PhysicalGaugeMassSourceReadout where
  source : PhysicalGaugeMassSource
  derivation : PhysicalGaugeMassDerivation
  branch : PhysicalGaugeMassBranch
  model :
    GaugeFieldMassGenerationModel
      PhysicalGaugeMassSystem PhysicalGaugeMassSymmetry
      PhysicalGaugeMassGenerator PhysicalGaugeMassVacuum
      PhysicalGaugeVacuumOrder PhysicalGaugeMassField
      PhysicalGaugeLongitudinalMode PhysicalGeneratedGaugeMass
      PhysicalGaugeMassRegime
  abelianCouplingValue : Real
  vacuumOrderValue : Real
  externalMomentumFirstValue : Real
  externalMomentumSecondValue : Real
  externalMomentumSquaredValue : Real
  longitudinalPolarizationValue : Real
  transversePolarizationValue : Real
  offDiagonalPolarizationValue : Real
  fourierNormalizationValue : Real
  imaginaryPolarizationCoefficientValue : Real
  abelianMassSquaredValue : Real
  compactBrokenGeneratorExpectationValue : Real
  compactResidualGeneratorExpectationValue : Real
  compactBrokenMassSquaredValue : Real
  compactResidualMassSquaredValue : Real
  chiralFermionMassValue : Real
  chiralLongitudinalPoleResidueValue : Real
  pseudovectorMassSquaredValue : Real
  ordinaryVectorMassSquaredValue : Real
  originalVectorComponentValue : Real
  goldstoneGradientComponentValue : Real
  vectorGradientCoefficientValue : Real
  transformedVectorComponentValue : Real
  transformedVectorDivergenceValue : Real
  fieldStrengthDivergenceValue : Real
  vectorMassValue : Real
  vectorMassSquaredValue : Real
  radialPotentialCurvatureValue : Real
  radialScalarMassValue : Real
  uncoupledGoldstoneEnergyValue : Real
  semisimpleBrokenMassSquaredValue : Real
  semisimpleResidualMassSquaredValue : Real
  localGaugeInvarianceRetained : Bool
  brokenVacuumAssumedRatherThanDerived : Bool
  polarizationRestrictedToLowestOrder : Bool
  exactAllOrdersQuantumResultEstablished : Bool
  classicalSmallOscillationScopeRetained : Bool
  longitudinalPolarizationSuppliedByBrokenVacuum : Bool
  scalarGoldstoneSurvivesAtNonzeroCoupling : Bool

def PhysicalEnglertBroutTransverseAbelianPolarizationAt
    (readout : PhysicalGaugeMassSourceReadout) : Prop :=
  readout.source = .englertBrout1964 ∧
    readout.derivation = .abelianLowestOrderPolarization ∧
      readout.branch = .transverseAbelianPolarizationTensor ∧
        readout.model = physicalEnglertBroutGaugeMassModel ∧
          readout.externalMomentumSquaredValue =
              readout.externalMomentumFirstValue ^ 2 +
                readout.externalMomentumSecondValue ^ 2 ∧
            0 < readout.externalMomentumSquaredValue ∧
              readout.longitudinalPolarizationValue =
                  readout.abelianCouplingValue ^ 2 *
                    readout.vacuumOrderValue ^ 2 *
                      (1 - readout.externalMomentumFirstValue ^ 2 /
                        readout.externalMomentumSquaredValue) ∧
                readout.transversePolarizationValue =
                    readout.abelianCouplingValue ^ 2 *
                      readout.vacuumOrderValue ^ 2 *
                        (1 - readout.externalMomentumSecondValue ^ 2 /
                          readout.externalMomentumSquaredValue) ∧
                  readout.externalMomentumFirstValue *
                      readout.longitudinalPolarizationValue +
                    readout.externalMomentumSecondValue *
                      readout.offDiagonalPolarizationValue = 0 ∧
                    readout.fourierNormalizationValue =
                        (2 * Real.pi) ^ 4 ∧
                      readout.imaginaryPolarizationCoefficientValue =
                          readout.fourierNormalizationValue *
                            readout.transversePolarizationValue ∧
                        readout.localGaugeInvarianceRetained = true ∧
                          readout.polarizationRestrictedToLowestOrder = true

def PhysicalEnglertBroutAbelianVacuumMassAt
    (readout : PhysicalGaugeMassSourceReadout) : Prop :=
  readout.source = .englertBrout1964 ∧
    readout.derivation = .abelianLowestOrderPolarization ∧
      readout.branch = .abelianVacuumMass ∧
        readout.model = physicalEnglertBroutGaugeMassModel ∧
          0 < readout.vacuumOrderValue ∧
            readout.abelianMassSquaredValue =
                readout.abelianCouplingValue ^ 2 *
                  readout.vacuumOrderValue ^ 2 ∧
              0 < readout.abelianMassSquaredValue ∧
                readout.brokenVacuumAssumedRatherThanDerived = true ∧
                  readout.exactAllOrdersQuantumResultEstablished = false

def PhysicalEnglertBroutCompactBrokenResidualMassesAt
    (readout : PhysicalGaugeMassSourceReadout) : Prop :=
  readout.source = .englertBrout1964 ∧
    readout.derivation = .compactGroupBrokenAndResidualGenerators ∧
      readout.branch = .compactBrokenAndResidualMasses ∧
        readout.model = physicalEnglertBroutGaugeMassModel ∧
          readout.compactBrokenMassSquaredValue =
              -readout.compactBrokenGeneratorExpectationValue ∧
            0 < readout.compactBrokenMassSquaredValue ∧
              readout.compactResidualMassSquaredValue =
                  -readout.compactResidualGeneratorExpectationValue ∧
                readout.compactResidualMassSquaredValue = 0 ∧
                  readout.compactBrokenMassSquaredValue ≠
                    readout.abelianMassSquaredValue

def PhysicalEnglertBroutChiralPseudovectorWardPoleAt
    (readout : PhysicalGaugeMassSourceReadout) : Prop :=
  readout.source = .englertBrout1964 ∧
    readout.derivation = .chiralPseudovectorWardPole ∧
      readout.branch = .chiralMassivePseudovectorAndMasslessVector ∧
        readout.model = physicalEnglertBroutGaugeMassModel ∧
          0 < readout.chiralFermionMassValue ∧
            0 < readout.chiralLongitudinalPoleResidueValue ∧
              0 < readout.pseudovectorMassSquaredValue ∧
                readout.ordinaryVectorMassSquaredValue = 0 ∧
                  readout.localGaugeInvarianceRetained = true

def PhysicalHiggsGaugeInvariantVectorRedefinitionAt
    (readout : PhysicalGaugeMassSourceReadout) : Prop :=
  readout.source = .higgs1964 ∧
    readout.derivation = .classicalU1LinearizedFieldRedefinition ∧
      readout.branch = .gaugeInvariantVectorRedefinition ∧
        readout.model = higgsSemisimpleGaugeMassControlModel ∧
          0 < readout.abelianCouplingValue ∧
            0 < readout.vacuumOrderValue ∧
              readout.vectorGradientCoefficientValue =
                  1 / (readout.abelianCouplingValue *
                    readout.vacuumOrderValue) ∧
                readout.transformedVectorComponentValue =
                    readout.originalVectorComponentValue -
                      readout.vectorGradientCoefficientValue *
                        readout.goldstoneGradientComponentValue ∧
                  readout.localGaugeInvarianceRetained = true ∧
                    readout.classicalSmallOscillationScopeRetained = true

def PhysicalHiggsTransverseMassiveFieldEquationAt
    (readout : PhysicalGaugeMassSourceReadout) : Prop :=
  readout.source = .higgs1964 ∧
    readout.derivation = .classicalU1LinearizedFieldRedefinition ∧
      readout.branch = .transverseMassiveFieldEquation ∧
        readout.model = higgsSemisimpleGaugeMassControlModel ∧
          readout.vectorMassSquaredValue =
              readout.abelianCouplingValue ^ 2 *
                readout.vacuumOrderValue ^ 2 ∧
            readout.transformedVectorDivergenceValue = 0 ∧
              readout.fieldStrengthDivergenceValue +
                  readout.vectorMassSquaredValue *
                    readout.transformedVectorComponentValue = 0 ∧
                readout.longitudinalPolarizationSuppliedByBrokenVacuum = true ∧
                  readout.scalarGoldstoneSurvivesAtNonzeroCoupling = false

def PhysicalHiggsDistinctRadialAndVectorMassesAt
    (readout : PhysicalGaugeMassSourceReadout) : Prop :=
  readout.source = .higgs1964 ∧
    readout.derivation = .classicalU1LinearizedFieldRedefinition ∧
      readout.branch = .separateRadialAndVectorMasses ∧
        readout.model = higgsSemisimpleGaugeMassControlModel ∧
          0 < readout.radialPotentialCurvatureValue ∧
            readout.vectorMassValue =
                readout.abelianCouplingValue * readout.vacuumOrderValue ∧
              readout.radialScalarMassValue ^ 2 =
                  4 * readout.vacuumOrderValue ^ 2 *
                    readout.radialPotentialCurvatureValue ∧
                readout.radialScalarMassValue ≠ readout.vectorMassValue

def PhysicalHiggsZeroCouplingGoldstoneRecoveryAt
    (readout : PhysicalGaugeMassSourceReadout) : Prop :=
  readout.source = .higgs1964 ∧
    readout.derivation = .classicalZeroCouplingLimit ∧
      readout.branch = .uncoupledGoldstoneModeRecovery ∧
        readout.model = higgsSemisimpleGaugeMassControlModel ∧
          readout.abelianCouplingValue = 0 ∧
            readout.vectorMassValue = 0 ∧
              readout.uncoupledGoldstoneEnergyValue = 0 ∧
                readout.scalarGoldstoneSurvivesAtNonzeroCoupling = false

def PhysicalHiggsSemisimpleBrokenResidualDirectionsAt
    (readout : PhysicalGaugeMassSourceReadout) : Prop :=
  readout.source = .higgs1964 ∧
    readout.derivation = .classicalSemisimpleExtension ∧
      readout.branch = .semisimpleBrokenAndResidualDirections ∧
        readout.model = higgsSemisimpleGaugeMassControlModel ∧
          0 < readout.semisimpleBrokenMassSquaredValue ∧
            readout.semisimpleResidualMassSquaredValue = 0 ∧
              readout.semisimpleBrokenMassSquaredValue ≠
                readout.vectorMassSquaredValue

def physicalEnglertBroutAbelianPolarizationReadout :
    PhysicalGaugeMassSourceReadout where
  source := .englertBrout1964
  derivation := .abelianLowestOrderPolarization
  branch := .transverseAbelianPolarizationTensor
  model := physicalEnglertBroutGaugeMassModel
  abelianCouplingValue := 2
  vacuumOrderValue := 3
  externalMomentumFirstValue := 1
  externalMomentumSecondValue := 0
  externalMomentumSquaredValue := 1
  longitudinalPolarizationValue := 0
  transversePolarizationValue := 36
  offDiagonalPolarizationValue := 0
  fourierNormalizationValue := (2 * Real.pi) ^ 4
  imaginaryPolarizationCoefficientValue := (2 * Real.pi) ^ 4 * 36
  abelianMassSquaredValue := 36
  compactBrokenGeneratorExpectationValue := -9
  compactResidualGeneratorExpectationValue := 0
  compactBrokenMassSquaredValue := 9
  compactResidualMassSquaredValue := 0
  chiralFermionMassValue := 2
  chiralLongitudinalPoleResidueValue := 4
  pseudovectorMassSquaredValue := 16
  ordinaryVectorMassSquaredValue := 0
  originalVectorComponentValue := 5
  goldstoneGradientComponentValue := 6
  vectorGradientCoefficientValue := 1 / 6
  transformedVectorComponentValue := 4
  transformedVectorDivergenceValue := 0
  fieldStrengthDivergenceValue := -144
  vectorMassValue := 6
  vectorMassSquaredValue := 36
  radialPotentialCurvatureValue := 4
  radialScalarMassValue := 12
  uncoupledGoldstoneEnergyValue := 0
  semisimpleBrokenMassSquaredValue := 16
  semisimpleResidualMassSquaredValue := 0
  localGaugeInvarianceRetained := true
  brokenVacuumAssumedRatherThanDerived := true
  polarizationRestrictedToLowestOrder := true
  exactAllOrdersQuantumResultEstablished := false
  classicalSmallOscillationScopeRetained := true
  longitudinalPolarizationSuppliedByBrokenVacuum := true
  scalarGoldstoneSurvivesAtNonzeroCoupling := false

def physicalEnglertBroutAbelianMassReadout :=
  { physicalEnglertBroutAbelianPolarizationReadout with
    branch := .abelianVacuumMass }

def physicalEnglertBroutCompactMassReadout :=
  { physicalEnglertBroutAbelianPolarizationReadout with
    derivation := .compactGroupBrokenAndResidualGenerators
    branch := .compactBrokenAndResidualMasses }

def physicalEnglertBroutChiralWardReadout :=
  { physicalEnglertBroutAbelianPolarizationReadout with
    derivation := .chiralPseudovectorWardPole
    branch := .chiralMassivePseudovectorAndMasslessVector }

def physicalHiggsVectorRedefinitionReadout :=
  { physicalEnglertBroutAbelianPolarizationReadout with
    source := .higgs1964
    derivation := .classicalU1LinearizedFieldRedefinition
    branch := .gaugeInvariantVectorRedefinition
    model := higgsSemisimpleGaugeMassControlModel }

def physicalHiggsMassiveFieldEquationReadout :=
  { physicalHiggsVectorRedefinitionReadout with
    branch := .transverseMassiveFieldEquation }

def physicalHiggsRadialVectorMassReadout :=
  { physicalHiggsVectorRedefinitionReadout with
    branch := .separateRadialAndVectorMasses }

def physicalHiggsZeroCouplingReadout :=
  { physicalHiggsVectorRedefinitionReadout with
    derivation := .classicalZeroCouplingLimit
    branch := .uncoupledGoldstoneModeRecovery
    abelianCouplingValue := 0
    vectorMassValue := 0 }

def physicalHiggsSemisimpleMassReadout :=
  { physicalHiggsVectorRedefinitionReadout with
    derivation := .classicalSemisimpleExtension
    branch := .semisimpleBrokenAndResidualDirections }

def physicalEnglertBroutLongitudinalPolarizationControl :=
  { physicalEnglertBroutAbelianPolarizationReadout with
    longitudinalPolarizationValue := 36 }

def physicalEnglertBroutMissingFourierNormalizationControl :=
  { physicalEnglertBroutAbelianPolarizationReadout with
    fourierNormalizationValue := 0 }

def physicalEnglertBroutCompactEqualsAbelianControl :=
  { physicalEnglertBroutCompactMassReadout with
    compactBrokenMassSquaredValue := 36 }

def physicalEnglertBroutMassiveResidualGeneratorControl :=
  { physicalEnglertBroutCompactMassReadout with
    compactResidualMassSquaredValue := 9 }

def physicalEnglertBroutMissingChiralWardResidueControl :=
  { physicalEnglertBroutChiralWardReadout with
    chiralLongitudinalPoleResidueValue := 0 }

def physicalHiggsWrongGradientCoefficientControl :=
  { physicalHiggsVectorRedefinitionReadout with
    vectorGradientCoefficientValue := 1 / 3 }

def physicalHiggsMissingFieldStrengthDivergenceControl :=
  { physicalHiggsMassiveFieldEquationReadout with
    fieldStrengthDivergenceValue := 0 }

def physicalHiggsRadialEqualsVectorMassControl :=
  { physicalHiggsRadialVectorMassReadout with
    radialScalarMassValue := 6 }

def physicalHiggsNonzeroCouplingGoldstoneControl :=
  { physicalHiggsZeroCouplingReadout with
    abelianCouplingValue := 2 }

def physicalHiggsMassiveSemisimpleResidualControl :=
  { physicalHiggsSemisimpleMassReadout with
    semisimpleResidualMassSquaredValue := 16 }

def physicalGaugeMassPossibility :
    PossibilityStatusContext PhysicalGaugeMassScopeClaim PhysicalGaugeMassSource where
  consideredPossibleAt
    | .lowestOrderPolarizationProvesAnAllOrdersQuantumResult,
        .englertBrout1964 => True
    | _, _ => False

def physicalGaugeMassEstablishment :
    EstablishmentStatusContext PhysicalGaugeMassScopeClaim PhysicalGaugeMassSource where
  establishedAt
    | .lowestOrderAbelianPolarizationIsTransverseAndMassive,
        .englertBrout1964 => True
    | .compactResidualGeneratorRetainsAMasslessGaugeField,
        .englertBrout1964 => True
    | .chiralWardPoleSelectsPseudovectorRatherThanVectorMass,
        .englertBrout1964 => True
    | .classicalVectorRedefinitionRetainsGaugeInvariance, .higgs1964 => True
    | .radialScalarAndVectorMassesRemainDifferent, .higgs1964 => True
    | .zeroCouplingRestoresTheUncoupledGoldstoneMode, .higgs1964 => True
    | _, _ => False

theorem physical_englert_brout_abelian_polarization_is_transverse_and_normalized :
    PhysicalEnglertBroutTransverseAbelianPolarizationAt
        physicalEnglertBroutAbelianPolarizationReadout ∧
      physicalEnglertBroutAbelianPolarizationReadout.transversePolarizationValue = 36 := by
  norm_num [PhysicalEnglertBroutTransverseAbelianPolarizationAt,
    physicalEnglertBroutAbelianPolarizationReadout]

theorem physical_englert_brout_abelian_and_compact_masses_are_distinct :
    PhysicalEnglertBroutAbelianVacuumMassAt
        physicalEnglertBroutAbelianMassReadout ∧
      PhysicalEnglertBroutCompactBrokenResidualMassesAt
          physicalEnglertBroutCompactMassReadout ∧
        physicalEnglertBroutAbelianMassReadout.abelianMassSquaredValue = 36 ∧
          physicalEnglertBroutCompactMassReadout.compactBrokenMassSquaredValue = 9 := by
  norm_num [PhysicalEnglertBroutAbelianVacuumMassAt,
    PhysicalEnglertBroutCompactBrokenResidualMassesAt,
    physicalEnglertBroutAbelianMassReadout,
    physicalEnglertBroutCompactMassReadout,
    physicalEnglertBroutAbelianPolarizationReadout]

theorem physical_englert_brout_chiral_ward_pole_spares_the_ordinary_vector :
    PhysicalEnglertBroutChiralPseudovectorWardPoleAt
        physicalEnglertBroutChiralWardReadout ∧
      ¬PhysicalEnglertBroutChiralPseudovectorWardPoleAt
        physicalEnglertBroutMissingChiralWardResidueControl := by
  norm_num [PhysicalEnglertBroutChiralPseudovectorWardPoleAt,
    physicalEnglertBroutChiralWardReadout,
    physicalEnglertBroutMissingChiralWardResidueControl,
    physicalEnglertBroutAbelianPolarizationReadout]

theorem physical_higgs_vector_redefinition_retains_the_inverse_ev_gradient :
    PhysicalHiggsGaugeInvariantVectorRedefinitionAt
        physicalHiggsVectorRedefinitionReadout ∧
      physicalHiggsVectorRedefinitionReadout.transformedVectorComponentValue = 4 := by
  norm_num [PhysicalHiggsGaugeInvariantVectorRedefinitionAt,
    physicalHiggsVectorRedefinitionReadout,
    physicalEnglertBroutAbelianPolarizationReadout]
  rfl

theorem physical_higgs_transverse_massive_vector_retains_its_field_equation :
    PhysicalHiggsTransverseMassiveFieldEquationAt
        physicalHiggsMassiveFieldEquationReadout ∧
      ¬PhysicalHiggsTransverseMassiveFieldEquationAt
        physicalHiggsMissingFieldStrengthDivergenceControl := by
  norm_num [PhysicalHiggsTransverseMassiveFieldEquationAt,
    physicalHiggsMassiveFieldEquationReadout,
    physicalHiggsMissingFieldStrengthDivergenceControl,
    physicalHiggsVectorRedefinitionReadout,
    physicalEnglertBroutAbelianPolarizationReadout]

theorem physical_higgs_radial_and_vector_masses_remain_independently_determined :
    PhysicalHiggsDistinctRadialAndVectorMassesAt
        physicalHiggsRadialVectorMassReadout ∧
      physicalHiggsRadialVectorMassReadout.radialScalarMassValue = 12 ∧
        physicalHiggsRadialVectorMassReadout.vectorMassValue = 6 := by
  norm_num [PhysicalHiggsDistinctRadialAndVectorMassesAt,
    physicalHiggsRadialVectorMassReadout,
    physicalHiggsVectorRedefinitionReadout,
    physicalEnglertBroutAbelianPolarizationReadout]

theorem physical_higgs_zero_coupling_and_semisimple_residual_branches_are_distinct :
    PhysicalHiggsZeroCouplingGoldstoneRecoveryAt physicalHiggsZeroCouplingReadout ∧
      PhysicalHiggsSemisimpleBrokenResidualDirectionsAt
        physicalHiggsSemisimpleMassReadout := by
  norm_num [PhysicalHiggsZeroCouplingGoldstoneRecoveryAt,
    PhysicalHiggsSemisimpleBrokenResidualDirectionsAt,
    physicalHiggsZeroCouplingReadout, physicalHiggsSemisimpleMassReadout,
    physicalHiggsVectorRedefinitionReadout,
    physicalEnglertBroutAbelianPolarizationReadout]

theorem gauge_mass_source_formula_mutations_are_independently_falsifiable :
    ¬PhysicalEnglertBroutTransverseAbelianPolarizationAt
        physicalEnglertBroutLongitudinalPolarizationControl ∧
      ¬PhysicalEnglertBroutTransverseAbelianPolarizationAt
          physicalEnglertBroutMissingFourierNormalizationControl ∧
        ¬PhysicalEnglertBroutCompactBrokenResidualMassesAt
            physicalEnglertBroutCompactEqualsAbelianControl ∧
          ¬PhysicalEnglertBroutCompactBrokenResidualMassesAt
              physicalEnglertBroutMassiveResidualGeneratorControl ∧
            ¬PhysicalHiggsGaugeInvariantVectorRedefinitionAt
                physicalHiggsWrongGradientCoefficientControl ∧
              ¬PhysicalHiggsDistinctRadialAndVectorMassesAt
                  physicalHiggsRadialEqualsVectorMassControl ∧
                ¬PhysicalHiggsZeroCouplingGoldstoneRecoveryAt
                    physicalHiggsNonzeroCouplingGoldstoneControl ∧
                  ¬PhysicalHiggsSemisimpleBrokenResidualDirectionsAt
                    physicalHiggsMassiveSemisimpleResidualControl := by
  constructor
  · norm_num [PhysicalEnglertBroutTransverseAbelianPolarizationAt,
      physicalEnglertBroutLongitudinalPolarizationControl,
      physicalEnglertBroutAbelianPolarizationReadout]
  constructor
  · simp [PhysicalEnglertBroutTransverseAbelianPolarizationAt,
      physicalEnglertBroutMissingFourierNormalizationControl,
      physicalEnglertBroutAbelianPolarizationReadout]
  all_goals norm_num [PhysicalEnglertBroutCompactBrokenResidualMassesAt,
    PhysicalHiggsGaugeInvariantVectorRedefinitionAt,
    PhysicalHiggsDistinctRadialAndVectorMassesAt,
    PhysicalHiggsZeroCouplingGoldstoneRecoveryAt,
    PhysicalHiggsSemisimpleBrokenResidualDirectionsAt,
    physicalEnglertBroutCompactEqualsAbelianControl,
    physicalEnglertBroutMassiveResidualGeneratorControl,
    physicalHiggsWrongGradientCoefficientControl,
    physicalHiggsRadialEqualsVectorMassControl,
    physicalHiggsNonzeroCouplingGoldstoneControl,
    physicalHiggsMassiveSemisimpleResidualControl,
    physicalEnglertBroutCompactMassReadout,
    physicalHiggsRadialVectorMassReadout,
    physicalHiggsZeroCouplingReadout,
    physicalHiggsSemisimpleMassReadout,
    physicalHiggsVectorRedefinitionReadout,
    physicalEnglertBroutAbelianPolarizationReadout]

theorem gauge_mass_source_overclaims_remain_epistemically_unestablished :
    physicalGaugeMassPossibility.consideredPossibleAt
        .lowestOrderPolarizationProvesAnAllOrdersQuantumResult
          .englertBrout1964 ∧
      ¬physicalGaugeMassEstablishment.establishedAt
          .lowestOrderPolarizationProvesAnAllOrdersQuantumResult
            .englertBrout1964 ∧
        ¬physicalGaugeMassEstablishment.establishedAt
            .nonzeroGaugeBosonMassBreaksLocalGaugeRedundancy
              .englertBrout1964 ∧
          ¬physicalGaugeMassEstablishment.establishedAt
              .compactResidualGeneratorIsNecessarilyMassive
                .englertBrout1964 ∧
            ¬physicalGaugeMassEstablishment.establishedAt
                .higgsClassicalArgumentProvesTheFullQuantumTheory .higgs1964 ∧
              ¬physicalGaugeMassEstablishment.establishedAt
                .radialScalarMassMustEqualGaugeBosonMass .higgs1964 := by
  simp [physicalGaugeMassPossibility, physicalGaugeMassEstablishment]

theorem
    gauge_mass_sources_distinguish_transverse_polarization_chiral_poles_and_higgs_fields :
    PhysicalEnglertBroutTransverseAbelianPolarizationAt
        physicalEnglertBroutAbelianPolarizationReadout ∧
      PhysicalEnglertBroutAbelianVacuumMassAt
          physicalEnglertBroutAbelianMassReadout ∧
        PhysicalEnglertBroutCompactBrokenResidualMassesAt
            physicalEnglertBroutCompactMassReadout ∧
          PhysicalEnglertBroutChiralPseudovectorWardPoleAt
              physicalEnglertBroutChiralWardReadout ∧
            PhysicalHiggsGaugeInvariantVectorRedefinitionAt
                physicalHiggsVectorRedefinitionReadout ∧
              PhysicalHiggsTransverseMassiveFieldEquationAt
                  physicalHiggsMassiveFieldEquationReadout ∧
                PhysicalHiggsDistinctRadialAndVectorMassesAt
                    physicalHiggsRadialVectorMassReadout ∧
                  PhysicalHiggsZeroCouplingGoldstoneRecoveryAt
                      physicalHiggsZeroCouplingReadout ∧
                    PhysicalHiggsSemisimpleBrokenResidualDirectionsAt
                      physicalHiggsSemisimpleMassReadout :=
  ⟨physical_englert_brout_abelian_polarization_is_transverse_and_normalized.1,
    physical_englert_brout_abelian_and_compact_masses_are_distinct.1,
    physical_englert_brout_abelian_and_compact_masses_are_distinct.2.1,
    physical_englert_brout_chiral_ward_pole_spares_the_ordinary_vector.1,
    physical_higgs_vector_redefinition_retains_the_inverse_ev_gradient.1,
    physical_higgs_transverse_massive_vector_retains_its_field_equation.1,
    physical_higgs_radial_and_vector_masses_remain_independently_determined.1,
    physical_higgs_zero_coupling_and_semisimple_residual_branches_are_distinct.1,
    physical_higgs_zero_coupling_and_semisimple_residual_branches_are_distinct.2⟩

end

end Countermodels

end GaugeFieldMassGenerationContext

end PhysicsLogic.Framework
