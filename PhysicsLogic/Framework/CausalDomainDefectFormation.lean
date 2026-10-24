import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Tactic

/-!
# Causal-Domain Defect Formation

Kibble 1976 derives, and Guth 1981 explicitly imports, the same narrow inference.
A transition produces a nontrivial family of sufficiently separated ordered
domains together with a selected local order-parameter assignment whose
values are uncorrelated. The domains later assemble collectively with that
assignment. A paper-local topological calculation shows that the selected
local values cannot be extended to one global ordered configuration and
identifies an obstruction. A separate paper-local interpretation turns that
obstruction into formation of a selected defect.

The shared component does not define a vacuum manifold, homotopy group,
geodesic rule, bubble nucleation process, domain geometry, wall, string,
monopole, magnetic charge, production probability, abundance, annihilation,
or cosmological evolution. Those remain paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes

universe
  uDescription uTransition uDomain uOrderParameter uAssembly uObstruction
  uDefect uRegime uTheory uWorld uDerivation

/--
The typed structural constraint selected by one domain-assembly argument.
It preserves the paper-local domain family, local order-parameter assignment,
assembly, and obstruction instead of replacing them with a generic topology
label.
-/
structure DomainAssemblyObstructionConstraint
    (Description : Type uDescription)
    (Transition : Type uTransition)
    (Domain : Type uDomain)
    (OrderParameter : Type uOrderParameter)
    (Assembly : Type uAssembly)
    (Obstruction : Type uObstruction)
    (Regime : Type uRegime) where
  description : Description
  transition : Transition
  domainFamily : Domain → Prop
  localOrderParameter : Domain → OrderParameter
  assembly : Assembly
  obstruction : Obstruction
  regime : Regime

/-- The selected physical formation of one defect in one transition scope. -/
structure CausalDomainDefectFormationPhenomenon
    (Transition : Type uTransition)
    (Defect : Type uDefect)
    (Regime : Type uRegime) where
  transition : Transition
  defect : Defect
  regime : Regime

/--
The selected domain-assembly calculation carries eight physical indices and
all ten proposition-valued relation families used by the shared route. The
domain family and local order-parameter assignment are proof-free selected
data. No field stores a proof of assignment selection, independence,
assembly, obstruction, or defect formation.
-/
structure CausalDomainDefectFormationModel
    (Description : Type uDescription)
    (Transition : Type uTransition)
    (Domain : Type uDomain)
    (OrderParameter : Type uOrderParameter)
    (Assembly : Type uAssembly)
    (Obstruction : Type uObstruction)
    (Defect : Type uDefect)
    (Regime : Type uRegime) where
  description : Description
  transition : Transition
  domainFamily : Domain → Prop
  localOrderParameter : Domain → OrderParameter
  assembly : Assembly
  obstruction : Obstruction
  defect : Defect
  regime : Regime
  descriptionValidAt : Description → Regime → Prop
  orderedTransitionSelectedAt : Transition → Regime → Prop
  domainBelongsToTransitionAt : Domain → Transition → Regime → Prop
  domainsSufficientlySeparatedAt :
    Domain → Domain → Transition → Regime → Prop
  localOrderParameterAssignmentSelectedAt :
    (Domain → OrderParameter) → (Domain → Prop) → Transition → Regime → Prop
  orderParameterChoicesUncorrelatedAt :
    OrderParameter → OrderParameter → Transition → Regime → Prop
  domainsCollectivelyAssembleAt :
    (Domain → Prop) → (Domain → OrderParameter) →
      Assembly → Transition → Regime → Prop
  globalOrderParameterExtensionExistsAt :
    (Domain → Prop) → (Domain → OrderParameter) →
      Assembly → Transition → Regime → Prop
  topologicalObstructionAt :
    Obstruction → (Domain → Prop) → (Domain → OrderParameter) →
      Assembly → Transition → Regime → Prop
  assemblyProducesDefectAt :
    (Domain → Prop) → (Domain → OrderParameter) →
      Assembly → Obstruction → Defect → Transition → Regime → Prop

/--
Proof-free source constraint for one paper-local causal-domain derivation.
The typed token and its interpretation relation are retained without storing
a proof that the source route obtains or any defect-formation output.
-/
structure CausalDomainDefectFormationSourceConstraint
    (Description : Type uDescription)
    (Transition : Type uTransition)
    (Domain : Type uDomain)
    (OrderParameter : Type uOrderParameter)
    (Assembly : Type uAssembly)
    (Obstruction : Type uObstruction)
    (Defect : Type uDefect)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  model :
    CausalDomainDefectFormationModel
      Description Transition Domain OrderParameter Assembly Obstruction
        Defect Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

namespace CausalDomainDefectFormationModel

variable
  {Description : Type uDescription}
  {Transition : Type uTransition}
  {Domain : Type uDomain}
  {OrderParameter : Type uOrderParameter}
  {Assembly : Type uAssembly}
  {Obstruction : Type uObstruction}
  {Defect : Type uDefect}
  {Regime : Type uRegime}

def selectedDomainAssemblyObstructionConstraint
    (model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime) :
    DomainAssemblyObstructionConstraint
      Description Transition Domain OrderParameter Assembly Obstruction
        Regime where
  description := model.description
  transition := model.transition
  domainFamily := model.domainFamily
  localOrderParameter := model.localOrderParameter
  assembly := model.assembly
  obstruction := model.obstruction
  regime := model.regime

def selectedDefectFormationPhenomenon
    (model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime) :
    CausalDomainDefectFormationPhenomenon Transition Defect Regime where
  transition := model.transition
  defect := model.defect
  regime := model.regime

/-- Exact proof-free source constraint selected by a model and source token. -/
def selectedCausalDomainDefectFormationSourceConstraint
    (model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    CausalDomainDefectFormationSourceConstraint
      Description Transition Domain OrderParameter Assembly Obstruction
        Defect Regime Derivation where
  model := model
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

end CausalDomainDefectFormationModel

structure CausalDomainDefectFormationTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (Transition : Type uTransition)
    (Domain : Type uDomain)
    (OrderParameter : Type uOrderParameter)
    (Assembly : Type uAssembly)
    (Obstruction : Type uObstruction)
    (Defect : Type uDefect)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    CausalDomainDefectFormationModel
      Description Transition Domain OrderParameter Assembly Obstruction
        Defect Regime

structure CausalDomainDefectFormationWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (Transition : Type uTransition)
    (Domain : Type uDomain)
    (OrderParameter : Type uOrderParameter)
    (Assembly : Type uAssembly)
    (Obstruction : Type uObstruction)
    (Defect : Type uDefect)
    (Regime : Type uRegime) where
  world : World
  model :
    CausalDomainDefectFormationModel
      Description Transition Domain OrderParameter Assembly Obstruction
        Defect Regime

inductive CausalDomainDefectFormationClaim where
  | selectedDefectFormationSemantics
  | descriptionValid
  | orderedTransitionSelected
  | nontrivialDomainFamily
  | domainsBelongToTransition
  | localOrderParameterAssignmentSelected
  | separatedUncorrelatedChoices
  | independentDomainSetup
  | collectiveAssembly
  | topologicalObstructionCalculation
  | defectInterpretation
  | globalExtensionFails
  | obstructionOccurs
  | defectForms
  | routeApplicable
  | nonvacuousDefectFormation
  | establishedDefectFormation
deriving DecidableEq, Repr

structure CausalDomainDefectFormationInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (Transition : Type uTransition)
    (Domain : Type uDomain)
    (OrderParameter : Type uOrderParameter)
    (Assembly : Type uAssembly)
    (Obstruction : Type uObstruction)
    (Defect : Type uDefect)
    (Regime : Type uRegime) where
  theoryUsesDefectFormationModel :
    Theory →
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime →
      Prop
  defectFormationModelRepresentsWorld :
    CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime →
      World → Prop
  theoryClaim :
    Theory →
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime →
      CausalDomainDefectFormationClaim → Prop
  physicalClaim :
    World →
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime →
      CausalDomainDefectFormationClaim → Prop

/--
Neutral proposition-valued vocabulary for the repeated defect-formation
inference. Each client supplies the physical meaning of separation,
uncorrelated local choice, collective assembly, topological obstruction, and
defect production.
-/
structure CausalDomainDefectFormationContext
    (Description : Type uDescription)
    (Transition : Type uTransition)
    (Domain : Type uDomain)
    (OrderParameter : Type uOrderParameter)
    (Assembly : Type uAssembly)
    (Obstruction : Type uObstruction)
    (Defect : Type uDefect)
    (Regime : Type uRegime) where
  selectedDescription : Description
  selectedTransition : Transition
  selectedDomainFamily : Domain → Prop
  selectedLocalOrderParameter : Domain → OrderParameter
  selectedAssembly : Assembly
  selectedObstruction : Obstruction
  selectedDefect : Defect
  selectedRegime : Regime
  descriptionValidAt : Description → Regime → Prop
  orderedTransitionSelectedAt : Transition → Regime → Prop
  domainBelongsToTransitionAt : Domain → Transition → Regime → Prop
  domainsSufficientlySeparatedAt :
    Domain → Domain → Transition → Regime → Prop
  localOrderParameterAssignmentSelectedAt :
    (Domain → OrderParameter) → (Domain → Prop) → Transition → Regime → Prop
  orderParameterChoicesUncorrelatedAt :
    OrderParameter → OrderParameter → Transition → Regime → Prop
  domainsCollectivelyAssembleAt :
    (Domain → Prop) → (Domain → OrderParameter) →
      Assembly → Transition → Regime → Prop
  globalOrderParameterExtensionExistsAt :
    (Domain → Prop) → (Domain → OrderParameter) →
      Assembly → Transition → Regime → Prop
  topologicalObstructionAt :
    Obstruction → (Domain → Prop) → (Domain → OrderParameter) →
      Assembly → Transition → Regime → Prop
  assemblyProducesDefectAt :
    (Domain → Prop) → (Domain → OrderParameter) →
      Assembly → Obstruction → Defect → Transition → Regime → Prop

namespace CausalDomainDefectFormationContext

variable
  {Description : Type uDescription}
  {Transition : Type uTransition}
  {Domain : Type uDomain}
  {OrderParameter : Type uOrderParameter}
  {Assembly : Type uAssembly}
  {Obstruction : Type uObstruction}
  {Defect : Type uDefect}
  {Regime : Type uRegime}
  (context :
    CausalDomainDefectFormationContext
      Description Transition Domain OrderParameter Assembly Obstruction
        Defect Regime)

def modelAt
    (description : Description)
    (transition : Transition)
    (domainFamily : Domain → Prop)
    (localOrderParameter : Domain → OrderParameter)
    (assembly : Assembly)
    (obstruction : Obstruction)
    (defect : Defect)
    (regime : Regime) :
    CausalDomainDefectFormationModel
      Description Transition Domain OrderParameter Assembly Obstruction
        Defect Regime :=
  {
    description := description
    transition := transition
    domainFamily := domainFamily
    localOrderParameter := localOrderParameter
    assembly := assembly
    obstruction := obstruction
    defect := defect
    regime := regime
    descriptionValidAt := context.descriptionValidAt
    orderedTransitionSelectedAt := context.orderedTransitionSelectedAt
    domainBelongsToTransitionAt := context.domainBelongsToTransitionAt
    domainsSufficientlySeparatedAt :=
      context.domainsSufficientlySeparatedAt
    localOrderParameterAssignmentSelectedAt :=
      context.localOrderParameterAssignmentSelectedAt
    orderParameterChoicesUncorrelatedAt :=
      context.orderParameterChoicesUncorrelatedAt
    domainsCollectivelyAssembleAt :=
      context.domainsCollectivelyAssembleAt
    globalOrderParameterExtensionExistsAt :=
      context.globalOrderParameterExtensionExistsAt
    topologicalObstructionAt := context.topologicalObstructionAt
    assemblyProducesDefectAt := context.assemblyProducesDefectAt
  }

/--
The unique defect-formation model fixed by the context's eight selected
physical values and ten route-defining relation families.
-/
def selectedModel :
    CausalDomainDefectFormationModel
      Description Transition Domain OrderParameter Assembly Obstruction
        Defect Regime :=
  context.modelAt context.selectedDescription context.selectedTransition
    context.selectedDomainFamily context.selectedLocalOrderParameter
      context.selectedAssembly context.selectedObstruction
        context.selectedDefect context.selectedRegime

/--
Exact selected semantics is equality with the context-owned model, not a model
reconstructed from the candidate's own indices or functions.
-/
def SelectedDefectFormationSemanticsAt
    (model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime) : Prop :=
  model = context.selectedModel

def NontrivialDomainFamilyAt
    (_context :
      CausalDomainDefectFormationContext
        Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime)
    (model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction Defect Regime) :
    Prop :=
  ∃ left right,
    model.domainFamily left ∧
      model.domainFamily right ∧
        left ≠ right

def DomainsBelongToTransitionAt
    (_context :
      CausalDomainDefectFormationContext
        Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime)
    (model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction Defect Regime) :
    Prop :=
  ∀ domain,
    model.domainFamily domain →
      model.domainBelongsToTransitionAt
        domain model.transition model.regime

def LocalOrderParameterAssignmentSelectedAt
    (_context :
      CausalDomainDefectFormationContext
        Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime)
    (model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime) : Prop :=
  model.localOrderParameterAssignmentSelectedAt
    model.localOrderParameter model.domainFamily model.transition model.regime

def SeparatedUncorrelatedChoicesAt
    (_context :
      CausalDomainDefectFormationContext
        Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime)
    (model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction Defect Regime) :
    Prop :=
  ∀ left right,
    model.domainFamily left →
      model.domainFamily right →
        left ≠ right →
          model.domainsSufficientlySeparatedAt
              left right model.transition model.regime ∧
            model.orderParameterChoicesUncorrelatedAt
              (model.localOrderParameter left)
              (model.localOrderParameter right)
              model.transition model.regime

def IndependentDomainSetupAt
    (model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction Defect Regime) :
    Prop :=
  model.descriptionValidAt model.description model.regime ∧
    model.orderedTransitionSelectedAt model.transition model.regime ∧
      context.NontrivialDomainFamilyAt model ∧
        context.DomainsBelongToTransitionAt model ∧
          context.LocalOrderParameterAssignmentSelectedAt model ∧
            context.SeparatedUncorrelatedChoicesAt model

/--
The inhabited physical setup needed to ground the selected defect-formation
model. It fixes the context-owned model and a nontrivial family of domains in
the selected transition with the selected local order-parameter assignment
and separated uncorrelated choices. Collective assembly, nonextendibility,
topological obstruction, and defect production remain outside this setup.
-/
def SelectedDefectFormationSetupAt
    (model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime) : Prop :=
  context.SelectedDefectFormationSemanticsAt model ∧
    context.IndependentDomainSetupAt model

def CollectiveAssemblyAt
    (_context :
      CausalDomainDefectFormationContext
        Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime)
    (model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction Defect Regime) :
    Prop :=
  model.domainsCollectivelyAssembleAt
    model.domainFamily model.localOrderParameter model.assembly
      model.transition model.regime

/--
The topology remains an explicit paper-local calculation. Independent local
choices and collective assembly do not themselves prove an obstruction.
-/
def TopologicalObstructionCalculationAt
    (model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction Defect Regime) :
    Prop :=
  context.IndependentDomainSetupAt model →
    context.CollectiveAssemblyAt model →
      ¬model.globalOrderParameterExtensionExistsAt
          model.domainFamily model.localOrderParameter model.assembly
            model.transition model.regime ∧
        model.topologicalObstructionAt
          model.obstruction model.domainFamily model.localOrderParameter
            model.assembly model.transition model.regime

/--
Identifying a topological obstruction with a physical defect is a distinct
interpretive bridge. The topological calculation does not supply it.
-/
def DefectInterpretationAt
    (model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction Defect Regime) :
    Prop :=
  context.IndependentDomainSetupAt model →
    context.CollectiveAssemblyAt model →
      model.topologicalObstructionAt
          model.obstruction model.domainFamily model.localOrderParameter
            model.assembly model.transition model.regime →
        model.assemblyProducesDefectAt
          model.domainFamily model.localOrderParameter model.assembly
            model.obstruction model.defect model.transition model.regime

def TechnicalRouteApplicableAt
    (model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction Defect Regime) :
    Prop :=
  context.IndependentDomainSetupAt model ∧
    context.CollectiveAssemblyAt model ∧
      context.TopologicalObstructionCalculationAt model ∧
        context.DefectInterpretationAt model

def DefectFormationRouteApplicableAt
    (model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction Defect Regime) :
    Prop :=
  context.SelectedDefectFormationSemanticsAt model ∧
    context.TechnicalRouteApplicableAt model

/--
The direct stopping point of the shared route. The independent domain setup,
collective assembly, failed global extension, topological obstruction, and
formed defect all hold at one model rather than only behind the two
implication-valued paper-local bridges.
-/
def NonvacuousCausalDomainDefectFormationAt
    (model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime) : Prop :=
  context.IndependentDomainSetupAt model ∧
    context.CollectiveAssemblyAt model ∧
      ¬model.globalOrderParameterExtensionExistsAt
          model.domainFamily model.localOrderParameter model.assembly
            model.transition model.regime ∧
        model.topologicalObstructionAt
            model.obstruction model.domainFamily model.localOrderParameter
              model.assembly model.transition model.regime ∧
          model.assemblyProducesDefectAt
            model.domainFamily model.localOrderParameter model.assembly
              model.obstruction model.defect model.transition model.regime

/--
The output-led established result fixes the exact context-owned model and
records every realized setup and formation output directly. The
implication-valued topological calculation and interpretation remain
reconstructible derivation objects rather than stored evidence.
-/
def EstablishedCausalDomainDefectFormationAt
    (model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime) : Prop :=
  context.SelectedDefectFormationSemanticsAt model ∧
    context.NonvacuousCausalDomainDefectFormationAt model

theorem established_causal_domain_defect_formation_iff_selected_and_nonvacuous
    {model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime} :
    context.EstablishedCausalDomainDefectFormationAt model ↔
      context.SelectedDefectFormationSemanticsAt model ∧
        context.NonvacuousCausalDomainDefectFormationAt model := by
  rfl

/-!
The structural projection is deliberately route-bounded. A candidate
satisfies the selected constraint only through the exact independent-domain,
collective-assembly, topological-calculation, and physical-defect-
interpretation route. A topological obstruction without the last bridge is
therefore not yet an explanation of physical defect formation.
-/
def toStructuralExplanationContext
    (model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime) :
    StructuralExplanationContext
      (CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime)
      (DomainAssemblyObstructionConstraint
        Description Transition Domain OrderParameter Assembly Obstruction
          Regime)
      (CausalDomainDefectFormationPhenomenon Transition Defect Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedDomainAssemblyObstructionConstraint ∧
        regime = model.regime ∧
          context.DefectFormationRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedDefectFormationPhenomenon ∧
        regime = model.regime ∧
          candidate.assemblyProducesDefectAt
            candidate.domainFamily candidate.localOrderParameter
              candidate.assembly candidate.obstruction phenomenon.defect
                candidate.transition regime

def DirectStructuralDefectFormationExplanationAt
    (model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedDefectFormationPhenomenon model.regime

/-!
The source-sensitive projection keeps the same complete shared route and
formed-defect phenomenon while requiring one realized typed paper source.
Kibble's original protodomain topology and Guth's imported bubble-coalescence
use therefore remain distinct even when they realize the same neutral output.
-/
def toSourceStructuralExplanationContext
    (model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime)
      (CausalDomainDefectFormationSourceConstraint
        Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime Derivation)
      (CausalDomainDefectFormationPhenomenon Transition Defect Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedCausalDomainDefectFormationSourceConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedDomainAssemblyObstructionConstraint
                regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/-- Source-sensitive explanation by one typed paper-local route. -/
def SourceStructuralCausalDomainDefectFormationExplanationAt
    (model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedDefectFormationPhenomenon model.regime

def SharedClaimHoldsAt
    (model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction Defect Regime)
    (claim : CausalDomainDefectFormationClaim) : Prop :=
  match claim with
  | .selectedDefectFormationSemantics =>
      context.SelectedDefectFormationSemanticsAt model
  | .descriptionValid =>
      model.descriptionValidAt model.description model.regime
  | .orderedTransitionSelected =>
      model.orderedTransitionSelectedAt model.transition model.regime
  | .nontrivialDomainFamily =>
      context.NontrivialDomainFamilyAt model
  | .domainsBelongToTransition =>
      context.DomainsBelongToTransitionAt model
  | .localOrderParameterAssignmentSelected =>
      context.LocalOrderParameterAssignmentSelectedAt model
  | .separatedUncorrelatedChoices =>
      context.SeparatedUncorrelatedChoicesAt model
  | .independentDomainSetup =>
      context.IndependentDomainSetupAt model
  | .collectiveAssembly =>
      context.CollectiveAssemblyAt model
  | .topologicalObstructionCalculation =>
      context.TopologicalObstructionCalculationAt model
  | .defectInterpretation =>
      context.DefectInterpretationAt model
  | .globalExtensionFails =>
      ¬model.globalOrderParameterExtensionExistsAt
        model.domainFamily model.localOrderParameter model.assembly
          model.transition model.regime
  | .obstructionOccurs =>
      model.topologicalObstructionAt
        model.obstruction model.domainFamily model.localOrderParameter
          model.assembly model.transition model.regime
  | .defectForms =>
      model.assemblyProducesDefectAt
        model.domainFamily model.localOrderParameter model.assembly
          model.obstruction model.defect model.transition model.regime
  | .routeApplicable =>
      context.DefectFormationRouteApplicableAt model
  | .nonvacuousDefectFormation =>
      context.NonvacuousCausalDomainDefectFormationAt model
  | .establishedDefectFormation =>
      context.EstablishedCausalDomainDefectFormationAt model

def defectFormationTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction Defect Regime) :
    CausalDomainDefectFormationTheory
      Theory Description Transition Domain OrderParameter Assembly Obstruction Defect
        Regime :=
  ⟨theory, model⟩

def defectFormationWorldAt
    {World : Type uWorld}
    (world : World)
    (model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction Defect Regime) :
    CausalDomainDefectFormationWorld
      World Description Transition Domain OrderParameter Assembly Obstruction Defect
        Regime :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      CausalDomainDefectFormationInterpretation
        Theory World Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime) :
    TheoryModelContext
      (CausalDomainDefectFormationWorld
        World Description Transition Domain OrderParameter Assembly Obstruction Defect
          Regime)
      (CausalDomainDefectFormationTheory
        Theory Description Transition Domain OrderParameter Assembly Obstruction Defect
          Regime)
      (CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction Defect Regime)
      CausalDomainDefectFormationClaim Unit where
  modelOf model theory :=
    model = theory.model ∧
      context.SelectedDefectFormationSemanticsAt model ∧
        context.SelectedDefectFormationSetupAt model ∧
          interpretation.theoryUsesDefectFormationModel theory.theory model
  represents model world _ :=
    model = world.model ∧
      context.SelectedDefectFormationSemanticsAt model ∧
        context.SelectedDefectFormationSetupAt model ∧
          interpretation.defectFormationModelRepresentsWorld model world.world
  modelEntails model claim _ :=
    context.SelectedDefectFormationSemanticsAt model ∧
      context.SharedClaimHoldsAt model claim
  theoryEntails theory claim _ :=
    interpretation.theoryUsesDefectFormationModel
        theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _ :=
    interpretation.defectFormationModelRepresentsWorld
        world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      CausalDomainDefectFormationInterpretation
        Theory World Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime)
    (theory : Theory)
    (world : World)
    (model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction Defect Regime) :
    Prop :=
  (context.toTheoryModelContext interpretation
    |>.ModelConclusionsTransferToTheory
      model (defectFormationTheoryAt theory model) ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound
        model (defectFormationWorldAt world model) ())

def TheoryModelGroundedCausalDomainDefectFormationAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      CausalDomainDefectFormationInterpretation
        Theory World Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime)
    (theory : Theory)
    (world : World)
    (model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction Defect Regime) :
    Prop :=
  context.EstablishedCausalDomainDefectFormationAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_assembly_calculation_and_interpretation_make_route_applicable
    {model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction Defect Regime}
    (selected : context.SelectedDefectFormationSemanticsAt model)
    (setup : context.IndependentDomainSetupAt model)
    (assembly : context.CollectiveAssemblyAt model)
    (calculation : context.TopologicalObstructionCalculationAt model)
    (interpretation : context.DefectInterpretationAt model) :
    context.DefectFormationRouteApplicableAt model :=
  ⟨selected, setup, assembly, calculation, interpretation⟩

theorem applicable_route_establishes_causal_domain_defect_formation
    {model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction Defect Regime}
    (applicable : context.DefectFormationRouteApplicableAt model) :
    context.EstablishedCausalDomainDefectFormationAt model := by
  rcases applicable with
    ⟨selected, setup, assembly, calculation, interpretation⟩
  have obstruction := calculation setup assembly
  have defect := interpretation setup assembly obstruction.2
  exact
    ⟨selected, setup, assembly, obstruction.1, obstruction.2, defect⟩

/--
The complete selected domain-assembly route is a satisfied structural
constraint that necessitates formation of the selected physical defect.
-/
theorem applicable_route_realizes_structural_defect_formation_explanation
    {model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime}
    (applicable : context.DefectFormationRouteApplicableAt model) :
    context.DirectStructuralDefectFormationExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedDomainAssemblyObstructionConstraint
        model.selectedDefectFormationPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedRegime, candidateRoute⟩
    rcases candidateRoute with
      ⟨_selected, setup, assembly, calculation, interpretation⟩
    have obstruction := calculation setup assembly
    have defect := interpretation setup assembly obstruction.2
    exact ⟨rfl, rfl, rfl, defect⟩

/--
A realized paper source and the raw applicable route explain the selected
defect without consuming an established endpoint or ordinary explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_defect_formation_explanation
    {model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable : context.DefectFormationRouteApplicableAt model) :
    context.SourceStructuralCausalDomainDefectFormationExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    model
    (model.selectedCausalDomainDefectFormationSourceConstraint
      sourceDerivation derivationObtains)
    model.selectedDefectFormationPhenomenon model.regime
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, applicable⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceRegime, _sourceRealized,
        _sameCandidate, _ordinaryConstraint, _ordinaryRegime,
          candidateRoute⟩
    rcases candidateRoute with
      ⟨_selected, setup, assembly, calculation, interpretation⟩
    have obstruction := calculation setup assembly
    have defect := interpretation setup assembly obstruction.2
    exact ⟨rfl, rfl, rfl, defect⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem source_structural_defect_formation_explanation_exposes_derivation
    {model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralCausalDomainDefectFormationExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary domain-
assembly defect-formation explanation.
-/
theorem
    source_structural_defect_formation_explanation_entails_ordinary_explanation
    {model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralCausalDomainDefectFormationExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralDefectFormationExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have ordinarySatisfies := satisfies.2.2.2.2
  exact
    context.applicable_route_realizes_structural_defect_formation_explanation
      ordinarySatisfies.2.2.2

/-- Source-sensitive explanation entails the complete direct shared output. -/
theorem
    source_structural_defect_formation_explanation_entails_nonvacuous_formation
    {model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralCausalDomainDefectFormationExplanationAt
        model sourceDerivation derivationObtains) :
    context.NonvacuousCausalDomainDefectFormationAt model := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toSourceStructuralExplanationContext model
        sourceDerivation derivationObtains)
      model model.selectedDefectFormationPhenomenon model.regime explanation
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have route := satisfies.2.2.2.2.2.2.2
  rcases route with
    ⟨_selected, setup, assembly, calculation, _interpretation⟩
  have obstruction := calculation setup assembly
  exact
    ⟨setup, assembly, obstruction.1, obstruction.2, obtains.2.2.2⟩

/--
An established route exposes realized domain assembly, obstruction, and
defect formation directly, not only implication-valued calculations whose
setup premises could be absent.
-/
theorem established_formation_exhibits_nonvacuous_causal_domain_defect_formation
    {model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime}
    (established :
      context.EstablishedCausalDomainDefectFormationAt model) :
    context.NonvacuousCausalDomainDefectFormationAt model :=
  established.2

theorem established_formation_exposes_selected_semantics
    {model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction Defect Regime}
    (established :
      context.EstablishedCausalDomainDefectFormationAt model) :
    context.SelectedDefectFormationSemanticsAt model :=
  established.1

theorem established_formation_exposes_complete_route
    {model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction Defect Regime}
    (established :
      context.EstablishedCausalDomainDefectFormationAt model) :
    context.DefectFormationRouteApplicableAt model := by
  rcases established with
    ⟨selected, setup, assembly, noExtension, obstruction, defect⟩
  have calculation : context.TopologicalObstructionCalculationAt model :=
    fun _setup _assembly => ⟨noExtension, obstruction⟩
  have interpretation : context.DefectInterpretationAt model :=
    fun _setup _assembly _obstruction => defect
  exact ⟨selected, setup, assembly, calculation, interpretation⟩

/-- The output-led endpoint reconstructs the same structural explanation. -/
theorem established_formation_realizes_structural_defect_formation_explanation
    {model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime}
    (established :
      context.EstablishedCausalDomainDefectFormationAt model) :
    context.DirectStructuralDefectFormationExplanationAt model :=
  context.applicable_route_realizes_structural_defect_formation_explanation
    (context.established_formation_exposes_complete_route established)

theorem established_formation_exposes_independent_domains
    {model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction Defect Regime}
    (established :
      context.EstablishedCausalDomainDefectFormationAt model) :
    context.IndependentDomainSetupAt model :=
  established.2.1

theorem established_formation_exposes_local_order_parameter_assignment
    {model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime}
    (established :
      context.EstablishedCausalDomainDefectFormationAt model) :
    context.LocalOrderParameterAssignmentSelectedAt model :=
  established.2.1.2.2.2.2.1

theorem established_formation_exposes_obstruction_and_defect
    {model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction Defect Regime}
    (established :
      context.EstablishedCausalDomainDefectFormationAt model) :
    (¬model.globalOrderParameterExtensionExistsAt
        model.domainFamily model.localOrderParameter model.assembly
          model.transition model.regime) ∧
      model.topologicalObstructionAt
          model.obstruction model.domainFamily model.localOrderParameter
            model.assembly model.transition model.regime ∧
        model.assemblyProducesDefectAt
          model.domainFamily model.localOrderParameter model.assembly
            model.obstruction model.defect model.transition model.regime := by
  rcases established.2 with
    ⟨_setup, _assembly, noExtension, obstruction, defect⟩
  exact ⟨noExtension, obstruction, defect⟩

theorem established_formation_realizes_every_shared_claim
    (model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction Defect Regime)
    (established :
      context.EstablishedCausalDomainDefectFormationAt model) :
    ∀ claim, context.SharedClaimHoldsAt model claim := by
  have route := context.established_formation_exposes_complete_route established
  rcases established with
    ⟨selected, setup, assembly, noExtension, obstruction, defect⟩
  have calculation : context.TopologicalObstructionCalculationAt model :=
    fun _setup _assembly => ⟨noExtension, obstruction⟩
  have interpretation : context.DefectInterpretationAt model :=
    fun _setup _assembly _obstruction => defect
  have direct : context.NonvacuousCausalDomainDefectFormationAt model :=
    ⟨setup, assembly, noExtension, obstruction, defect⟩
  have establishedResult :
      context.EstablishedCausalDomainDefectFormationAt model :=
    ⟨selected, direct⟩
  intro claim
  cases claim with
  | selectedDefectFormationSemantics => exact selected
  | descriptionValid => exact setup.1
  | orderedTransitionSelected => exact setup.2.1
  | nontrivialDomainFamily => exact setup.2.2.1
  | domainsBelongToTransition => exact setup.2.2.2.1
  | localOrderParameterAssignmentSelected =>
      exact setup.2.2.2.2.1
  | separatedUncorrelatedChoices =>
      exact setup.2.2.2.2.2
  | independentDomainSetup => exact setup
  | collectiveAssembly => exact assembly
  | topologicalObstructionCalculation => exact calculation
  | defectInterpretation => exact interpretation
  | globalExtensionFails => exact noExtension
  | obstructionOccurs => exact obstruction
  | defectForms => exact defect
  | routeApplicable => exact route
  | nonvacuousDefectFormation => exact direct
  | establishedDefectFormation => exact establishedResult

/--
Ground the selected causal-domain model from an inhabited independent-domain
setup, paper-local model use, world representation, and explicit
claim-transfer bridges. Collective assembly, nonextendibility, the
topological obstruction, and defect production remain independent outputs.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      CausalDomainDefectFormationInterpretation
        Theory World Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime)
    (theory : Theory)
    (world : World)
    (model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction Defect Regime)
    (selected : context.SelectedDefectFormationSemanticsAt model)
    (setup : context.SelectedDefectFormationSetupAt model)
    (theoryUses :
      interpretation.theoryUsesDefectFormationModel theory model)
    (represents :
      interpretation.defectFormationModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.SharedClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.SharedClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  constructor
  · constructor
    · exact ⟨rfl, selected, setup, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selected, setup, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion.2⟩

theorem established_formation_and_grounding_establish_grounded_result
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      CausalDomainDefectFormationInterpretation
        Theory World Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime)
    {theory : Theory}
    {world : World}
    {model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction Defect Regime}
    (established :
      context.EstablishedCausalDomainDefectFormationAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedCausalDomainDefectFormationAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_formation_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      CausalDomainDefectFormationInterpretation
        Theory World Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime}
    {theory : Theory}
    {world : World}
    {model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction Defect Regime}
    (grounded :
      context.TheoryModelGroundedCausalDomainDefectFormationAt
        interpretation theory world model) :
    context.DefectFormationRouteApplicableAt model :=
  context.established_formation_exposes_complete_route grounded.1

theorem grounded_formation_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      CausalDomainDefectFormationInterpretation
        Theory World Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime}
    {theory : Theory}
    {world : World}
    {model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction Defect Regime}
    (grounded :
      context.TheoryModelGroundedCausalDomainDefectFormationAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_formation_transfers_every_claim_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      CausalDomainDefectFormationInterpretation
        Theory World Description Transition Domain OrderParameter Assembly Obstruction
          Defect Regime}
    {theory : Theory}
    {world : World}
    {model :
      CausalDomainDefectFormationModel
        Description Transition Domain OrderParameter Assembly Obstruction Defect Regime}
    (grounded :
      context.TheoryModelGroundedCausalDomainDefectFormationAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (defectFormationTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (defectFormationWorldAt world model) claim () := by
  intro claim
  have selected :=
    context.established_formation_exposes_selected_semantics grounded.1
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨selected,
      context.established_formation_realizes_every_shared_claim
        model grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (defectFormationTheoryAt theory model)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (defectFormationWorldAt world model)
        claim () modelConclusion grounded.2.2⟩

namespace Countermodels

inductive TestDomain where
  | firstDomain
  | secondDomain
  | exterior
deriving DecidableEq, Repr

/-- Only the two selected causal domains belong to the finite formation
witness; an exterior domain remains physically distinct and unselected. -/
def selectedCausalDomainFamily (domain : TestDomain) : Prop :=
  domain = .firstDomain ∨ domain = .secondDomain

def selectedCausalOrderParameter : TestDomain → Bool
  | .firstDomain => false
  | .secondDomain => true
  | .exterior => false

theorem selected_domain_family_retains_distinct_choices_and_excludes_exterior :
    selectedCausalDomainFamily .firstDomain ∧
      selectedCausalDomainFamily .secondDomain ∧
        selectedCausalOrderParameter .firstDomain ≠
            selectedCausalOrderParameter .secondDomain ∧
          ¬selectedCausalDomainFamily .exterior := by
  simp [selectedCausalDomainFamily, selectedCausalOrderParameter]

theorem selected_domains_have_uncorrelated_order_parameters
    (left right : TestDomain)
    (leftSelected : selectedCausalDomainFamily left)
    (rightSelected : selectedCausalDomainFamily right)
    (distinct : left ≠ right) :
    selectedCausalOrderParameter left ≠
      selectedCausalOrderParameter right := by
  cases left <;> cases right <;>
    simp_all [selectedCausalDomainFamily, selectedCausalOrderParameter]

def independentWithoutAssembly :
    CausalDomainDefectFormationContext
      Unit Unit TestDomain Bool Unit Unit Unit Unit where
  selectedDescription := ()
  selectedTransition := ()
  selectedDomainFamily := selectedCausalDomainFamily
  selectedLocalOrderParameter := selectedCausalOrderParameter
  selectedAssembly := ()
  selectedObstruction := ()
  selectedDefect := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => True
  orderedTransitionSelectedAt := fun _ _ => True
  domainBelongsToTransitionAt :=
    fun domain _ _ => selectedCausalDomainFamily domain
  domainsSufficientlySeparatedAt := fun left right _ _ => left ≠ right
  localOrderParameterAssignmentSelectedAt := fun _ _ _ _ => True
  orderParameterChoicesUncorrelatedAt := fun left right _ _ => left ≠ right
  domainsCollectivelyAssembleAt := fun _ _ _ _ _ => False
  globalOrderParameterExtensionExistsAt := fun _ _ _ _ _ => False
  topologicalObstructionAt := fun _ _ _ _ _ _ => False
  assemblyProducesDefectAt := fun _ _ _ _ _ _ _ => False

def independentWithoutAssemblyModel :
    CausalDomainDefectFormationModel
      Unit Unit TestDomain Bool Unit Unit Unit Unit :=
  independentWithoutAssembly.selectedModel

theorem independent_domains_do_not_supply_collective_assembly :
    independentWithoutAssembly.IndependentDomainSetupAt
        independentWithoutAssemblyModel ∧
      ¬independentWithoutAssembly.CollectiveAssemblyAt
        independentWithoutAssemblyModel := by
  constructor
  · exact
      ⟨trivial, trivial,
        ⟨.firstDomain, .secondDomain, Or.inl rfl, Or.inr rfl, by decide⟩,
        (fun _ selected => selected),
        trivial,
        (fun left right leftSelected rightSelected distinct =>
          ⟨distinct,
            selected_domains_have_uncorrelated_order_parameters
              left right leftSelected rightSelected distinct⟩)⟩
  · exact id

def assemblyWithoutObstruction :
    CausalDomainDefectFormationContext
      Unit Unit TestDomain Bool Unit Unit Unit Unit where
  selectedDescription := ()
  selectedTransition := ()
  selectedDomainFamily := selectedCausalDomainFamily
  selectedLocalOrderParameter := selectedCausalOrderParameter
  selectedAssembly := ()
  selectedObstruction := ()
  selectedDefect := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => True
  orderedTransitionSelectedAt := fun _ _ => True
  domainBelongsToTransitionAt :=
    fun domain _ _ => selectedCausalDomainFamily domain
  domainsSufficientlySeparatedAt := fun left right _ _ => left ≠ right
  localOrderParameterAssignmentSelectedAt := fun _ _ _ _ => True
  orderParameterChoicesUncorrelatedAt := fun left right _ _ => left ≠ right
  domainsCollectivelyAssembleAt := fun _ _ _ _ _ => True
  globalOrderParameterExtensionExistsAt := fun _ _ _ _ _ => True
  topologicalObstructionAt := fun _ _ _ _ _ _ => False
  assemblyProducesDefectAt := fun _ _ _ _ _ _ _ => True

def assemblyWithoutObstructionModel :
    CausalDomainDefectFormationModel
      Unit Unit TestDomain Bool Unit Unit Unit Unit :=
  assemblyWithoutObstruction.selectedModel

theorem collective_assembly_does_not_supply_topological_obstruction :
    assemblyWithoutObstruction.IndependentDomainSetupAt
        assemblyWithoutObstructionModel ∧
      assemblyWithoutObstruction.CollectiveAssemblyAt
        assemblyWithoutObstructionModel ∧
      ¬assemblyWithoutObstruction.TopologicalObstructionCalculationAt
        assemblyWithoutObstructionModel := by
  refine
    ⟨⟨trivial, trivial,
        ⟨.firstDomain, .secondDomain, Or.inl rfl, Or.inr rfl, by decide⟩,
        (fun _ selected => selected),
        trivial,
        (fun left right leftSelected rightSelected distinct =>
          ⟨distinct,
            selected_domains_have_uncorrelated_order_parameters
              left right leftSelected rightSelected distinct⟩)⟩,
      trivial, ?_⟩
  intro calculation
  exact
    (calculation
      ⟨trivial, trivial,
        ⟨.firstDomain, .secondDomain, Or.inl rfl, Or.inr rfl, by decide⟩,
        (fun _ selected => selected),
        trivial,
        (fun left right leftSelected rightSelected distinct =>
          ⟨distinct,
            selected_domains_have_uncorrelated_order_parameters
              left right leftSelected rightSelected distinct⟩)⟩
      trivial).1 trivial

/--
Even a declared selected-defect output does not reconstruct the omitted
global-extension failure and topological-obstruction route.
-/
theorem
    defect_output_without_topological_route_does_not_structurally_explain_formation :
    ((assemblyWithoutObstruction.toStructuralExplanationContext
        assemblyWithoutObstructionModel)
      |>.phenomenonObtains assemblyWithoutObstructionModel
        assemblyWithoutObstructionModel.selectedDefectFormationPhenomenon
          assemblyWithoutObstructionModel.regime) ∧
      ¬assemblyWithoutObstruction.DirectStructuralDefectFormationExplanationAt
        assemblyWithoutObstructionModel := by
  constructor
  · exact ⟨rfl, rfl, rfl, trivial⟩
  · intro explanation
    rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
    have route := satisfies.2.2.2
    have calculation := route.2.2.2.1
    exact
      collective_assembly_does_not_supply_topological_obstruction.2.2
        calculation

def obstructionWithoutInterpretation :
    CausalDomainDefectFormationContext
      Unit Unit TestDomain Bool Unit Unit Unit Unit where
  selectedDescription := ()
  selectedTransition := ()
  selectedDomainFamily := selectedCausalDomainFamily
  selectedLocalOrderParameter := selectedCausalOrderParameter
  selectedAssembly := ()
  selectedObstruction := ()
  selectedDefect := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => True
  orderedTransitionSelectedAt := fun _ _ => True
  domainBelongsToTransitionAt :=
    fun domain _ _ => selectedCausalDomainFamily domain
  domainsSufficientlySeparatedAt := fun left right _ _ => left ≠ right
  localOrderParameterAssignmentSelectedAt := fun _ _ _ _ => True
  orderParameterChoicesUncorrelatedAt := fun left right _ _ => left ≠ right
  domainsCollectivelyAssembleAt := fun _ _ _ _ _ => True
  globalOrderParameterExtensionExistsAt := fun _ _ _ _ _ => False
  topologicalObstructionAt := fun _ _ _ _ _ _ => True
  assemblyProducesDefectAt := fun _ _ _ _ _ _ _ => False

def obstructionWithoutInterpretationModel :
    CausalDomainDefectFormationModel
      Unit Unit TestDomain Bool Unit Unit Unit Unit :=
  obstructionWithoutInterpretation.selectedModel

theorem topological_obstruction_does_not_by_itself_form_a_defect :
    obstructionWithoutInterpretation.TopologicalObstructionCalculationAt
        obstructionWithoutInterpretationModel ∧
      ¬obstructionWithoutInterpretation.DefectInterpretationAt
        obstructionWithoutInterpretationModel := by
  constructor
  · intro _ _
    exact ⟨id, trivial⟩
  · intro interpretation
    exact
      interpretation
        ⟨trivial, trivial,
          ⟨.firstDomain, .secondDomain, Or.inl rfl, Or.inr rfl, by decide⟩,
          (fun _ selected => selected),
          trivial,
          (fun left right leftSelected rightSelected distinct =>
            ⟨distinct,
              selected_domains_have_uncorrelated_order_parameters
                left right leftSelected rightSelected distinct⟩)⟩
        trivial trivial

/--
Even a calculated obstruction does not structurally explain a physical defect
when the paper-local obstruction-to-defect interpretation is absent.
-/
theorem
    topological_obstruction_without_interpretation_does_not_structurally_explain_defect_formation :
    obstructionWithoutInterpretation.TopologicalObstructionCalculationAt
        obstructionWithoutInterpretationModel ∧
      ¬obstructionWithoutInterpretation.DefectInterpretationAt
          obstructionWithoutInterpretationModel ∧
        ¬(obstructionWithoutInterpretation
          |>.DirectStructuralDefectFormationExplanationAt
            obstructionWithoutInterpretationModel) := by
  refine
    ⟨topological_obstruction_does_not_by_itself_form_a_defect.1,
      topological_obstruction_does_not_by_itself_form_a_defect.2, ?_⟩
  intro explanation
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (obstructionWithoutInterpretation.toStructuralExplanationContext
        obstructionWithoutInterpretationModel)
      obstructionWithoutInterpretationModel
      obstructionWithoutInterpretationModel.selectedDefectFormationPhenomenon
      obstructionWithoutInterpretationModel.regime explanation
  exact obtains.2.2.2

def vacuousCalculationsWithoutSetup :
    CausalDomainDefectFormationContext
      Unit Unit TestDomain Bool Unit Unit Unit Unit where
  selectedDescription := ()
  selectedTransition := ()
  selectedDomainFamily := selectedCausalDomainFamily
  selectedLocalOrderParameter := selectedCausalOrderParameter
  selectedAssembly := ()
  selectedObstruction := ()
  selectedDefect := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => False
  orderedTransitionSelectedAt := fun _ _ => False
  domainBelongsToTransitionAt := fun _ _ _ => False
  domainsSufficientlySeparatedAt := fun _ _ _ _ => False
  localOrderParameterAssignmentSelectedAt := fun _ _ _ _ => False
  orderParameterChoicesUncorrelatedAt := fun _ _ _ _ => False
  domainsCollectivelyAssembleAt := fun _ _ _ _ _ => True
  globalOrderParameterExtensionExistsAt := fun _ _ _ _ _ => False
  topologicalObstructionAt := fun _ _ _ _ _ _ => True
  assemblyProducesDefectAt := fun _ _ _ _ _ _ _ => True

def vacuousCalculationsWithoutSetupModel :
    CausalDomainDefectFormationModel
      Unit Unit TestDomain Bool Unit Unit Unit Unit :=
  vacuousCalculationsWithoutSetup.selectedModel

theorem implication_valued_calculations_without_setup_are_not_applicable :
    vacuousCalculationsWithoutSetup.TopologicalObstructionCalculationAt
        vacuousCalculationsWithoutSetupModel ∧
      vacuousCalculationsWithoutSetup.DefectInterpretationAt
        vacuousCalculationsWithoutSetupModel ∧
      ¬vacuousCalculationsWithoutSetup.DefectFormationRouteApplicableAt
        vacuousCalculationsWithoutSetupModel := by
  refine ⟨?_, ?_, ?_⟩
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact False.elim setup.1
  · intro route
    exact route.2.1.1

theorem
    implication_valued_calculations_without_setup_are_not_directly_nonvacuous :
    vacuousCalculationsWithoutSetup.TopologicalObstructionCalculationAt
        vacuousCalculationsWithoutSetupModel ∧
      vacuousCalculationsWithoutSetup.DefectInterpretationAt
        vacuousCalculationsWithoutSetupModel ∧
      ¬vacuousCalculationsWithoutSetup.NonvacuousCausalDomainDefectFormationAt
          vacuousCalculationsWithoutSetupModel ∧
        ¬vacuousCalculationsWithoutSetup.EstablishedCausalDomainDefectFormationAt
          vacuousCalculationsWithoutSetupModel := by
  refine
    ⟨implication_valued_calculations_without_setup_are_not_applicable.1,
      implication_valued_calculations_without_setup_are_not_applicable.2.1,
      ?_, ?_⟩
  · intro direct
    exact False.elim direct.1.1
  · intro established
    exact False.elim established.2.1.1

def completedFormation :
    CausalDomainDefectFormationContext
      Unit Unit TestDomain Bool Unit Unit Unit Unit where
  selectedDescription := ()
  selectedTransition := ()
  selectedDomainFamily := selectedCausalDomainFamily
  selectedLocalOrderParameter := selectedCausalOrderParameter
  selectedAssembly := ()
  selectedObstruction := ()
  selectedDefect := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => True
  orderedTransitionSelectedAt := fun _ _ => True
  domainBelongsToTransitionAt :=
    fun domain _ _ => selectedCausalDomainFamily domain
  domainsSufficientlySeparatedAt := fun left right _ _ => left ≠ right
  localOrderParameterAssignmentSelectedAt := fun _ _ _ _ => True
  orderParameterChoicesUncorrelatedAt := fun left right _ _ => left ≠ right
  domainsCollectivelyAssembleAt := fun _ _ _ _ _ => True
  globalOrderParameterExtensionExistsAt := fun _ _ _ _ _ => False
  topologicalObstructionAt := fun _ _ _ _ _ _ => True
  assemblyProducesDefectAt := fun _ _ _ _ _ _ _ => True

def completedFormationModel :
    CausalDomainDefectFormationModel
      Unit Unit TestDomain Bool Unit Unit Unit Unit :=
  completedFormation.selectedModel

/-- The complete finite route, constructed from raw setup and calculations. -/
def completedFormationRoute :
    completedFormation.DefectFormationRouteApplicableAt
      completedFormationModel :=
  ⟨rfl,
    ⟨trivial, trivial,
      ⟨.firstDomain, .secondDomain, Or.inl rfl, Or.inr rfl, by decide⟩,
      (fun _ selected => selected),
      trivial,
      (fun left right leftSelected rightSelected distinct =>
        ⟨distinct,
          selected_domains_have_uncorrelated_order_parameters
            left right leftSelected rightSelected distinct⟩)⟩,
    trivial,
    (fun _ _ => ⟨id, trivial⟩),
    (fun _ _ _ => trivial)⟩

theorem completed_route_establishes_defect_formation :
    completedFormation.EstablishedCausalDomainDefectFormationAt
      completedFormationModel := by
  exact
    completedFormation
      |>.applicable_route_establishes_causal_domain_defect_formation
      completedFormationRoute

theorem completed_route_realizes_structural_defect_formation_explanation :
    completedFormation.DirectStructuralDefectFormationExplanationAt
      completedFormationModel :=
  completedFormation
    |>.applicable_route_realizes_structural_defect_formation_explanation
      completedFormationRoute

/--
A complete route, established formation, ordinary explanation, and formed
defect do not manufacture a paper-local causal-domain derivation.
-/
theorem
    complete_route_and_ordinary_explanation_without_source_derivation_have_no_source_structural_defect_formation_explanation :
    completedFormation.EstablishedCausalDomainDefectFormationAt
        completedFormationModel ∧
      completedFormation.DefectFormationRouteApplicableAt
          completedFormationModel ∧
        completedFormation.DirectStructuralDefectFormationExplanationAt
            completedFormationModel ∧
          ((completedFormation.toSourceStructuralExplanationContext
              completedFormationModel () (fun _ : Unit => False))
            |>.phenomenonObtains completedFormationModel
              completedFormationModel.selectedDefectFormationPhenomenon
                completedFormationModel.regime) ∧
            ¬(completedFormation
              |>.SourceStructuralCausalDomainDefectFormationExplanationAt
                completedFormationModel () (fun _ : Unit => False)) := by
  have phenomenon :
      (completedFormation.toSourceStructuralExplanationContext
          completedFormationModel () (fun _ : Unit => False))
        |>.phenomenonObtains completedFormationModel
          completedFormationModel.selectedDefectFormationPhenomenon
            completedFormationModel.regime := by
    exact
      structural_explanation_entails_explained_phenomenon
        (completedFormation.toStructuralExplanationContext
          completedFormationModel)
        completedFormationModel
          completedFormationModel.selectedDefectFormationPhenomenon
            completedFormationModel.regime
              completed_route_realizes_structural_defect_formation_explanation
  refine
    ⟨completed_route_establishes_defect_formation,
      completedFormationRoute,
      completed_route_realizes_structural_defect_formation_explanation,
      phenomenon, ?_⟩
  intro sourceExplanation
  rcases sourceExplanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

def collapsedDomainOrderParameter (_ : TestDomain) : Bool :=
  true

def assignmentSensitive :
    CausalDomainDefectFormationContext
      Unit Unit TestDomain Bool Unit Unit Unit Unit where
  selectedDescription := ()
  selectedTransition := ()
  selectedDomainFamily := selectedCausalDomainFamily
  selectedLocalOrderParameter := selectedCausalOrderParameter
  selectedAssembly := ()
  selectedObstruction := ()
  selectedDefect := ()
  selectedRegime := ()
  descriptionValidAt := fun _ _ => True
  orderedTransitionSelectedAt := fun _ _ => True
  domainBelongsToTransitionAt :=
    fun domain _ _ => selectedCausalDomainFamily domain
  domainsSufficientlySeparatedAt := fun left right _ _ => left ≠ right
  localOrderParameterAssignmentSelectedAt :=
    fun assignment _ _ _ => assignment = selectedCausalOrderParameter
  orderParameterChoicesUncorrelatedAt := fun left right _ _ => left ≠ right
  domainsCollectivelyAssembleAt := fun _ _ _ _ _ => True
  globalOrderParameterExtensionExistsAt := fun _ _ _ _ _ => False
  topologicalObstructionAt := fun _ _ _ _ _ _ => True
  assemblyProducesDefectAt := fun _ _ _ _ _ _ _ => True

def selectedOrderParameterModel :
    CausalDomainDefectFormationModel
      Unit Unit TestDomain Bool Unit Unit Unit Unit :=
  assignmentSensitive.selectedModel

def collapsedOrderParameterModel :
    CausalDomainDefectFormationModel
      Unit Unit TestDomain Bool Unit Unit Unit Unit :=
  assignmentSensitive.modelAt
    () () selectedCausalDomainFamily collapsedDomainOrderParameter () () () ()

theorem the_selected_local_order_parameter_assignment_is_not_semantically_inert :
    assignmentSensitive.EstablishedCausalDomainDefectFormationAt
        selectedOrderParameterModel ∧
      ¬assignmentSensitive.EstablishedCausalDomainDefectFormationAt
        collapsedOrderParameterModel := by
  have setup :
      assignmentSensitive.IndependentDomainSetupAt
        selectedOrderParameterModel :=
    ⟨trivial, trivial,
      ⟨.firstDomain, .secondDomain, Or.inl rfl, Or.inr rfl, by decide⟩,
      (fun _ selected => selected), rfl,
      (fun left right leftSelected rightSelected distinct =>
        ⟨distinct,
          selected_domains_have_uncorrelated_order_parameters
            left right leftSelected rightSelected distinct⟩)⟩
  have applicable :
      assignmentSensitive.DefectFormationRouteApplicableAt
        selectedOrderParameterModel :=
    ⟨rfl, setup, trivial,
      (fun _ _ => ⟨id, trivial⟩),
      (fun _ _ _ => trivial)⟩
  constructor
  · exact
      assignmentSensitive
        |>.applicable_route_establishes_causal_domain_defect_formation
          applicable
  · intro established
    have selected :=
      established.2.1.2.2.2.2.1
    have atFirstDomain := congrFun selected .firstDomain
    exact
      (by decide :
        collapsedDomainOrderParameter .firstDomain ≠
          selectedCausalOrderParameter .firstDomain) atFirstDomain

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def rejectingInterpretation :
    CausalDomainDefectFormationInterpretation
      TestTheory TestWorld Unit Unit TestDomain Bool Unit Unit Unit Unit where
  theoryUsesDefectFormationModel := fun _ _ => True
  defectFormationModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    match claim with
    | .defectForms => False
    | _ => True
  physicalClaim := fun _ _ _ => True

theorem a_completed_route_does_not_supply_theory_model_grounding :
    completedFormation.EstablishedCausalDomainDefectFormationAt
        completedFormationModel ∧
      ¬completedFormation.TheoryModelGroundingAt
        rejectingInterpretation .selected .selected completedFormationModel := by
  refine ⟨completed_route_establishes_defect_formation, ?_⟩
  intro grounding
  have modelConclusion :
      (completedFormation.toTheoryModelContext rejectingInterpretation)
        |>.modelEntails completedFormationModel .defectForms () :=
    ⟨rfl, trivial⟩
  exact (grounding.1.2 .defectForms modelConclusion).2

def allClaimsDeclaredTrue :
    CausalDomainDefectFormationInterpretation
      TestTheory TestWorld Unit Unit TestDomain Bool Unit Unit Unit Unit where
  theoryUsesDefectFormationModel := fun _ _ => True
  defectFormationModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def declaredGroundingWithoutDefectFormationRoute :
    independentWithoutAssembly.TheoryModelGroundingAt
      allClaimsDeclaredTrue .selected .selected
        independentWithoutAssemblyModel := by
  apply
    independentWithoutAssembly
      |>.theory_model_inputs_establish_grounding
        allClaimsDeclaredTrue .selected .selected
          independentWithoutAssemblyModel
  · trivial
  · exact
      ⟨rfl, independent_domains_do_not_supply_collective_assembly.1⟩
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_defect_formation_route :
    independentWithoutAssembly.TheoryModelGroundingAt
        allClaimsDeclaredTrue .selected .selected
          independentWithoutAssemblyModel ∧
      ¬independentWithoutAssembly.DefectFormationRouteApplicableAt
        independentWithoutAssemblyModel := by
  refine ⟨declaredGroundingWithoutDefectFormationRoute, ?_⟩
  intro route
  exact
    (independent_domains_do_not_supply_collective_assembly).2
      route.2.2.1

theorem
    setup_bounded_grounding_does_not_exhibit_nonvacuous_defect_formation :
    independentWithoutAssembly.TheoryModelGroundingAt
        allClaimsDeclaredTrue .selected .selected
          independentWithoutAssemblyModel ∧
      ¬independentWithoutAssembly.NonvacuousCausalDomainDefectFormationAt
          independentWithoutAssemblyModel ∧
        ¬independentWithoutAssembly.EstablishedCausalDomainDefectFormationAt
          independentWithoutAssemblyModel := by
  refine ⟨declaredGroundingWithoutDefectFormationRoute, ?_, ?_⟩
  · intro direct
    exact
      independent_domains_do_not_supply_collective_assembly.2 direct.2.1
  · intro established
    exact
      independent_domains_do_not_supply_collective_assembly.2
        established.2.2.1

theorem theory_and_world_claims_do_not_reconstruct_the_technical_route :
    (∀ claim,
      (independentWithoutAssembly.toTheoryModelContext
        allClaimsDeclaredTrue).theoryEntails
          (defectFormationTheoryAt
            TestTheory.selected independentWithoutAssemblyModel)
          claim () ∧
        (independentWithoutAssembly.toTheoryModelContext
          allClaimsDeclaredTrue).trueIn
            (defectFormationWorldAt
              TestWorld.selected independentWithoutAssemblyModel)
            claim ()) ∧
      ¬independentWithoutAssembly.DefectFormationRouteApplicableAt
        independentWithoutAssemblyModel := by
  constructor
  · intro claim
    exact ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
  · intro route
    exact
      (independent_domains_do_not_supply_collective_assembly).2
        route.2.2.1

def selectedSemanticsContext :
    CausalDomainDefectFormationContext
      Bool Bool Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedTransition := false
  selectedDomainFamily := fun _ => False
  selectedLocalOrderParameter := id
  selectedAssembly := false
  selectedObstruction := false
  selectedDefect := false
  selectedRegime := false
  descriptionValidAt := fun _ _ => False
  orderedTransitionSelectedAt := fun _ _ => False
  domainBelongsToTransitionAt := fun _ _ _ => False
  domainsSufficientlySeparatedAt := fun _ _ _ _ => False
  localOrderParameterAssignmentSelectedAt := fun _ _ _ _ => False
  orderParameterChoicesUncorrelatedAt := fun _ _ _ _ => False
  domainsCollectivelyAssembleAt := fun _ _ _ _ _ => False
  globalOrderParameterExtensionExistsAt := fun _ _ _ _ _ => False
  topologicalObstructionAt := fun _ _ _ _ _ _ => False
  assemblyProducesDefectAt := fun _ _ _ _ _ _ _ => False

def selectedDomainFamily (_ : Bool) : Prop :=
  False

def selectedLocalOrderParameter : Bool → Bool :=
  id

def selectedSemanticsModel :
    CausalDomainDefectFormationModel
      Bool Bool Bool Bool Bool Bool Bool Bool :=
  selectedSemanticsContext.selectedModel

def changedDescriptionModel :
    CausalDomainDefectFormationModel
      Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with description := true }

def changedTransitionModel :
    CausalDomainDefectFormationModel
      Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with transition := true }

def changedDomainFamilyModel :
    CausalDomainDefectFormationModel
      Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with domainFamily := fun _ => True }

def changedLocalOrderParameterModel :
    CausalDomainDefectFormationModel
      Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with localOrderParameter := fun _ => true }

def changedAssemblyModel :
    CausalDomainDefectFormationModel
      Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with assembly := true }

def changedObstructionModel :
    CausalDomainDefectFormationModel
      Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with obstruction := true }

def changedDefectModel :
    CausalDomainDefectFormationModel
      Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with defect := true }

def changedRegimeModel :
    CausalDomainDefectFormationModel
      Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with regime := true }

def changedDescriptionValidityModel :
    CausalDomainDefectFormationModel
      Bool Bool Bool Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with descriptionValidAt := fun _ _ => True }

def changedOrderedTransitionSelectionModel :
    CausalDomainDefectFormationModel
      Bool Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    orderedTransitionSelectedAt := fun _ _ => True
  }

def changedDomainMembershipModel :
    CausalDomainDefectFormationModel
      Bool Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    domainBelongsToTransitionAt := fun _ _ _ => True
  }

def changedDomainSeparationModel :
    CausalDomainDefectFormationModel
      Bool Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    domainsSufficientlySeparatedAt := fun _ _ _ _ => True
  }

def changedAssignmentSelectionModel :
    CausalDomainDefectFormationModel
      Bool Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    localOrderParameterAssignmentSelectedAt := fun _ _ _ _ => True
  }

def changedUncorrelatedChoicesModel :
    CausalDomainDefectFormationModel
      Bool Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    orderParameterChoicesUncorrelatedAt := fun _ _ _ _ => True
  }

def changedCollectiveAssemblyModel :
    CausalDomainDefectFormationModel
      Bool Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    domainsCollectivelyAssembleAt := fun _ _ _ _ _ => True
  }

def changedGlobalExtensionModel :
    CausalDomainDefectFormationModel
      Bool Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    globalOrderParameterExtensionExistsAt := fun _ _ _ _ _ => True
  }

def changedTopologicalObstructionModel :
    CausalDomainDefectFormationModel
      Bool Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    topologicalObstructionAt := fun _ _ _ _ _ _ => True
  }

def changedDefectProductionModel :
    CausalDomainDefectFormationModel
      Bool Bool Bool Bool Bool Bool Bool Bool :=
  {
    selectedSemanticsModel with
    assemblyProducesDefectAt := fun _ _ _ _ _ _ _ => True
  }

theorem all_eight_selected_defect_formation_indices_are_observable :
    selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        changedDescriptionModel) ∧
      (¬selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        changedTransitionModel) ∧
      (¬selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        changedDomainFamilyModel) ∧
      (¬selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        changedLocalOrderParameterModel) ∧
      (¬selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        changedAssemblyModel) ∧
      (¬selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        changedObstructionModel) ∧
      (¬selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        changedDefectModel) ∧
      ¬selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        changedRegimeModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg (fun model => model.description) selected
    simp [changedDescriptionModel, selectedSemanticsModel, selectedModel,
      selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.transition) selected
    simp [changedTransitionModel, selectedSemanticsModel, selectedModel,
      selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.domainFamily false) selected
    simp [changedDomainFamilyModel, selectedSemanticsModel, selectedModel,
      selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.localOrderParameter false) selected
    simp [changedLocalOrderParameterModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.assembly) selected
    simp [changedAssemblyModel, selectedSemanticsModel, selectedModel,
      selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.obstruction) selected
    simp [changedObstructionModel, selectedSemanticsModel, selectedModel,
      selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.defect) selected
    simp [changedDefectModel, selectedSemanticsModel, selectedModel,
      selectedSemanticsContext, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.regime) selected
    simp [changedRegimeModel, selectedSemanticsModel, selectedModel,
      selectedSemanticsContext, modelAt] at changed

theorem all_ten_defect_formation_relation_families_are_observable :
    (¬selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        changedDescriptionValidityModel) ∧
      (¬selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        changedOrderedTransitionSelectionModel) ∧
      (¬selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        changedDomainMembershipModel) ∧
      (¬selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        changedDomainSeparationModel) ∧
      (¬selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        changedAssignmentSelectionModel) ∧
      (¬selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        changedUncorrelatedChoicesModel) ∧
      (¬selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        changedCollectiveAssemblyModel) ∧
      (¬selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        changedGlobalExtensionModel) ∧
      (¬selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        changedTopologicalObstructionModel) ∧
      ¬selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        changedDefectProductionModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have atFalse :=
      congrArg (fun model => model.descriptionValidAt false false) selected
    simp [changedDescriptionValidityModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.orderedTransitionSelectedAt false false)
        selected
    simp [changedOrderedTransitionSelectionModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.domainBelongsToTransitionAt false false false)
        selected
    simp [changedDomainMembershipModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.domainsSufficientlySeparatedAt
            false false false false)
        selected
    simp [changedDomainSeparationModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.localOrderParameterAssignmentSelectedAt
            selectedLocalOrderParameter selectedDomainFamily false false)
        selected
    simp [changedAssignmentSelectionModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.orderParameterChoicesUncorrelatedAt
            false false false false)
        selected
    simp [changedUncorrelatedChoicesModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.domainsCollectivelyAssembleAt
            selectedDomainFamily selectedLocalOrderParameter
              false false false)
        selected
    simp [changedCollectiveAssemblyModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.globalOrderParameterExtensionExistsAt
            selectedDomainFamily selectedLocalOrderParameter
              false false false)
        selected
    simp [changedGlobalExtensionModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.topologicalObstructionAt
            false selectedDomainFamily selectedLocalOrderParameter
              false false false)
        selected
    simp [changedTopologicalObstructionModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model =>
          model.assemblyProducesDefectAt
            selectedDomainFamily selectedLocalOrderParameter
              false false false false false)
        selected
    simp [changedDefectProductionModel, selectedSemanticsModel,
      selectedModel, selectedSemanticsContext, modelAt] at atFalse

theorem selected_defect_formation_indices_and_relations_are_not_semantically_inert :
    (selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        changedDescriptionModel) ∧
      (¬selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        changedTransitionModel) ∧
      (¬selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        changedDomainFamilyModel) ∧
      (¬selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        changedLocalOrderParameterModel) ∧
      (¬selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        changedAssemblyModel) ∧
      (¬selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        changedObstructionModel) ∧
      (¬selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        changedDefectModel) ∧
      ¬selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        changedRegimeModel) ∧
    ((¬selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        changedDescriptionValidityModel) ∧
      (¬selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        changedOrderedTransitionSelectionModel) ∧
      (¬selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        changedDomainMembershipModel) ∧
      (¬selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        changedDomainSeparationModel) ∧
      (¬selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        changedAssignmentSelectionModel) ∧
      (¬selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        changedUncorrelatedChoicesModel) ∧
      (¬selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        changedCollectiveAssemblyModel) ∧
      (¬selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        changedGlobalExtensionModel) ∧
      (¬selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        changedTopologicalObstructionModel) ∧
      ¬selectedSemanticsContext.SelectedDefectFormationSemanticsAt
        changedDefectProductionModel) :=
  ⟨all_eight_selected_defect_formation_indices_are_observable,
    all_ten_defect_formation_relation_families_are_observable⟩

def directDomainFamily (_ : Bool) : Prop :=
  True

def directLocalOrderParameter : Bool → Bool :=
  id

def directDefectFormationContext :
    CausalDomainDefectFormationContext
      Bool Bool Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedTransition := false
  selectedDomainFamily := directDomainFamily
  selectedLocalOrderParameter := directLocalOrderParameter
  selectedAssembly := false
  selectedObstruction := false
  selectedDefect := false
  selectedRegime := false
  descriptionValidAt := fun description regime =>
    description = false ∧ regime = false
  orderedTransitionSelectedAt := fun transition regime =>
    transition = false ∧ regime = false
  domainBelongsToTransitionAt := fun _domain transition regime =>
    transition = false ∧ regime = false
  domainsSufficientlySeparatedAt := fun _left _right transition regime =>
    transition = false ∧ regime = false
  localOrderParameterAssignmentSelectedAt :=
    fun assignment family transition regime =>
      assignment false = false ∧
        assignment true = true ∧
          family false ∧ family true ∧
            transition = false ∧ regime = false
  orderParameterChoicesUncorrelatedAt :=
    fun _left _right transition regime =>
      transition = false ∧ regime = false
  domainsCollectivelyAssembleAt :=
    fun family assignment assembly transition regime =>
      family false ∧ family true ∧
        assignment false = false ∧ assignment true = true ∧
          assembly = false ∧ transition = false ∧ regime = false
  globalOrderParameterExtensionExistsAt := fun _ _ _ _ _ => False
  topologicalObstructionAt :=
    fun obstruction family assignment assembly transition regime =>
      obstruction = false ∧
        family false ∧ family true ∧
          assignment false = false ∧ assignment true = true ∧
            assembly = false ∧ transition = false ∧ regime = false
  assemblyProducesDefectAt :=
    fun family assignment assembly obstruction defect transition regime =>
      family false ∧ family true ∧
        assignment false = false ∧ assignment true = true ∧
          assembly = false ∧
            obstruction = false ∧
              defect = false ∧ transition = false ∧ regime = false

def directDefectFormationModel :
    CausalDomainDefectFormationModel
      Bool Bool Bool Bool Bool Bool Bool Bool :=
  directDefectFormationContext.selectedModel

theorem direct_defect_formation_model_exhibits_nonvacuous_formation :
    directDefectFormationContext.NonvacuousCausalDomainDefectFormationAt
      directDefectFormationModel := by
  simp [
    NonvacuousCausalDomainDefectFormationAt,
    IndependentDomainSetupAt, NontrivialDomainFamilyAt,
    DomainsBelongToTransitionAt,
    LocalOrderParameterAssignmentSelectedAt,
    SeparatedUncorrelatedChoicesAt, CollectiveAssemblyAt,
    directDefectFormationModel, directDefectFormationContext,
    directDomainFamily, directLocalOrderParameter,
    selectedModel, modelAt]

inductive DirectDefectFormationIndex where
  | description
  | transition
  | domainFamily
  | localOrderParameter
  | assembly
  | obstruction
  | defect
  | regime
deriving DecidableEq, Repr

def modelWithChangedDirectDefectFormationIndex
    (index : DirectDefectFormationIndex) :
    CausalDomainDefectFormationModel
      Bool Bool Bool Bool Bool Bool Bool Bool :=
  match index with
  | .description => { directDefectFormationModel with description := true }
  | .transition => { directDefectFormationModel with transition := true }
  | .domainFamily =>
      { directDefectFormationModel with domainFamily := fun _ => False }
  | .localOrderParameter =>
      { directDefectFormationModel with
          localOrderParameter := fun _ => false }
  | .assembly => { directDefectFormationModel with assembly := true }
  | .obstruction => { directDefectFormationModel with obstruction := true }
  | .defect => { directDefectFormationModel with defect := true }
  | .regime => { directDefectFormationModel with regime := true }

inductive DirectDefectFormationRelation where
  | descriptionValidity
  | orderedTransitionSelection
  | domainMembership
  | domainSeparation
  | assignmentSelection
  | uncorrelatedChoices
  | collectiveAssembly
  | globalExtension
  | topologicalObstruction
  | defectProduction
deriving DecidableEq, Repr

def modelWithChangedDirectDefectFormationRelation
    (relation : DirectDefectFormationRelation) :
    CausalDomainDefectFormationModel
      Bool Bool Bool Bool Bool Bool Bool Bool :=
  match relation with
  | .descriptionValidity =>
      { directDefectFormationModel with
          descriptionValidAt := fun _ _ => False }
  | .orderedTransitionSelection =>
      { directDefectFormationModel with
          orderedTransitionSelectedAt := fun _ _ => False }
  | .domainMembership =>
      { directDefectFormationModel with
          domainBelongsToTransitionAt := fun _ _ _ => False }
  | .domainSeparation =>
      { directDefectFormationModel with
          domainsSufficientlySeparatedAt := fun _ _ _ _ => False }
  | .assignmentSelection =>
      { directDefectFormationModel with
          localOrderParameterAssignmentSelectedAt := fun _ _ _ _ => False }
  | .uncorrelatedChoices =>
      { directDefectFormationModel with
          orderParameterChoicesUncorrelatedAt := fun _ _ _ _ => False }
  | .collectiveAssembly =>
      { directDefectFormationModel with
          domainsCollectivelyAssembleAt := fun _ _ _ _ _ => False }
  | .globalExtension =>
      { directDefectFormationModel with
          globalOrderParameterExtensionExistsAt := fun _ _ _ _ _ => True }
  | .topologicalObstruction =>
      { directDefectFormationModel with
          topologicalObstructionAt := fun _ _ _ _ _ _ => False }
  | .defectProduction =>
      { directDefectFormationModel with
          assemblyProducesDefectAt := fun _ _ _ _ _ _ _ => False }

theorem
    every_selected_defect_formation_index_directly_changes_nonvacuous_formation :
    ∀ index : DirectDefectFormationIndex,
      directDefectFormationContext.NonvacuousCausalDomainDefectFormationAt
          directDefectFormationModel ∧
        ¬directDefectFormationContext.NonvacuousCausalDomainDefectFormationAt
          (modelWithChangedDirectDefectFormationIndex index) := by
  intro index
  constructor
  · exact direct_defect_formation_model_exhibits_nonvacuous_formation
  · cases index <;>
      simp [
        NonvacuousCausalDomainDefectFormationAt,
        IndependentDomainSetupAt, NontrivialDomainFamilyAt,
        DomainsBelongToTransitionAt,
        LocalOrderParameterAssignmentSelectedAt,
        SeparatedUncorrelatedChoicesAt, CollectiveAssemblyAt,
        modelWithChangedDirectDefectFormationIndex,
        directDefectFormationModel, directDefectFormationContext,
        directDomainFamily, directLocalOrderParameter,
        selectedModel, modelAt]

theorem
    every_defect_formation_relation_directly_changes_nonvacuous_formation :
    ∀ relation : DirectDefectFormationRelation,
      directDefectFormationContext.NonvacuousCausalDomainDefectFormationAt
          directDefectFormationModel ∧
        ¬directDefectFormationContext.NonvacuousCausalDomainDefectFormationAt
          (modelWithChangedDirectDefectFormationRelation relation) := by
  intro relation
  constructor
  · exact direct_defect_formation_model_exhibits_nonvacuous_formation
  · cases relation <;>
      simp [
        NonvacuousCausalDomainDefectFormationAt,
        IndependentDomainSetupAt, NontrivialDomainFamilyAt,
        DomainsBelongToTransitionAt,
        LocalOrderParameterAssignmentSelectedAt,
        SeparatedUncorrelatedChoicesAt, CollectiveAssemblyAt,
        modelWithChangedDirectDefectFormationRelation,
        directDefectFormationModel, directDefectFormationContext,
        directDomainFamily, directLocalOrderParameter,
        selectedModel, modelAt]

theorem
    all_eighteen_defect_formation_components_directly_change_nonvacuous_formation :
    directDefectFormationContext.NonvacuousCausalDomainDefectFormationAt
        directDefectFormationModel ∧
      (∀ index : DirectDefectFormationIndex,
        ¬directDefectFormationContext.NonvacuousCausalDomainDefectFormationAt
          (modelWithChangedDirectDefectFormationIndex index)) ∧
        ∀ relation : DirectDefectFormationRelation,
          ¬directDefectFormationContext.NonvacuousCausalDomainDefectFormationAt
            (modelWithChangedDirectDefectFormationRelation relation) := by
  constructor
  · exact direct_defect_formation_model_exhibits_nonvacuous_formation
  constructor
  · intro index
    exact
      (every_selected_defect_formation_index_directly_changes_nonvacuous_formation
        index).2
  · intro relation
    exact
      (every_defect_formation_relation_directly_changes_nonvacuous_formation
        relation).2

inductive PhysicalCausalDescription where
  | protodomainTopology
  | inflationaryBubbleAnalysis
deriving DecidableEq, Repr

inductive PhysicalCausalTransition where
  | symmetryBreaking
  | bubbleCoalescence
deriving DecidableEq, Repr

inductive PhysicalCausalDomain where
  | kibbleLeft
  | kibbleRight
  | guthLeft
  | guthRight
  | exterior
deriving DecidableEq, Repr

inductive PhysicalCausalOrderParameter where
  | kibbleNorth
  | kibbleSouth
  | bubbleNorth
  | bubbleSouth
  | exteriorVacuum
deriving DecidableEq, Repr

inductive PhysicalCausalAssembly where
  | twoDomainWallInterface
  | threeDomainStringEdge
  | fourDomainVertex
  | collidingCausalBubbles
deriving DecidableEq, Repr

inductive PhysicalCausalObstruction where
  | disconnectedVacuumComponents
  | noncontractibleVacuumLoop
  | noncontractibleVacuumSphere
  | bubbleJunctionObstruction
deriving DecidableEq, Repr

inductive PhysicalCausalDefect where
  | protodomainWall
  | protodomainString
  | protodomainMonopole
  | bubbleCoalescenceMonopole
deriving DecidableEq, Repr

inductive PhysicalCausalRegime where
  | postTransition
  | bubblePercolation
deriving DecidableEq, Repr

def physicalKibbleDomainFamily : PhysicalCausalDomain → Prop
  | .kibbleLeft | .kibbleRight => True
  | .guthLeft | .guthRight | .exterior => False

def physicalGuthDomainFamily : PhysicalCausalDomain → Prop
  | .guthLeft | .guthRight => True
  | .kibbleLeft | .kibbleRight | .exterior => False

def physicalCausalOrderAssignment :
    PhysicalCausalDomain → PhysicalCausalOrderParameter
  | .kibbleLeft => .kibbleNorth
  | .kibbleRight => .kibbleSouth
  | .guthLeft => .bubbleNorth
  | .guthRight => .bubbleSouth
  | .exterior => .exteriorVacuum

def physicalKibbleDefectFormationContext :
    CausalDomainDefectFormationContext
      PhysicalCausalDescription PhysicalCausalTransition
        PhysicalCausalDomain PhysicalCausalOrderParameter
          PhysicalCausalAssembly PhysicalCausalObstruction
            PhysicalCausalDefect PhysicalCausalRegime where
  selectedDescription := .protodomainTopology
  selectedTransition := .symmetryBreaking
  selectedDomainFamily := physicalKibbleDomainFamily
  selectedLocalOrderParameter := physicalCausalOrderAssignment
  selectedAssembly := .fourDomainVertex
  selectedObstruction := .noncontractibleVacuumSphere
  selectedDefect := .protodomainMonopole
  selectedRegime := .postTransition
  descriptionValidAt := fun description regime =>
    match description, regime with
    | .protodomainTopology, .postTransition => True
    | .inflationaryBubbleAnalysis, .bubblePercolation => True
    | _, _ => False
  orderedTransitionSelectedAt := fun transition regime =>
    match transition, regime with
    | .symmetryBreaking, .postTransition => True
    | .bubbleCoalescence, .bubblePercolation => True
    | _, _ => False
  domainBelongsToTransitionAt := fun domain transition regime =>
    match domain, transition, regime with
    | .kibbleLeft, .symmetryBreaking, .postTransition => True
    | .kibbleRight, .symmetryBreaking, .postTransition => True
    | .guthLeft, .bubbleCoalescence, .bubblePercolation => True
    | .guthRight, .bubbleCoalescence, .bubblePercolation => True
    | _, _, _ => False
  domainsSufficientlySeparatedAt := fun first second transition regime =>
    match transition, regime with
    | .symmetryBreaking, .postTransition => first ≠ second
    | .bubbleCoalescence, .bubblePercolation => first ≠ second
    | _, _ => False
  localOrderParameterAssignmentSelectedAt :=
    fun assignment family transition regime =>
      match transition, regime with
      | .symmetryBreaking, .postTransition =>
          family .kibbleLeft ∧ family .kibbleRight ∧
            assignment .kibbleLeft = .kibbleNorth ∧
              assignment .kibbleRight = .kibbleSouth
      | .bubbleCoalescence, .bubblePercolation =>
          family .guthLeft ∧ family .guthRight ∧
            assignment .guthLeft = .bubbleNorth ∧
              assignment .guthRight = .bubbleSouth
      | _, _ => False
  orderParameterChoicesUncorrelatedAt :=
    fun first second transition regime =>
      match transition, regime with
      | .symmetryBreaking, .postTransition => first ≠ second
      | .bubbleCoalescence, .bubblePercolation => first ≠ second
      | _, _ => False
  domainsCollectivelyAssembleAt :=
    fun family assignment assembly transition regime =>
      match assembly, transition, regime with
      | .twoDomainWallInterface, .symmetryBreaking, .postTransition =>
          family .kibbleLeft ∧ family .kibbleRight ∧
            assignment .kibbleLeft ≠ assignment .kibbleRight
      | .threeDomainStringEdge, .symmetryBreaking, .postTransition =>
          family .kibbleLeft ∧ family .kibbleRight ∧
            assignment .kibbleLeft ≠ assignment .kibbleRight
      | .fourDomainVertex, .symmetryBreaking, .postTransition =>
          family .kibbleLeft ∧ family .kibbleRight ∧
            assignment .kibbleLeft ≠ assignment .kibbleRight
      | .collidingCausalBubbles, .bubbleCoalescence,
          .bubblePercolation =>
          family .guthLeft ∧ family .guthRight ∧
            assignment .guthLeft ≠ assignment .guthRight
      | _, _, _ => False
  globalOrderParameterExtensionExistsAt :=
    fun _family _assignment assembly transition regime =>
      match assembly, transition, regime with
      | .twoDomainWallInterface, .symmetryBreaking, .postTransition => False
      | .threeDomainStringEdge, .symmetryBreaking, .postTransition => False
      | .fourDomainVertex, .symmetryBreaking, .postTransition => False
      | .collidingCausalBubbles, .bubbleCoalescence,
          .bubblePercolation => False
      | _, _, _ => True
  topologicalObstructionAt :=
    fun obstruction _family _assignment assembly transition regime =>
      match obstruction, assembly, transition, regime with
      | .disconnectedVacuumComponents, .twoDomainWallInterface,
          .symmetryBreaking, .postTransition => True
      | .noncontractibleVacuumLoop, .threeDomainStringEdge,
          .symmetryBreaking, .postTransition => True
      | .noncontractibleVacuumSphere, .fourDomainVertex,
          .symmetryBreaking, .postTransition => True
      | .bubbleJunctionObstruction, .collidingCausalBubbles,
          .bubbleCoalescence, .bubblePercolation => True
      | _, _, _, _ => False
  assemblyProducesDefectAt :=
    fun _family _assignment assembly obstruction defect transition regime =>
      match assembly, obstruction, defect, transition, regime with
      | .twoDomainWallInterface, .disconnectedVacuumComponents,
          .protodomainWall, .symmetryBreaking,
            .postTransition => True
      | .threeDomainStringEdge, .noncontractibleVacuumLoop,
          .protodomainString, .symmetryBreaking,
            .postTransition => True
      | .fourDomainVertex, .noncontractibleVacuumSphere,
          .protodomainMonopole, .symmetryBreaking,
            .postTransition => True
      | .collidingCausalBubbles, .bubbleJunctionObstruction,
          .bubbleCoalescenceMonopole, .bubbleCoalescence,
            .bubblePercolation => True
      | _, _, _, _, _ => False

def physicalKibbleDefectFormationModel :
    CausalDomainDefectFormationModel
      PhysicalCausalDescription PhysicalCausalTransition
        PhysicalCausalDomain PhysicalCausalOrderParameter
          PhysicalCausalAssembly PhysicalCausalObstruction
            PhysicalCausalDefect PhysicalCausalRegime :=
  physicalKibbleDefectFormationContext.selectedModel

def physicalKibbleWallFormationContext :
    CausalDomainDefectFormationContext
      PhysicalCausalDescription PhysicalCausalTransition
        PhysicalCausalDomain PhysicalCausalOrderParameter
          PhysicalCausalAssembly PhysicalCausalObstruction
            PhysicalCausalDefect PhysicalCausalRegime :=
  { physicalKibbleDefectFormationContext with
    selectedAssembly := .twoDomainWallInterface
    selectedObstruction := .disconnectedVacuumComponents
    selectedDefect := .protodomainWall }

def physicalKibbleWallFormationModel :=
  physicalKibbleWallFormationContext.selectedModel

def physicalKibbleStringFormationContext :
    CausalDomainDefectFormationContext
      PhysicalCausalDescription PhysicalCausalTransition
        PhysicalCausalDomain PhysicalCausalOrderParameter
          PhysicalCausalAssembly PhysicalCausalObstruction
            PhysicalCausalDefect PhysicalCausalRegime :=
  { physicalKibbleDefectFormationContext with
    selectedAssembly := .threeDomainStringEdge
    selectedObstruction := .noncontractibleVacuumLoop
    selectedDefect := .protodomainString }

def physicalKibbleStringFormationModel :=
  physicalKibbleStringFormationContext.selectedModel

def physicalAssemblyWithoutObstructionContext :
    CausalDomainDefectFormationContext
      PhysicalCausalDescription PhysicalCausalTransition
        PhysicalCausalDomain PhysicalCausalOrderParameter
          PhysicalCausalAssembly PhysicalCausalObstruction
            PhysicalCausalDefect PhysicalCausalRegime :=
  { physicalKibbleDefectFormationContext with
    globalOrderParameterExtensionExistsAt :=
      fun _family _assignment assembly transition regime =>
        match assembly, transition, regime with
        | .fourDomainVertex, .symmetryBreaking, .postTransition => True
        | _, _, _ => False
    topologicalObstructionAt :=
      fun obstruction _family _assignment assembly transition regime =>
        match obstruction, assembly, transition, regime with
        | .bubbleJunctionObstruction, .collidingCausalBubbles,
            .bubbleCoalescence, .bubblePercolation => True
        | _, _, _, _ => False }

def physicalAssemblyWithoutObstructionModel :
    CausalDomainDefectFormationModel
      PhysicalCausalDescription PhysicalCausalTransition
        PhysicalCausalDomain PhysicalCausalOrderParameter
          PhysicalCausalAssembly PhysicalCausalObstruction
            PhysicalCausalDefect PhysicalCausalRegime :=
  physicalAssemblyWithoutObstructionContext.selectedModel

def physicalObstructionWithoutDefectContext :
    CausalDomainDefectFormationContext
      PhysicalCausalDescription PhysicalCausalTransition
        PhysicalCausalDomain PhysicalCausalOrderParameter
          PhysicalCausalAssembly PhysicalCausalObstruction
            PhysicalCausalDefect PhysicalCausalRegime :=
  { physicalKibbleDefectFormationContext with
    assemblyProducesDefectAt :=
      fun _family _assignment assembly obstruction defect transition regime =>
        match assembly, obstruction, defect, transition, regime with
        | .collidingCausalBubbles, .bubbleJunctionObstruction,
            .bubbleCoalescenceMonopole, .bubbleCoalescence,
              .bubblePercolation => True
        | _, _, _, _, _ => False }

def physicalObstructionWithoutDefectModel :
    CausalDomainDefectFormationModel
      PhysicalCausalDescription PhysicalCausalTransition
        PhysicalCausalDomain PhysicalCausalOrderParameter
          PhysicalCausalAssembly PhysicalCausalObstruction
            PhysicalCausalDefect PhysicalCausalRegime :=
  physicalObstructionWithoutDefectContext.selectedModel

def guthBubbleMonopoleControlContext :
    CausalDomainDefectFormationContext
      PhysicalCausalDescription PhysicalCausalTransition
        PhysicalCausalDomain PhysicalCausalOrderParameter
          PhysicalCausalAssembly PhysicalCausalObstruction
            PhysicalCausalDefect PhysicalCausalRegime :=
  { physicalKibbleDefectFormationContext with
    selectedDescription := .inflationaryBubbleAnalysis
    selectedTransition := .bubbleCoalescence
    selectedDomainFamily := physicalGuthDomainFamily
    selectedAssembly := .collidingCausalBubbles
    selectedObstruction := .bubbleJunctionObstruction
    selectedDefect := .bubbleCoalescenceMonopole
    selectedRegime := .bubblePercolation }

def guthBubbleMonopoleControlModel :
    CausalDomainDefectFormationModel
      PhysicalCausalDescription PhysicalCausalTransition
        PhysicalCausalDomain PhysicalCausalOrderParameter
          PhysicalCausalAssembly PhysicalCausalObstruction
            PhysicalCausalDefect PhysicalCausalRegime :=
  guthBubbleMonopoleControlContext.selectedModel

theorem causal_defects_distinguish_domains_choices_obstructions_monopoles_and_controls :
    physicalKibbleDefectFormationModel.transition ≠
        guthBubbleMonopoleControlModel.transition ∧
      physicalKibbleDefectFormationModel.defect ≠
          guthBubbleMonopoleControlModel.defect ∧
        physicalKibbleDefectFormationModel.localOrderParameter
            .kibbleLeft ≠
              physicalKibbleDefectFormationModel.localOrderParameter
                .kibbleRight ∧
          ¬physicalKibbleDefectFormationModel.domainFamily .exterior ∧
            physicalAssemblyWithoutObstructionModel.globalOrderParameterExtensionExistsAt
                physicalKibbleDomainFamily physicalCausalOrderAssignment
                  .fourDomainVertex .symmetryBreaking .postTransition ∧
              ¬physicalAssemblyWithoutObstructionModel.topologicalObstructionAt
                  .noncontractibleVacuumSphere physicalKibbleDomainFamily
                    physicalCausalOrderAssignment .fourDomainVertex
                      .symmetryBreaking .postTransition ∧
                physicalObstructionWithoutDefectModel.topologicalObstructionAt
                    .noncontractibleVacuumSphere physicalKibbleDomainFamily
                      physicalCausalOrderAssignment .fourDomainVertex
                        .symmetryBreaking .postTransition ∧
                  ¬physicalObstructionWithoutDefectModel.assemblyProducesDefectAt
                      physicalKibbleDomainFamily physicalCausalOrderAssignment
                        .fourDomainVertex .noncontractibleVacuumSphere
                          .protodomainMonopole .symmetryBreaking
                            .postTransition ∧
                    physicalKibbleDefectFormationContext.EstablishedCausalDomainDefectFormationAt
                        physicalKibbleDefectFormationModel ∧
                      guthBubbleMonopoleControlContext.EstablishedCausalDomainDefectFormationAt
                          guthBubbleMonopoleControlModel := by
  have kibbleSetup :
      physicalKibbleDefectFormationContext.IndependentDomainSetupAt
        physicalKibbleDefectFormationModel := by
    refine ⟨trivial, trivial, ?_, ?_, ?_, ?_⟩
    · exact ⟨.kibbleLeft, .kibbleRight, trivial, trivial, by decide⟩
    · intro domain selected
      cases domain with
      | kibbleLeft => trivial
      | kibbleRight => trivial
      | guthLeft => exact False.elim selected
      | guthRight => exact False.elim selected
      | exterior => exact False.elim selected
    · change True ∧ True ∧
        PhysicalCausalOrderParameter.kibbleNorth = .kibbleNorth ∧
          PhysicalCausalOrderParameter.kibbleSouth = .kibbleSouth
      exact ⟨trivial, trivial, rfl, rfl⟩
    · intro left right leftSelected rightSelected distinct
      change left ≠ right ∧
        physicalCausalOrderAssignment left ≠
          physicalCausalOrderAssignment right
      refine ⟨distinct, ?_⟩
      cases left <;> cases right <;>
        simp_all [physicalCausalOrderAssignment]
  have guthSetup :
      guthBubbleMonopoleControlContext.IndependentDomainSetupAt
        guthBubbleMonopoleControlModel := by
    refine ⟨trivial, trivial, ?_, ?_, ?_, ?_⟩
    · exact ⟨.guthLeft, .guthRight, trivial, trivial, by decide⟩
    · intro domain selected
      cases domain with
      | kibbleLeft => exact False.elim selected
      | kibbleRight => exact False.elim selected
      | guthLeft => trivial
      | guthRight => trivial
      | exterior => exact False.elim selected
    · change True ∧ True ∧
        PhysicalCausalOrderParameter.bubbleNorth = .bubbleNorth ∧
          PhysicalCausalOrderParameter.bubbleSouth = .bubbleSouth
      exact ⟨trivial, trivial, rfl, rfl⟩
    · intro left right leftSelected rightSelected distinct
      change left ≠ right ∧
        physicalCausalOrderAssignment left ≠
          physicalCausalOrderAssignment right
      refine ⟨distinct, ?_⟩
      cases left <;> cases right <;>
        simp_all [physicalCausalOrderAssignment]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change PhysicalCausalTransition.symmetryBreaking ≠ .bubbleCoalescence
    decide
  · change PhysicalCausalDefect.protodomainMonopole ≠
      .bubbleCoalescenceMonopole
    decide
  · change PhysicalCausalOrderParameter.kibbleNorth ≠ .kibbleSouth
    decide
  · change ¬False
    exact id
  · trivial
  · exact id
  · trivial
  · exact id
  · refine ⟨rfl, kibbleSetup, ?_, ?_, ?_, ?_⟩
    · change True ∧ True ∧
        PhysicalCausalOrderParameter.kibbleNorth ≠ .kibbleSouth
      exact ⟨trivial, trivial, by decide⟩
    · exact id
    · trivial
    · trivial
  · refine ⟨rfl, guthSetup, ?_, ?_, ?_, ?_⟩
    · change True ∧ True ∧
        PhysicalCausalOrderParameter.bubbleNorth ≠ .bubbleSouth
      exact ⟨trivial, trivial, by decide⟩
    · exact id
    · trivial
    · trivial

open PhysicsLogic.Philosophy.EpistemicStatus

noncomputable section

inductive PhysicalCausalDefectSource where
  | kibble1976
  | guth1981
deriving DecidableEq, Repr

inductive PhysicalCausalDefectDerivation where
  | finiteTemperatureBrokenGaugeVacuum
  | independentProtodomainsAndVacuumHomotopy
  | falseVacuumBubbleNucleation
  | conditionalReheatingAndEntropyDilution
  | exponentiallySeparatedOldInflationBubbles
deriving DecidableEq, Repr

inductive PhysicalCausalDefectBranch where
  | thermalPotentialAndCriticalTemperature
  | distinctScalarCorrelationAndGaugePenetration
  | disconnectedVacuumDomainWall
  | noncontractibleVacuumLoopString
  | noncontractibleVacuumSphereMonopole
  | causalBubbleJunctionMonopole
  | conditionalMonopoleEntropyDilution
  | failedOldInflationBubblePercolation
deriving DecidableEq, Repr

inductive PhysicalCausalDefectScopeClaim where
  | scalarAndGaugeCouplingsBothEnterTheThermalPotential
  | vacuumHomotopyDistinguishesWallsStringsAndMonopoles
  | initialStringAndMonopoleFractionsRequireRandomShortestPaths
  | bubbleJunctionMonopolesRequireActualTopologicalObstruction
  | entropyDilutionIsConditionalOnTheReheatingHistory
  | oldInflationBubblePercolationFailsInTheSelectedRegime
  | vacuumTopologyAloneFixesLateTimeMonopoleAbundance
  | oldInflationAlreadyProvidesAHomogeneousGracefulExit
  | inflationEliminatesEveryCausalHorizon
  | initialDefectsAreGuaranteedToSurviveForever
deriving DecidableEq, Repr

structure PhysicalCausalDefectSourceReadout where
  source : PhysicalCausalDefectSource
  derivation : PhysicalCausalDefectDerivation
  branch : PhysicalCausalDefectBranch
  model :
    CausalDomainDefectFormationModel
      PhysicalCausalDescription PhysicalCausalTransition
      PhysicalCausalDomain PhysicalCausalOrderParameter
      PhysicalCausalAssembly PhysicalCausalObstruction
      PhysicalCausalDefect PhysicalCausalRegime
  orderParameterComponentCountValue : Nat
  scalarCouplingValue : Real
  gaugeCouplingValue : Real
  zeroTemperatureVacuumMagnitudeValue : Real
  sampleOrderParameterValue : Real
  sampleTemperatureValue : Real
  sampleThermalPotentialValue : Real
  aboveCriticalTemperatureValue : Real
  criticalTemperatureValue : Real
  belowCriticalTemperatureValue : Real
  normalPhaseOrderParameterValue : Real
  orderedPhaseOrderParameterValue : Real
  scalarCorrelationLengthValue : Real
  gaugePenetrationLengthValue : Real
  causalHorizonRadiusValue : Real
  independentDomainSeparationValue : Real
  vacuumHomotopyDegreeValue : Nat
  meetingDomainCountValue : Nat
  initialDefectFractionValue : Real
  falseVacuumHubbleValue : Real
  bubbleNucleationRateValue : Real
  expansionDurationValue : Real
  initialBubbleSeparationValue : Real
  expandedBubbleSeparationValue : Real
  bubbleRadiusValue : Real
  initialEntropyValue : Real
  finalEntropyValue : Real
  supercooledTemperatureValue : Real
  reheatingTemperatureValue : Real
  reheatingCriticalTemperatureValue : Real
  initialMonopoleAbundanceValue : Real
  dilutedMonopoleAbundanceValue : Real
  independentRandomVacuumOrientationsRetained : Bool
  shortestVacuumInterpolationRetained : Bool
  topologicalJunctionObstructionRetained : Bool
  reheatingRegeneratesDefects : Bool
  bubblePercolationCompletes : Bool
  homogeneousGracefulExitEstablished : Bool
  everyCosmologicalHorizonEliminated : Bool

def PhysicalKibbleFiniteTemperaturePotentialAt
    (readout : PhysicalCausalDefectSourceReadout) : Prop :=
  readout.source = .kibble1976 ∧
    readout.derivation = .finiteTemperatureBrokenGaugeVacuum ∧
      readout.branch = .thermalPotentialAndCriticalTemperature ∧
        readout.model = physicalKibbleDefectFormationModel ∧
          2 ≤ readout.orderParameterComponentCountValue ∧
            0 < readout.scalarCouplingValue ∧
              0 < readout.gaugeCouplingValue ∧
                readout.sampleThermalPotentialValue =
                    (1 / 8 : Real) * readout.scalarCouplingValue ^ 2 *
                      (readout.sampleOrderParameterValue ^ 2 -
                        readout.zeroTemperatureVacuumMagnitudeValue ^ 2) ^ 2 +
                      (1 / 48 : Real) *
                        (((readout.orderParameterComponentCountValue : Real) + 2) *
                            readout.scalarCouplingValue ^ 2 +
                          6 * ((readout.orderParameterComponentCountValue : Real) - 1) *
                            readout.gaugeCouplingValue ^ 2) *
                        readout.sampleTemperatureValue ^ 2 *
                          readout.sampleOrderParameterValue ^ 2 ∧
                  readout.criticalTemperatureValue =
                      readout.zeroTemperatureVacuumMagnitudeValue /
                        Real.sqrt
                          (((readout.orderParameterComponentCountValue : Real) + 2) / 12 +
                            ((readout.orderParameterComponentCountValue : Real) - 1) / 2 *
                              (readout.gaugeCouplingValue ^ 2 /
                                readout.scalarCouplingValue ^ 2)) ∧
                    readout.belowCriticalTemperatureValue <
                        readout.criticalTemperatureValue ∧
                      readout.criticalTemperatureValue <
                          readout.aboveCriticalTemperatureValue ∧
                        readout.normalPhaseOrderParameterValue = 0 ∧
                          readout.orderedPhaseOrderParameterValue ^ 2 =
                            readout.zeroTemperatureVacuumMagnitudeValue ^ 2 *
                              (1 - readout.belowCriticalTemperatureValue ^ 2 /
                                readout.criticalTemperatureValue ^ 2)

def PhysicalKibbleDistinctCorrelationAndPenetrationLengthsAt
    (readout : PhysicalCausalDefectSourceReadout) : Prop :=
  readout.source = .kibble1976 ∧
    readout.derivation = .finiteTemperatureBrokenGaugeVacuum ∧
      readout.branch = .distinctScalarCorrelationAndGaugePenetration ∧
        readout.model = physicalKibbleDefectFormationModel ∧
          0 < readout.orderedPhaseOrderParameterValue ∧
            readout.scalarCorrelationLengthValue =
                1 / (readout.scalarCouplingValue *
                  readout.orderedPhaseOrderParameterValue) ∧
              readout.gaugePenetrationLengthValue =
                  1 / (readout.gaugeCouplingValue *
                    readout.orderedPhaseOrderParameterValue) ∧
                readout.scalarCorrelationLengthValue ≠
                  readout.gaugePenetrationLengthValue

def PhysicalKibbleVacuumDomainWallTopologyAt
    (readout : PhysicalCausalDefectSourceReadout) : Prop :=
  readout.source = .kibble1976 ∧
    readout.derivation = .independentProtodomainsAndVacuumHomotopy ∧
      readout.branch = .disconnectedVacuumDomainWall ∧
        readout.model = physicalKibbleWallFormationModel ∧
          readout.vacuumHomotopyDegreeValue = 0 ∧
            readout.meetingDomainCountValue = 2 ∧
              readout.independentRandomVacuumOrientationsRetained = true

def PhysicalKibbleVacuumStringTopologyAndFractionAt
    (readout : PhysicalCausalDefectSourceReadout) : Prop :=
  readout.source = .kibble1976 ∧
    readout.derivation = .independentProtodomainsAndVacuumHomotopy ∧
      readout.branch = .noncontractibleVacuumLoopString ∧
        readout.model = physicalKibbleStringFormationModel ∧
          readout.vacuumHomotopyDegreeValue = 1 ∧
            readout.meetingDomainCountValue = 3 ∧
              readout.initialDefectFractionValue = 1 / 4 ∧
                readout.independentRandomVacuumOrientationsRetained = true ∧
                  readout.shortestVacuumInterpolationRetained = true

def PhysicalKibbleVacuumMonopoleTopologyAndFractionAt
    (readout : PhysicalCausalDefectSourceReadout) : Prop :=
  readout.source = .kibble1976 ∧
    readout.derivation = .independentProtodomainsAndVacuumHomotopy ∧
      readout.branch = .noncontractibleVacuumSphereMonopole ∧
        readout.model = physicalKibbleDefectFormationModel ∧
          readout.vacuumHomotopyDegreeValue = 2 ∧
            readout.meetingDomainCountValue = 4 ∧
              readout.initialDefectFractionValue = 1 / 8 ∧
                readout.independentRandomVacuumOrientationsRetained = true ∧
                  readout.shortestVacuumInterpolationRetained = true ∧
                    readout.topologicalJunctionObstructionRetained = true

def PhysicalGuthCausalBubbleJunctionMonopoleAt
    (readout : PhysicalCausalDefectSourceReadout) : Prop :=
  readout.source = .guth1981 ∧
    readout.derivation = .falseVacuumBubbleNucleation ∧
      readout.branch = .causalBubbleJunctionMonopole ∧
        readout.model = guthBubbleMonopoleControlModel ∧
          0 < readout.bubbleNucleationRateValue ∧
            0 < readout.bubbleRadiusValue ∧
              readout.bubbleRadiusValue < readout.causalHorizonRadiusValue ∧
                readout.vacuumHomotopyDegreeValue = 2 ∧
                  readout.meetingDomainCountValue = 4 ∧
                    readout.independentRandomVacuumOrientationsRetained = true ∧
                      readout.topologicalJunctionObstructionRetained = true

def PhysicalGuthConditionalEntropyDilutionAt
    (readout : PhysicalCausalDefectSourceReadout) : Prop :=
  readout.source = .guth1981 ∧
    readout.derivation = .conditionalReheatingAndEntropyDilution ∧
      readout.branch = .conditionalMonopoleEntropyDilution ∧
        readout.model = guthBubbleMonopoleControlModel ∧
          0 < readout.initialEntropyValue ∧
            readout.finalEntropyValue / readout.initialEntropyValue =
                (readout.reheatingTemperatureValue /
                  readout.supercooledTemperatureValue) ^ 3 ∧
              readout.initialEntropyValue < readout.finalEntropyValue ∧
                readout.dilutedMonopoleAbundanceValue =
                    readout.initialMonopoleAbundanceValue /
                      (readout.finalEntropyValue / readout.initialEntropyValue) ∧
                  readout.reheatingTemperatureValue <
                      readout.reheatingCriticalTemperatureValue ∧
                    readout.reheatingRegeneratesDefects = false

def PhysicalGuthFailedBubblePercolationAt
    (readout : PhysicalCausalDefectSourceReadout) : Prop :=
  readout.source = .guth1981 ∧
    readout.derivation = .exponentiallySeparatedOldInflationBubbles ∧
      readout.branch = .failedOldInflationBubblePercolation ∧
        readout.model = guthBubbleMonopoleControlModel ∧
          0 < readout.falseVacuumHubbleValue ∧
            0 < readout.expansionDurationValue ∧
              readout.expandedBubbleSeparationValue =
                  readout.initialBubbleSeparationValue *
                    Real.exp (readout.falseVacuumHubbleValue *
                      readout.expansionDurationValue) ∧
                2 * readout.bubbleRadiusValue <
                    readout.expandedBubbleSeparationValue ∧
                  readout.bubblePercolationCompletes = false ∧
                    readout.homogeneousGracefulExitEstablished = false ∧
                      readout.everyCosmologicalHorizonEliminated = false

def physicalKibbleThermalTransitionReadout :
    PhysicalCausalDefectSourceReadout where
  source := .kibble1976
  derivation := .finiteTemperatureBrokenGaugeVacuum
  branch := .thermalPotentialAndCriticalTemperature
  model := physicalKibbleDefectFormationModel
  orderParameterComponentCountValue := 3
  scalarCouplingValue := 1
  gaugeCouplingValue := 1 / 6
  zeroTemperatureVacuumMagnitudeValue := 2
  sampleOrderParameterValue := 1
  sampleTemperatureValue := 3
  sampleThermalPotentialValue := 17 / 8
  aboveCriticalTemperatureValue := 4
  criticalTemperatureValue := 3
  belowCriticalTemperatureValue := 9 / 5
  normalPhaseOrderParameterValue := 0
  orderedPhaseOrderParameterValue := 8 / 5
  scalarCorrelationLengthValue := 5 / 8
  gaugePenetrationLengthValue := 15 / 4
  causalHorizonRadiusValue := 2
  independentDomainSeparationValue := 3
  vacuumHomotopyDegreeValue := 2
  meetingDomainCountValue := 4
  initialDefectFractionValue := 1 / 8
  falseVacuumHubbleValue := 1
  bubbleNucleationRateValue := 1 / 100
  expansionDurationValue := 1
  initialBubbleSeparationValue := 2
  expandedBubbleSeparationValue := 2 * Real.exp 1
  bubbleRadiusValue := 1
  initialEntropyValue := 1
  finalEntropyValue := 1000
  supercooledTemperatureValue := 1
  reheatingTemperatureValue := 10
  reheatingCriticalTemperatureValue := 12
  initialMonopoleAbundanceValue := 8
  dilutedMonopoleAbundanceValue := 1 / 125
  independentRandomVacuumOrientationsRetained := true
  shortestVacuumInterpolationRetained := true
  topologicalJunctionObstructionRetained := true
  reheatingRegeneratesDefects := false
  bubblePercolationCompletes := false
  homogeneousGracefulExitEstablished := false
  everyCosmologicalHorizonEliminated := false

def physicalKibbleDistinctLengthReadout :=
  { physicalKibbleThermalTransitionReadout with
    branch := .distinctScalarCorrelationAndGaugePenetration }

def physicalKibbleDomainWallReadout :=
  { physicalKibbleThermalTransitionReadout with
    derivation := .independentProtodomainsAndVacuumHomotopy
    branch := .disconnectedVacuumDomainWall
    model := physicalKibbleWallFormationModel
    vacuumHomotopyDegreeValue := 0
    meetingDomainCountValue := 2 }

def physicalKibbleStringReadout :=
  { physicalKibbleDomainWallReadout with
    branch := .noncontractibleVacuumLoopString
    model := physicalKibbleStringFormationModel
    vacuumHomotopyDegreeValue := 1
    meetingDomainCountValue := 3
    initialDefectFractionValue := 1 / 4 }

def physicalKibbleMonopoleReadout :=
  { physicalKibbleDomainWallReadout with
    branch := .noncontractibleVacuumSphereMonopole
    model := physicalKibbleDefectFormationModel
    vacuumHomotopyDegreeValue := 2
    meetingDomainCountValue := 4
    initialDefectFractionValue := 1 / 8 }

def physicalGuthBubbleMonopoleReadout :=
  { physicalKibbleThermalTransitionReadout with
    source := .guth1981
    derivation := .falseVacuumBubbleNucleation
    branch := .causalBubbleJunctionMonopole
    model := guthBubbleMonopoleControlModel }

def physicalGuthEntropyDilutionReadout :=
  { physicalGuthBubbleMonopoleReadout with
    derivation := .conditionalReheatingAndEntropyDilution
    branch := .conditionalMonopoleEntropyDilution }

def physicalGuthFailedPercolationReadout :=
  { physicalGuthBubbleMonopoleReadout with
    derivation := .exponentiallySeparatedOldInflationBubbles
    branch := .failedOldInflationBubblePercolation }

def physicalKibbleGaugeBlindPotentialControl :=
  { physicalKibbleThermalTransitionReadout with
    sampleThermalPotentialValue := 33 / 16 }

def physicalKibbleEqualCorrelationLengthsControl :=
  { physicalKibbleDistinctLengthReadout with
    gaugePenetrationLengthValue := 5 / 8 }

def physicalKibbleWrongStringHomotopyControl :=
  { physicalKibbleStringReadout with
    vacuumHomotopyDegreeValue := 2 }

def physicalKibbleStringWithoutRandomOrientationsControl :=
  { physicalKibbleStringReadout with
    independentRandomVacuumOrientationsRetained := false }

def physicalKibbleMonopoleWithoutShortestInterpolationControl :=
  { physicalKibbleMonopoleReadout with
    shortestVacuumInterpolationRetained := false }

def physicalGuthBubbleWithoutJunctionObstructionControl :=
  { physicalGuthBubbleMonopoleReadout with
    topologicalJunctionObstructionRetained := false }

def physicalGuthReheatingRegeneratesMonopolesControl :=
  { physicalGuthEntropyDilutionReadout with
    reheatingRegeneratesDefects := true }

def physicalGuthGracefulExitOverclaimControl :=
  { physicalGuthFailedPercolationReadout with
    homogeneousGracefulExitEstablished := true }

def physicalGuthPercolationCompletionControl :=
  { physicalGuthFailedPercolationReadout with
    bubblePercolationCompletes := true }

def physicalCausalDefectPossibility :
    PossibilityStatusContext PhysicalCausalDefectScopeClaim PhysicalCausalDefectSource where
  consideredPossibleAt
    | .initialDefectsAreGuaranteedToSurviveForever, .kibble1976 => True
    | _, _ => False

def physicalCausalDefectEstablishment :
    EstablishmentStatusContext PhysicalCausalDefectScopeClaim PhysicalCausalDefectSource where
  establishedAt
    | .scalarAndGaugeCouplingsBothEnterTheThermalPotential, .kibble1976 => True
    | .vacuumHomotopyDistinguishesWallsStringsAndMonopoles, .kibble1976 => True
    | .initialStringAndMonopoleFractionsRequireRandomShortestPaths,
        .kibble1976 => True
    | .bubbleJunctionMonopolesRequireActualTopologicalObstruction,
        .guth1981 => True
    | .entropyDilutionIsConditionalOnTheReheatingHistory, .guth1981 => True
    | .oldInflationBubblePercolationFailsInTheSelectedRegime,
        .guth1981 => True
    | _, _ => False

theorem physical_kibble_thermal_potential_retains_scalar_and_gauge_couplings :
    PhysicalKibbleFiniteTemperaturePotentialAt
        physicalKibbleThermalTransitionReadout ∧
      physicalKibbleThermalTransitionReadout.criticalTemperatureValue = 3 := by
  norm_num [PhysicalKibbleFiniteTemperaturePotentialAt,
    physicalKibbleThermalTransitionReadout]
  constructor
  · change (17 / 8 : Real) =
      9 / 8 + 1 / 48 * (5 + 6 * 2 * (1 / 36)) * 9
    norm_num
  · have root : Real.sqrt (4 / 9 : Real) = 2 / 3 := by
      rw [show (4 / 9 : Real) = (2 / 3) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    change (3 : Real) =
      2 / Real.sqrt ((5 / 12 : Real) + 2 / 2 * (1 / 36))
    rw [show (5 / 12 + 2 / 2 * (1 / 36) : Real) = 4 / 9 by ring,
      root]
    norm_num

theorem physical_kibble_scalar_coherence_and_gauge_penetration_lengths_differ :
    PhysicalKibbleDistinctCorrelationAndPenetrationLengthsAt
        physicalKibbleDistinctLengthReadout ∧
      physicalKibbleDistinctLengthReadout.scalarCorrelationLengthValue = 5 / 8 ∧
        physicalKibbleDistinctLengthReadout.gaugePenetrationLengthValue = 15 / 4 := by
  norm_num [PhysicalKibbleDistinctCorrelationAndPenetrationLengthsAt,
    physicalKibbleDistinctLengthReadout, physicalKibbleThermalTransitionReadout]

theorem physical_kibble_homotopy_degrees_distinguish_walls_strings_and_monopoles :
    PhysicalKibbleVacuumDomainWallTopologyAt physicalKibbleDomainWallReadout ∧
      PhysicalKibbleVacuumStringTopologyAndFractionAt
          physicalKibbleStringReadout ∧
        PhysicalKibbleVacuumMonopoleTopologyAndFractionAt
          physicalKibbleMonopoleReadout := by
  norm_num [PhysicalKibbleVacuumDomainWallTopologyAt,
    PhysicalKibbleVacuumStringTopologyAndFractionAt,
    PhysicalKibbleVacuumMonopoleTopologyAndFractionAt,
    physicalKibbleDomainWallReadout, physicalKibbleStringReadout,
    physicalKibbleMonopoleReadout, physicalKibbleThermalTransitionReadout]

theorem physical_kibble_wall_string_and_monopole_select_different_defect_models :
    physicalKibbleDomainWallReadout.model.defect = .protodomainWall ∧
      physicalKibbleStringReadout.model.defect = .protodomainString ∧
        physicalKibbleMonopoleReadout.model.defect = .protodomainMonopole ∧
          physicalKibbleDomainWallReadout.model.assembly =
              .twoDomainWallInterface ∧
            physicalKibbleStringReadout.model.assembly =
              .threeDomainStringEdge := by
  simp [physicalKibbleDomainWallReadout, physicalKibbleStringReadout,
    physicalKibbleMonopoleReadout, physicalKibbleWallFormationModel,
    physicalKibbleWallFormationContext, physicalKibbleStringFormationModel,
    physicalKibbleStringFormationContext, physicalKibbleDefectFormationModel,
    physicalKibbleDefectFormationContext, selectedModel, modelAt]

theorem physical_guth_bubble_monopoles_require_a_causal_topological_junction :
    PhysicalGuthCausalBubbleJunctionMonopoleAt
        physicalGuthBubbleMonopoleReadout ∧
      ¬PhysicalGuthCausalBubbleJunctionMonopoleAt
        physicalGuthBubbleWithoutJunctionObstructionControl := by
  norm_num [PhysicalGuthCausalBubbleJunctionMonopoleAt,
    physicalGuthBubbleMonopoleReadout,
    physicalGuthBubbleWithoutJunctionObstructionControl,
    physicalKibbleThermalTransitionReadout]

theorem physical_guth_monopole_dilution_depends_on_entropy_and_reheating :
    PhysicalGuthConditionalEntropyDilutionAt physicalGuthEntropyDilutionReadout ∧
      physicalGuthEntropyDilutionReadout.dilutedMonopoleAbundanceValue = 1 / 125 := by
  norm_num [PhysicalGuthConditionalEntropyDilutionAt,
    physicalGuthEntropyDilutionReadout, physicalGuthBubbleMonopoleReadout,
    physicalKibbleThermalTransitionReadout]

theorem physical_guth_old_inflation_does_not_supply_a_graceful_exit :
    PhysicalGuthFailedBubblePercolationAt physicalGuthFailedPercolationReadout ∧
      2 < physicalGuthFailedPercolationReadout.expandedBubbleSeparationValue := by
  have expansion : (1 : Real) < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  norm_num [PhysicalGuthFailedBubblePercolationAt,
    physicalGuthFailedPercolationReadout, physicalGuthBubbleMonopoleReadout,
    physicalKibbleThermalTransitionReadout]

theorem causal_defect_source_formula_mutations_are_independently_falsifiable :
    ¬PhysicalKibbleFiniteTemperaturePotentialAt
        physicalKibbleGaugeBlindPotentialControl ∧
      ¬PhysicalKibbleDistinctCorrelationAndPenetrationLengthsAt
          physicalKibbleEqualCorrelationLengthsControl ∧
        ¬PhysicalKibbleVacuumStringTopologyAndFractionAt
            physicalKibbleWrongStringHomotopyControl ∧
          ¬PhysicalKibbleVacuumStringTopologyAndFractionAt
              physicalKibbleStringWithoutRandomOrientationsControl ∧
            ¬PhysicalKibbleVacuumMonopoleTopologyAndFractionAt
                physicalKibbleMonopoleWithoutShortestInterpolationControl ∧
              ¬PhysicalGuthConditionalEntropyDilutionAt
                  physicalGuthReheatingRegeneratesMonopolesControl ∧
                ¬PhysicalGuthFailedBubblePercolationAt
                    physicalGuthGracefulExitOverclaimControl ∧
                  ¬PhysicalGuthFailedBubblePercolationAt
                    physicalGuthPercolationCompletionControl := by
  constructor
  · intro accepted
    rcases accepted with ⟨_, _, _, _, _, _, _, potential, _⟩
    norm_num [physicalKibbleGaugeBlindPotentialControl,
      physicalKibbleThermalTransitionReadout] at potential
    change (33 / 16 : Real) =
      9 / 8 + 1 / 48 * (5 + 6 * 2 * (1 / 36)) * 9 at potential
    norm_num at potential
  norm_num [PhysicalKibbleFiniteTemperaturePotentialAt,
    PhysicalKibbleDistinctCorrelationAndPenetrationLengthsAt,
    PhysicalKibbleVacuumStringTopologyAndFractionAt,
    PhysicalKibbleVacuumMonopoleTopologyAndFractionAt,
    PhysicalGuthConditionalEntropyDilutionAt,
    PhysicalGuthFailedBubblePercolationAt,
    physicalKibbleGaugeBlindPotentialControl,
    physicalKibbleEqualCorrelationLengthsControl,
    physicalKibbleWrongStringHomotopyControl,
    physicalKibbleStringWithoutRandomOrientationsControl,
    physicalKibbleMonopoleWithoutShortestInterpolationControl,
    physicalGuthReheatingRegeneratesMonopolesControl,
    physicalGuthGracefulExitOverclaimControl,
    physicalGuthPercolationCompletionControl,
    physicalKibbleDistinctLengthReadout,
    physicalKibbleStringReadout, physicalKibbleMonopoleReadout,
    physicalKibbleDomainWallReadout, physicalGuthEntropyDilutionReadout,
    physicalGuthFailedPercolationReadout, physicalGuthBubbleMonopoleReadout,
    physicalKibbleThermalTransitionReadout]

theorem causal_defect_source_overclaims_remain_epistemically_unestablished :
    physicalCausalDefectPossibility.consideredPossibleAt
        .initialDefectsAreGuaranteedToSurviveForever .kibble1976 ∧
      ¬physicalCausalDefectEstablishment.establishedAt
          .initialDefectsAreGuaranteedToSurviveForever .kibble1976 ∧
        ¬physicalCausalDefectEstablishment.establishedAt
            .vacuumTopologyAloneFixesLateTimeMonopoleAbundance
              .kibble1976 ∧
          ¬physicalCausalDefectEstablishment.establishedAt
              .oldInflationAlreadyProvidesAHomogeneousGracefulExit
                .guth1981 ∧
            ¬physicalCausalDefectEstablishment.establishedAt
                .inflationEliminatesEveryCausalHorizon .guth1981 := by
  simp [physicalCausalDefectPossibility, physicalCausalDefectEstablishment]

theorem
    causal_defect_sources_distinguish_thermal_homotopy_bubble_and_failed_exit_physics :
    PhysicalKibbleFiniteTemperaturePotentialAt
        physicalKibbleThermalTransitionReadout ∧
      PhysicalKibbleDistinctCorrelationAndPenetrationLengthsAt
          physicalKibbleDistinctLengthReadout ∧
        PhysicalKibbleVacuumDomainWallTopologyAt
            physicalKibbleDomainWallReadout ∧
          PhysicalKibbleVacuumStringTopologyAndFractionAt
              physicalKibbleStringReadout ∧
            PhysicalKibbleVacuumMonopoleTopologyAndFractionAt
                physicalKibbleMonopoleReadout ∧
              PhysicalGuthCausalBubbleJunctionMonopoleAt
                  physicalGuthBubbleMonopoleReadout ∧
                PhysicalGuthConditionalEntropyDilutionAt
                    physicalGuthEntropyDilutionReadout ∧
                  PhysicalGuthFailedBubblePercolationAt
                    physicalGuthFailedPercolationReadout :=
  ⟨physical_kibble_thermal_potential_retains_scalar_and_gauge_couplings.1,
    physical_kibble_scalar_coherence_and_gauge_penetration_lengths_differ.1,
    physical_kibble_homotopy_degrees_distinguish_walls_strings_and_monopoles.1,
    physical_kibble_homotopy_degrees_distinguish_walls_strings_and_monopoles.2.1,
    physical_kibble_homotopy_degrees_distinguish_walls_strings_and_monopoles.2.2,
    physical_guth_bubble_monopoles_require_a_causal_topological_junction.1,
    physical_guth_monopole_dilution_depends_on_entropy_and_reheating.1,
    physical_guth_old_inflation_does_not_supply_a_graceful_exit.1⟩

end

end Countermodels

end CausalDomainDefectFormationContext

end PhysicsLogic.Framework
