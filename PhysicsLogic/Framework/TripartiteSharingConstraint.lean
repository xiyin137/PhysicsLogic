import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Framework.Entanglement
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Tripartite Sharing Constraints

Coffman-Kundu-Wootters 2000 and AMPS 2012 use different mathematical
quantities and different physical systems.  CKW use tangle for three qubits;
AMPS use subsystem entropies and strong subadditivity.  They nevertheless
share one narrow logical pattern.

A paper-local calculation selects three real quantities: a first demand, a
second demand, and a joint capacity.  A tripartite sharing calculation bounds
the sum of the demands by the capacity.  If a separate paper-local route says
that the first demand already saturates or exceeds that capacity, then a
strictly positive second demand is impossible.

The model also retains the ordered, pairwise-distinct subsystem triple on
which those quantities are defined. CKW instantiate it with qubits A, B, and
C; AMPS instantiate it with early radiation, the outgoing mode, and its
interior partner.

The framework does not define entanglement, entropy, tangle, purity, density
matrices, strong subadditivity, black holes, or qubits.  Those meanings and
calculations remain paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uDescription uParent uJoint uSystem uRegime uTheory uWorld uDerivation

/-- Typed data selected by one dominant tripartite sharing constraint. -/
structure DominantTripartiteSharingConstraint
    (Description : Type uDescription)
    (System : Type uSystem)
    (Regime : Type uRegime) where
  description : Description
  firstSubsystem : System
  secondSubsystem : System
  thirdSubsystem : System
  firstDemand : Real
  competingDemand : Real
  jointCapacity : Real
  regime : Regime

/-- The selected competing demand is excluded from being strictly positive. -/
structure PositiveCompetingDemandExclusionPhenomenon
    (Description : Type uDescription)
    (System : Type uSystem)
    (Regime : Type uRegime) where
  description : Description
  firstSubsystem : System
  secondSubsystem : System
  thirdSubsystem : System
  competingDemand : Real
  regime : Regime

/--
Proof-free data selected by one paper-local tripartite calculation. Besides
the description, three ordered subsystem roles, and regime, the model retains
the validity and tripartite-setup predicates together with all three
real-valued demand and capacity functions used by the shared route.
-/
structure TripartiteSharingModel
    (Description : Type uDescription)
    (System : Type uSystem)
    (Regime : Type uRegime) where
  description : Description
  firstSubsystem : System
  secondSubsystem : System
  thirdSubsystem : System
  regime : Regime
  validAt : Description → Regime → Prop
  tripartiteSystem :
    Description → System → System → System → Regime → Prop
  firstDemand :
    Description → System → System → System → Regime → Real
  secondDemand :
    Description → System → System → System → Regime → Real
  jointCapacity :
    Description → System → System → System → Regime → Real

/--
Proof-free source constraint for one paper-local tripartite-sharing
derivation. It retains the exact shared model, a typed derivation token, and
the paper-owned realization relation, but no proof that the derivation obtains
and no sharing-bound or exclusion result.
-/
structure TripartiteSharingSourceConstraint
    (Description : Type uDescription)
    (System : Type uSystem)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  model : TripartiteSharingModel Description System Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

/-- The theory using the selected calculation remains distinct from it. -/
structure TripartiteSharingTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (System : Type uSystem)
    (Regime : Type uRegime) where
  theory : Theory
  model : TripartiteSharingModel Description System Regime

/-- The represented physical system remains distinct from model and theory. -/
structure TripartiteSharingWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (Regime : Type uRegime) where
  world : World
  model : TripartiteSharingModel Description System Regime

/-- Exact claims retained by the shared inference. -/
inductive TripartiteSharingClaim where
  | selectedTripartiteSharingSemantics
  | selectedTripartiteSharingSetup
  | selectedTripartiteSetup
  | pairwiseDistinctSubsystems
  | sharingBound
  | routeApplicable
  | dominantDemand
  | positiveCompetingDemandExcluded
  | establishedSharingConstraint
  | nonvacuousTripartiteSharingConstraint
deriving DecidableEq, Repr

/-- Paper-local theory and world interpretation of the neutral calculation. -/
structure TripartiteSharingInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (Regime : Type uRegime) where
  theoryUsesTripartiteSharingModel :
    Theory → TripartiteSharingModel Description System Regime → Prop
  tripartiteSharingModelRepresentsWorld :
    TripartiteSharingModel Description System Regime → World → Prop
  theoryClaim :
    Theory → TripartiteSharingModel Description System Regime →
      TripartiteSharingClaim → Prop
  physicalClaim :
    World → TripartiteSharingModel Description System Regime →
      TripartiteSharingClaim → Prop

/--
The three real values have paper-local meanings.  The context records only
their role in the repeated inequality pattern.
-/
structure TripartiteSharingContext
    (Description : Type uDescription)
    (System : Type uSystem)
    (Regime : Type uRegime) where
  selectedDescription : Description
  selectedFirstSubsystem : System
  selectedSecondSubsystem : System
  selectedThirdSubsystem : System
  selectedRegime : Regime
  validity : ValidityContext Description Regime
  tripartiteSystem :
    Description → System → System → System → Regime → Prop
  firstDemand :
    Description → System → System → System → Regime → Real
  secondDemand :
    Description → System → System → System → Regime → Real
  jointCapacity :
    Description → System → System → System → Regime → Real

namespace TripartiteSharingModel

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {Regime : Type uRegime}

def selectedDominantTripartiteSharingConstraint
    (model : TripartiteSharingModel Description System Regime) :
    DominantTripartiteSharingConstraint Description System Regime where
  description := model.description
  firstSubsystem := model.firstSubsystem
  secondSubsystem := model.secondSubsystem
  thirdSubsystem := model.thirdSubsystem
  firstDemand :=
    model.firstDemand model.description model.firstSubsystem
      model.secondSubsystem model.thirdSubsystem model.regime
  competingDemand :=
    model.secondDemand model.description model.firstSubsystem
      model.secondSubsystem model.thirdSubsystem model.regime
  jointCapacity :=
    model.jointCapacity model.description model.firstSubsystem
      model.secondSubsystem model.thirdSubsystem model.regime
  regime := model.regime

/-- The exact selected model paired with one paper-local derivation. -/
def selectedTripartiteSharingSourceConstraint
    (model : TripartiteSharingModel Description System Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    TripartiteSharingSourceConstraint
      Description System Regime Derivation where
  model := model
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

def selectedPositiveCompetingDemandExclusionPhenomenon
    (model : TripartiteSharingModel Description System Regime) :
    PositiveCompetingDemandExclusionPhenomenon
      Description System Regime where
  description := model.description
  firstSubsystem := model.firstSubsystem
  secondSubsystem := model.secondSubsystem
  thirdSubsystem := model.thirdSubsystem
  competingDemand :=
    model.secondDemand model.description model.firstSubsystem
      model.secondSubsystem model.thirdSubsystem model.regime
  regime := model.regime

/-- The three selected subsystem roles are literally pairwise distinct. -/
def PairwiseDistinctSubsystems
    (model : TripartiteSharingModel Description System Regime) : Prop :=
  model.firstSubsystem ≠ model.secondSubsystem ∧
    model.firstSubsystem ≠ model.thirdSubsystem ∧
      model.secondSubsystem ≠ model.thirdSubsystem

def TripartiteSharingSetup
    (model : TripartiteSharingModel Description System Regime) : Prop :=
  model.validAt model.description model.regime ∧
    model.PairwiseDistinctSubsystems ∧
      model.tripartiteSystem model.description
        model.firstSubsystem model.secondSubsystem model.thirdSubsystem
          model.regime

/-- Exact output of the paper-local monogamy or sharing calculation. -/
def SharingBound
    (model : TripartiteSharingModel Description System Regime) : Prop :=
  model.firstDemand model.description model.firstSubsystem
        model.secondSubsystem model.thirdSubsystem model.regime +
      model.secondDemand model.description model.firstSubsystem
        model.secondSubsystem model.thirdSubsystem model.regime ≤
    model.jointCapacity model.description model.firstSubsystem
      model.secondSubsystem model.thirdSubsystem model.regime

/--
A separate paper-local route says that the first demand consumes at least the
available joint capacity.
-/
def DominantDemand
    (model : TripartiteSharingModel Description System Regime) : Prop :=
  model.jointCapacity model.description model.firstSubsystem
      model.secondSubsystem model.thirdSubsystem model.regime ≤
    model.firstDemand model.description model.firstSubsystem
      model.secondSubsystem model.thirdSubsystem model.regime

def PositiveCompetingDemand
    (model : TripartiteSharingModel Description System Regime) : Prop :=
  0 < model.secondDemand model.description model.firstSubsystem
    model.secondSubsystem model.thirdSubsystem model.regime

def TechnicalRouteApplicable
    (model : TripartiteSharingModel Description System Regime) : Prop :=
  model.TripartiteSharingSetup ∧ model.SharingBound

end TripartiteSharingModel

namespace TripartiteSharingContext

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {Regime : Type uRegime}
  (context : TripartiteSharingContext Description System Regime)

def modelAt
    (description : Description)
    (firstSubsystem secondSubsystem thirdSubsystem : System)
    (regime : Regime) :
    TripartiteSharingModel Description System Regime :=
  {
    description := description
    firstSubsystem := firstSubsystem
    secondSubsystem := secondSubsystem
    thirdSubsystem := thirdSubsystem
    regime := regime
    validAt := context.validity.validAt
    tripartiteSystem := context.tripartiteSystem
    firstDemand := context.firstDemand
    secondDemand := context.secondDemand
    jointCapacity := context.jointCapacity
  }

/--
The unique sharing model fixed by the context's five selected physical values
and five semantic relation or function families.
-/
def selectedModel : TripartiteSharingModel Description System Regime :=
  context.modelAt context.selectedDescription context.selectedFirstSubsystem
    context.selectedSecondSubsystem context.selectedThirdSubsystem
      context.selectedRegime

/--
Exact selected semantics is equality with the context-owned model, not a model
reconstructed from a candidate's own indices.
-/
def SelectedTripartiteSharingSemanticsAt
    (model : TripartiteSharingModel Description System Regime) : Prop :=
  model = context.selectedModel

def TripartiteSharingSetupAt
    (_context : TripartiteSharingContext Description System Regime)
    (model : TripartiteSharingModel Description System Regime) : Prop :=
  model.TripartiteSharingSetup

/-- Exact selected semantics together with the actual three-subsystem setup. -/
def SelectedTripartiteSharingSetupAt
    (model : TripartiteSharingModel Description System Regime) : Prop :=
  context.SelectedTripartiteSharingSemanticsAt model ∧
    context.TripartiteSharingSetupAt model

def PairwiseDistinctSubsystemsAt
    (_context : TripartiteSharingContext Description System Regime)
    (model : TripartiteSharingModel Description System Regime) : Prop :=
  model.PairwiseDistinctSubsystems

def SharingBoundAt
    (_context : TripartiteSharingContext Description System Regime)
    (model : TripartiteSharingModel Description System Regime) : Prop :=
  model.SharingBound

def DominantDemandAt
    (_context : TripartiteSharingContext Description System Regime)
    (model : TripartiteSharingModel Description System Regime) : Prop :=
  model.DominantDemand

def PositiveCompetingDemandAt
    (_context : TripartiteSharingContext Description System Regime)
    (model : TripartiteSharingModel Description System Regime) : Prop :=
  model.PositiveCompetingDemand

def TripartiteSharingConstraintRouteApplicableAt
    (model : TripartiteSharingModel Description System Regime) : Prop :=
  context.SelectedTripartiteSharingSemanticsAt model ∧
    model.TechnicalRouteApplicable

/--
The established conditional result is output-led: it retains exact selected
semantics, the actual tripartite setup, the actual sharing bound, and the
checked exclusion conditional. The route wrapper is reconstructed downstream.
-/
def EstablishedTripartiteSharingConstraintAt
    (model : TripartiteSharingModel Description System Regime) : Prop :=
  context.SelectedTripartiteSharingSetupAt model ∧
    context.SharingBoundAt model ∧
      (context.DominantDemandAt model →
        ¬context.PositiveCompetingDemandAt model)

theorem established_constraint_iff_selected_setup_bound_and_exclusion
    {model : TripartiteSharingModel Description System Regime} :
    context.EstablishedTripartiteSharingConstraintAt model ↔
      context.SelectedTripartiteSharingSetupAt model ∧
        context.SharingBoundAt model ∧
          (context.DominantDemandAt model →
            ¬context.PositiveCompetingDemandAt model) :=
  Iff.rfl

/--
The realized stopping point of the shared exclusion route.  Unlike the
established conditional theorem above, this proposition requires an actual
tripartite setup, actual sharing bound, and actual dominant first demand at
one model.  The conclusion is therefore an actual exclusion of a positive
competing demand rather than an implication with an uninhabited antecedent.

Exact equality with a context-selected model remains semantic-selection data;
it is not counted as an additional physical fact in this direct endpoint.
-/
def NonvacuousTripartiteSharingConstraintAt
    (model : TripartiteSharingModel Description System Regime) : Prop :=
  context.TripartiteSharingSetupAt model ∧
    context.SharingBoundAt model ∧
      context.DominantDemandAt model ∧
        ¬context.PositiveCompetingDemandAt model

/-!
The structural projection retains only the repeated sharing logic. Tangle,
entropy, purity, Hawking thermality, qubits, and black holes remain
paper-local meanings and calculations.
-/
def toStructuralExplanationContext
    (model : TripartiteSharingModel Description System Regime) :
    StructuralExplanationContext
      (TripartiteSharingModel Description System Regime)
      (DominantTripartiteSharingConstraint Description System Regime)
      (PositiveCompetingDemandExclusionPhenomenon
        Description System Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = candidate.selectedDominantTripartiteSharingConstraint ∧
        regime = candidate.regime ∧
          context.TripartiteSharingConstraintRouteApplicableAt candidate ∧
            context.DominantDemandAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon =
        candidate.selectedPositiveCompetingDemandExclusionPhenomenon ∧
        regime = candidate.regime ∧
          context.TripartiteSharingSetupAt candidate ∧
            ¬context.PositiveCompetingDemandAt candidate

/--
Source-sensitive structural semantics. The exact ordinary sharing route and
dominant-demand antecedent must hold, and one selected paper-local derivation
must independently obtain. The excluded-positive-demand phenomenon remains
the same shared physical output.
-/
def toSourceStructuralExplanationContext
    (model : TripartiteSharingModel Description System Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (TripartiteSharingModel Description System Regime)
      (TripartiteSharingSourceConstraint
        Description System Regime Derivation)
      (PositiveCompetingDemandExclusionPhenomenon
        Description System Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedTripartiteSharingSourceConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedDominantTripartiteSharingConstraint
                regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/-- The dominant selected sharing route structurally explains the exclusion. -/
def DirectStructuralTripartiteSharingExclusionExplanationAt
    (model : TripartiteSharingModel Description System Regime) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedPositiveCompetingDemandExclusionPhenomenon
      model.regime

/-- Structural explanation retaining one realized paper-local derivation. -/
def SourceStructuralTripartiteSharingExclusionExplanationAt
    (model : TripartiteSharingModel Description System Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedPositiveCompetingDemandExclusionPhenomenon
        model.regime

def sharingTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model : TripartiteSharingModel Description System Regime) :
    TripartiteSharingTheory Theory Description System Regime :=
  ⟨theory, model⟩

def sharingWorldAt
    {World : Type uWorld}
    (world : World)
    (model : TripartiteSharingModel Description System Regime) :
    TripartiteSharingWorld World Description System Regime :=
  ⟨world, model⟩

def SharedClaimHoldsAt
    (model : TripartiteSharingModel Description System Regime) :
    TripartiteSharingClaim → Prop
  | .selectedTripartiteSharingSemantics =>
      context.SelectedTripartiteSharingSemanticsAt model
  | .selectedTripartiteSharingSetup =>
      context.SelectedTripartiteSharingSetupAt model
  | .selectedTripartiteSetup =>
      context.TripartiteSharingSetupAt model
  | .pairwiseDistinctSubsystems =>
      context.PairwiseDistinctSubsystemsAt model
  | .sharingBound =>
      context.SharingBoundAt model
  | .routeApplicable =>
      context.TripartiteSharingConstraintRouteApplicableAt model
  | .dominantDemand =>
      context.DominantDemandAt model
  | .positiveCompetingDemandExcluded =>
      context.DominantDemandAt model →
        ¬context.PositiveCompetingDemandAt model
  | .establishedSharingConstraint =>
      context.EstablishedTripartiteSharingConstraintAt model
  | .nonvacuousTripartiteSharingConstraint =>
      context.NonvacuousTripartiteSharingConstraintAt model

def toTheoryModelContext
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      TripartiteSharingInterpretation
        Theory World Description System Regime) :
    TheoryModelContext
      (TripartiteSharingWorld World Description System Regime)
      (TripartiteSharingTheory Theory Description System Regime)
      (TripartiteSharingModel Description System Regime)
      TripartiteSharingClaim Unit where
  modelOf model theoryUse :=
    theoryUse.model = model ∧
      context.SelectedTripartiteSharingSetupAt model ∧
        interpretation.theoryUsesTripartiteSharingModel
          theoryUse.theory model
  represents model representedWorld _ :=
    representedWorld.model = model ∧
      context.SelectedTripartiteSharingSetupAt model ∧
        interpretation.tripartiteSharingModelRepresentsWorld
          model representedWorld.world
  modelEntails model claim _ :=
    context.SharedClaimHoldsAt model claim
  theoryEntails theoryUse claim _ :=
    interpretation.theoryUsesTripartiteSharingModel
        theoryUse.theory theoryUse.model ∧
      interpretation.theoryClaim theoryUse.theory theoryUse.model claim
  trueIn representedWorld claim _ :=
    interpretation.tripartiteSharingModelRepresentsWorld
        representedWorld.model representedWorld.world ∧
      interpretation.physicalClaim
        representedWorld.world representedWorld.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      TripartiteSharingInterpretation
        Theory World Description System Regime)
    (theory : Theory) (world : World)
    (model : TripartiteSharingModel Description System Regime) : Prop :=
  let theoryUse := sharingTheoryAt theory model
  let representedWorld := sharingWorldAt world model
  (context.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory model theoryUse ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound model representedWorld ())

def TheoryModelGroundedTripartiteSharingConstraintAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      TripartiteSharingInterpretation
        Theory World Description System Regime)
    (theory : Theory) (world : World)
    (model : TripartiteSharingModel Description System Regime) : Prop :=
  context.EstablishedTripartiteSharingConstraintAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_and_bound_make_route_applicable
    {model : TripartiteSharingModel Description System Regime}
    (selected : context.SelectedTripartiteSharingSemanticsAt model)
    (setup : context.TripartiteSharingSetupAt model)
    (bound : context.SharingBoundAt model) :
    context.TripartiteSharingConstraintRouteApplicableAt model :=
  ⟨selected, setup, bound⟩

theorem dominant_demand_excludes_positive_competing_demand
    {model : TripartiteSharingModel Description System Regime}
    (bound : context.SharingBoundAt model)
    (dominant : context.DominantDemandAt model) :
    ¬context.PositiveCompetingDemandAt model := by
  unfold SharingBoundAt TripartiteSharingModel.SharingBound at bound
  unfold DominantDemandAt TripartiteSharingModel.DominantDemand at dominant
  unfold PositiveCompetingDemandAt
    TripartiteSharingModel.PositiveCompetingDemand
  linarith

theorem applicable_route_establishes_tripartite_sharing_constraint
    {model : TripartiteSharingModel Description System Regime}
    (applicable :
      context.TripartiteSharingConstraintRouteApplicableAt model) :
    context.EstablishedTripartiteSharingConstraintAt model :=
  ⟨⟨applicable.1, applicable.2.1⟩, applicable.2.2,
    fun dominant =>
      context.dominant_demand_excludes_positive_competing_demand
        applicable.2.2 dominant⟩

/--
The selected sharing bound and dominant first demand form a satisfied
constraint necessitating exclusion of a positive competing demand.
-/
theorem
    applicable_route_and_dominant_demand_realize_structural_tripartite_exclusion
    {model : TripartiteSharingModel Description System Regime}
    (applicable :
      context.TripartiteSharingConstraintRouteApplicableAt model)
    (dominant : context.DominantDemandAt model) :
    context.DirectStructuralTripartiteSharingExclusionExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedDominantTripartiteSharingConstraint
        model.selectedPositiveCompetingDemandExclusionPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, applicable, dominant⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedRegime, candidateRoute,
        candidateDominant⟩
    exact
      ⟨rfl, rfl, rfl, candidateRoute.2.1,
        context.dominant_demand_excludes_positive_competing_demand
          candidateRoute.2.2 candidateDominant⟩

/--
A realized paper derivation, the raw applicable sharing route, and the
dominant-demand input explain the exclusion without consuming an established
or nonvacuous endpoint or an ordinary structural explanation.
-/
theorem
    source_derivation_route_and_dominant_demand_realize_source_structural_tripartite_exclusion
    {model : TripartiteSharingModel Description System Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.TripartiteSharingConstraintRouteApplicableAt model)
    (dominant : context.DominantDemandAt model) :
    context.SourceStructuralTripartiteSharingExclusionExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    model
    (model.selectedTripartiteSharingSourceConstraint
      sourceDerivation derivationObtains)
    model.selectedPositiveCompetingDemandExclusionPhenomenon model.regime
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        rfl, rfl, rfl, applicable, dominant⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceRegime, _sourceRealized,
        _sameCandidate, _ordinaryConstraint, _ordinaryRegime,
          candidateRoute, candidateDominant⟩
    exact
      ⟨rfl, rfl, rfl, candidateRoute.2.1,
        context.dominant_demand_excludes_positive_competing_demand
          candidateRoute.2.2 candidateDominant⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem source_structural_tripartite_exclusion_exposes_derivation
    {model : TripartiteSharingModel Description System Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralTripartiteSharingExclusionExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary dominant-
demand exclusion explanation.
-/
theorem source_structural_tripartite_exclusion_entails_ordinary_explanation
    {model : TripartiteSharingModel Description System Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralTripartiteSharingExclusionExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralTripartiteSharingExclusionExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  rcases satisfies with
    ⟨_sameModel, _sourceConstraint, _sourceRegime, _sourceRealized,
      _ordinaryCandidate, _ordinaryConstraint, _ordinaryRegime,
        applicable, dominant⟩
  exact
    context
      |>.applicable_route_and_dominant_demand_realize_structural_tripartite_exclusion
        applicable dominant

/--
A source-sensitive explanation entails the complete direct sharing endpoint;
source provenance cannot replace setup, bound, dominance, or exclusion.
-/
theorem
    source_structural_tripartite_exclusion_entails_nonvacuous_sharing_constraint
    {model : TripartiteSharingModel Description System Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.SourceStructuralTripartiteSharingExclusionExplanationAt
        model sourceDerivation derivationObtains) :
    context.NonvacuousTripartiteSharingConstraintAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  rcases satisfies with
    ⟨_sameModel, _sourceConstraint, _sourceRegime, _sourceRealized,
      _ordinaryCandidate, _ordinaryConstraint, _ordinaryRegime,
        applicable, dominant⟩
  exact
    ⟨applicable.2.1, applicable.2.2, dominant,
      context.dominant_demand_excludes_positive_competing_demand
        applicable.2.2 dominant⟩

theorem established_constraint_exposes_selected_semantics
    {model : TripartiteSharingModel Description System Regime}
    (established :
      context.EstablishedTripartiteSharingConstraintAt model) :
    context.SelectedTripartiteSharingSemanticsAt model :=
  established.1.1

theorem established_constraint_exposes_selected_setup
    {model : TripartiteSharingModel Description System Regime}
    (established :
      context.EstablishedTripartiteSharingConstraintAt model) :
    context.SelectedTripartiteSharingSetupAt model :=
  established.1

theorem established_constraint_exposes_sharing_bound
    {model : TripartiteSharingModel Description System Regime}
    (established :
      context.EstablishedTripartiteSharingConstraintAt model) :
    context.SharingBoundAt model :=
  established.2.1

theorem established_constraint_exposes_complete_route
    {model : TripartiteSharingModel Description System Regime}
    (established :
      context.EstablishedTripartiteSharingConstraintAt model) :
    context.TripartiteSharingConstraintRouteApplicableAt model :=
  ⟨context.established_constraint_exposes_selected_semantics established,
    (context.established_constraint_exposes_selected_setup established).2,
    context.established_constraint_exposes_sharing_bound established⟩

theorem established_constraint_exposes_pairwise_distinct_subsystems
    {model : TripartiteSharingModel Description System Regime}
    (established :
      context.EstablishedTripartiteSharingConstraintAt model) :
    context.PairwiseDistinctSubsystemsAt model :=
  established.1.2.2.1

theorem established_constraint_excludes_joint_demands
    {model : TripartiteSharingModel Description System Regime}
    (established :
      context.EstablishedTripartiteSharingConstraintAt model)
    (dominant : context.DominantDemandAt model) :
    ¬context.PositiveCompetingDemandAt model :=
  established.2.2 dominant

/--
An established conditional route becomes a direct physical exclusion only
when the paper also realizes the dominant-demand antecedent.
-/
theorem
    established_constraint_and_dominant_demand_exhibit_nonvacuous_tripartite_sharing_constraint
    {model : TripartiteSharingModel Description System Regime}
    (established :
      context.EstablishedTripartiteSharingConstraintAt model)
    (dominant : context.DominantDemandAt model) :
    context.NonvacuousTripartiteSharingConstraintAt model :=
  ⟨established.1.2, established.2.1, dominant,
    established.2.2 dominant⟩

/-- The output-led result and realized antecedent reconstruct the explanation. -/
theorem
    established_constraint_and_dominant_demand_realize_structural_explanation
    {model : TripartiteSharingModel Description System Regime}
    (established :
      context.EstablishedTripartiteSharingConstraintAt model)
    (dominant : context.DominantDemandAt model) :
    context.DirectStructuralTripartiteSharingExclusionExplanationAt model :=
  context
    |>.applicable_route_and_dominant_demand_realize_structural_tripartite_exclusion
      (context.established_constraint_exposes_complete_route established)
      dominant

/-- The direct endpoint retains the actual dominant-demand exclusion. -/
theorem nonvacuous_constraint_excludes_positive_competing_demand
    {model : TripartiteSharingModel Description System Regime}
    (nonvacuous :
      context.NonvacuousTripartiteSharingConstraintAt model) :
    ¬context.PositiveCompetingDemandAt model :=
  nonvacuous.2.2.2

theorem established_constraint_realizes_every_shared_claim
    {model : TripartiteSharingModel Description System Regime}
    (established :
      context.EstablishedTripartiteSharingConstraintAt model)
    (dominant : context.DominantDemandAt model) :
    ∀ claim, context.SharedClaimHoldsAt model claim := by
  intro claim
  cases claim with
  | selectedTripartiteSharingSemantics => exact established.1.1
  | selectedTripartiteSharingSetup => exact established.1
  | selectedTripartiteSetup => exact established.1.2
  | pairwiseDistinctSubsystems => exact established.1.2.2.1
  | sharingBound => exact established.2.1
  | routeApplicable =>
      exact context.established_constraint_exposes_complete_route established
  | dominantDemand => exact dominant
  | positiveCompetingDemandExcluded => exact established.2.2
  | establishedSharingConstraint => exact established
  | nonvacuousTripartiteSharingConstraint =>
      exact
        context
          |>.established_constraint_and_dominant_demand_exhibit_nonvacuous_tripartite_sharing_constraint
            established dominant

/--
Ground the actual selected tripartite setup through paper-local theory use,
world representation, and conditional claim transfer. No sharing bound,
dominant demand, applicable route, or exclusion is used.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      TripartiteSharingInterpretation
        Theory World Description System Regime)
    {theory : Theory} {world : World}
    {model : TripartiteSharingModel Description System Regime}
    (selectedSetup : context.SelectedTripartiteSharingSetupAt model)
    (theoryUse :
      interpretation.theoryUsesTripartiteSharingModel theory model)
    (worldRepresentation :
      interpretation.tripartiteSharingModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.SharedClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      ∀ claim,
        context.SharedClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (sharingTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (sharingWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUse⟩
    · intro claim modelClaim
      exact ⟨theoryUse, theoryTransfer claim modelClaim⟩
  · constructor
    · exact ⟨rfl, selectedSetup, worldRepresentation⟩
    · intro claim modelClaim
      exact ⟨worldRepresentation, worldTransfer claim modelClaim⟩

theorem theory_model_grounding_exposes_selected_tripartite_setup
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      TripartiteSharingInterpretation
        Theory World Description System Regime)
    {theory : Theory} {world : World}
    {model : TripartiteSharingModel Description System Regime}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedTripartiteSharingSetupAt model :=
  grounding.1.1.2.1

theorem established_result_and_grounding_establish_grounded_result
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      TripartiteSharingInterpretation
        Theory World Description System Regime)
    {theory : Theory} {world : World}
    {model : TripartiteSharingModel Description System Regime}
    (established :
      context.EstablishedTripartiteSharingConstraintAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedTripartiteSharingConstraintAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_constraint_exposes_complete_technical_route
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      TripartiteSharingInterpretation
        Theory World Description System Regime)
    {theory : Theory} {world : World}
    {model : TripartiteSharingModel Description System Regime}
    (grounded :
      context.TheoryModelGroundedTripartiteSharingConstraintAt
        interpretation theory world model) :
    context.TripartiteSharingConstraintRouteApplicableAt model :=
  context.established_constraint_exposes_complete_route grounded.1

theorem grounded_constraint_exposes_selected_tripartite_setup
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      TripartiteSharingInterpretation
        Theory World Description System Regime)
    {theory : Theory} {world : World}
    {model : TripartiteSharingModel Description System Regime}
    (grounded :
      context.TheoryModelGroundedTripartiteSharingConstraintAt
        interpretation theory world model) :
    context.SelectedTripartiteSharingSetupAt model :=
  context.theory_model_grounding_exposes_selected_tripartite_setup
    interpretation grounded.2

theorem grounded_constraint_exposes_pairwise_distinct_subsystems
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      TripartiteSharingInterpretation
        Theory World Description System Regime)
    {theory : Theory} {world : World}
    {model : TripartiteSharingModel Description System Regime}
    (grounded :
      context.TheoryModelGroundedTripartiteSharingConstraintAt
        interpretation theory world model) :
    context.PairwiseDistinctSubsystemsAt model :=
  (context.grounded_constraint_exposes_selected_tripartite_setup
    interpretation grounded).2.2.1

theorem grounded_constraint_exposes_theory_and_world_bridges
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      TripartiteSharingInterpretation
        Theory World Description System Regime)
    {theory : Theory} {world : World}
    {model : TripartiteSharingModel Description System Regime}
    (grounded :
      context.TheoryModelGroundedTripartiteSharingConstraintAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt
      interpretation theory world model :=
  grounded.2

theorem grounded_constraint_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      TripartiteSharingInterpretation
        Theory World Description System Regime)
    {theory : Theory} {world : World}
    {model : TripartiteSharingModel Description System Regime}
    (grounded :
      context.TheoryModelGroundedTripartiteSharingConstraintAt
        interpretation theory world model)
    (dominant : context.DominantDemandAt model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (sharingTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (sharingWorldAt world model) claim () := by
  intro claim
  have modelClaim :=
    context.established_constraint_realizes_every_shared_claim
      grounded.1 dominant claim
  exact
    ⟨grounded.2.1.2 claim modelClaim,
      grounded.2.2.2 claim modelClaim⟩

namespace Countermodels

inductive TestDescription where
  | selected
deriving DecidableEq

inductive TestSystem where
  | first
  | second
  | third
deriving DecidableEq

inductive TestRegime where
  | selected
deriving DecidableEq

def nominallyTripartiteCollapsedSubsystemContext :
    TripartiteSharingContext TestDescription Unit TestRegime where
  selectedDescription := .selected
  selectedFirstSubsystem := ()
  selectedSecondSubsystem := ()
  selectedThirdSubsystem := ()
  selectedRegime := .selected
  validity := { validAt := fun _ _ => True }
  tripartiteSystem := fun _ _ _ _ _ => True
  firstDemand := fun _ _ _ _ _ => 1
  secondDemand := fun _ _ _ _ _ => 0
  jointCapacity := fun _ _ _ _ _ => 1

def nominallyTripartiteCollapsedSubsystemModel :=
  nominallyTripartiteCollapsedSubsystemContext.selectedModel

/-- A nominal tripartite predicate cannot turn one subsystem into three. -/
theorem nominal_tripartite_predicate_does_not_supply_three_subsystems :
    nominallyTripartiteCollapsedSubsystemModel.tripartiteSystem
        .selected () () () .selected ∧
      ¬nominallyTripartiteCollapsedSubsystemModel.PairwiseDistinctSubsystems ∧
        ¬nominallyTripartiteCollapsedSubsystemModel.TripartiteSharingSetup ∧
          ¬(nominallyTripartiteCollapsedSubsystemContext
            |>.TripartiteSharingConstraintRouteApplicableAt
              nominallyTripartiteCollapsedSubsystemModel) := by
  refine ⟨trivial, ?_, ?_, ?_⟩
  · intro distinct
    exact distinct.1 rfl
  · intro setup
    exact setup.2.1.1 rfl
  · intro applicable
    exact applicable.2.1.2.1.1 rfl

def setupWithoutBound :
    TripartiteSharingContext TestDescription TestSystem TestRegime where
  selectedDescription := .selected
  selectedFirstSubsystem := .first
  selectedSecondSubsystem := .second
  selectedThirdSubsystem := .third
  selectedRegime := .selected
  validity := { validAt := fun _ _ => True }
  tripartiteSystem := fun _ _ _ _ _ => True
  firstDemand := fun _ _ _ _ _ => 2
  secondDemand := fun _ _ _ _ _ => 1
  jointCapacity := fun _ _ _ _ _ => 1

theorem setup_does_not_supply_sharing_bound :
    let model := setupWithoutBound.selectedModel
    setupWithoutBound.TripartiteSharingSetupAt model ∧
      ¬setupWithoutBound.SharingBoundAt model := by
  constructor
  · exact ⟨trivial, ⟨by decide, by decide, by decide⟩, trivial⟩
  · norm_num [setupWithoutBound, selectedModel, modelAt, SharingBoundAt,
      TripartiteSharingModel.SharingBound]

def boundWithoutDominance :
    TripartiteSharingContext TestDescription TestSystem TestRegime where
  selectedDescription := .selected
  selectedFirstSubsystem := .first
  selectedSecondSubsystem := .second
  selectedThirdSubsystem := .third
  selectedRegime := .selected
  validity := { validAt := fun _ _ => True }
  tripartiteSystem := fun _ _ _ _ _ => True
  firstDemand := fun _ _ _ _ _ => 1
  secondDemand := fun _ _ _ _ _ => 1
  jointCapacity := fun _ _ _ _ _ => 3

theorem sharing_bound_does_not_supply_dominant_demand :
    let model := boundWithoutDominance.selectedModel
    boundWithoutDominance.SharingBoundAt model ∧
      ¬boundWithoutDominance.DominantDemandAt model := by
  norm_num [boundWithoutDominance, selectedModel, modelAt, SharingBoundAt,
    TripartiteSharingModel.SharingBound, DominantDemandAt,
    TripartiteSharingModel.DominantDemand]

/--
The implication-valued established result can hold when its dominant-demand
antecedent is false.  It therefore does not by itself exhibit the direct
nonvacuous exclusion.
-/
theorem
    implication_valued_constraint_without_dominance_is_not_directly_nonvacuous :
    let model := boundWithoutDominance.selectedModel
    boundWithoutDominance.EstablishedTripartiteSharingConstraintAt model ∧
      ¬boundWithoutDominance.NonvacuousTripartiteSharingConstraintAt
        model := by
  let model := boundWithoutDominance.selectedModel
  have boundAndNoDominance :
      boundWithoutDominance.SharingBoundAt model ∧
        ¬boundWithoutDominance.DominantDemandAt model := by
    simpa [model] using sharing_bound_does_not_supply_dominant_demand
  have setup :
      boundWithoutDominance.TripartiteSharingSetupAt model := by
    exact ⟨trivial, ⟨by decide, by decide, by decide⟩, trivial⟩
  have applicable :
      boundWithoutDominance.TripartiteSharingConstraintRouteApplicableAt
        model :=
    boundWithoutDominance.setup_and_bound_make_route_applicable
      (model := model) rfl setup boundAndNoDominance.1
  have established :
      boundWithoutDominance.EstablishedTripartiteSharingConstraintAt
        model :=
    boundWithoutDominance
      |>.applicable_route_establishes_tripartite_sharing_constraint
        applicable
  refine ⟨established, ?_⟩
  intro direct
  exact boundAndNoDominance.2 direct.2.2.1

def dominanceWithoutBound :
    TripartiteSharingContext TestDescription TestSystem TestRegime where
  selectedDescription := .selected
  selectedFirstSubsystem := .first
  selectedSecondSubsystem := .second
  selectedThirdSubsystem := .third
  selectedRegime := .selected
  validity := { validAt := fun _ _ => True }
  tripartiteSystem := fun _ _ _ _ _ => True
  firstDemand := fun _ _ _ _ _ => 1
  secondDemand := fun _ _ _ _ _ => 1
  jointCapacity := fun _ _ _ _ _ => 1

theorem dominance_without_bound_allows_positive_competing_demand :
    let model := dominanceWithoutBound.selectedModel
    dominanceWithoutBound.DominantDemandAt model ∧
      dominanceWithoutBound.PositiveCompetingDemandAt model ∧
        ¬dominanceWithoutBound.SharingBoundAt model := by
  norm_num [dominanceWithoutBound, selectedModel, modelAt, DominantDemandAt,
    TripartiteSharingModel.DominantDemand, PositiveCompetingDemandAt,
    TripartiteSharingModel.PositiveCompetingDemand, SharingBoundAt,
    TripartiteSharingModel.SharingBound]

def allTripartiteClaimsDeclaredTrue :
    TripartiteSharingInterpretation
      Unit Unit TestDescription TestSystem TestRegime where
  theoryUsesTripartiteSharingModel := fun _ _ => True
  tripartiteSharingModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def collapsedTripartiteClaimsDeclaredTrue :
    TripartiteSharingInterpretation
      Unit Unit TestDescription Unit TestRegime where
  theoryUsesTripartiteSharingModel := fun _ _ => True
  tripartiteSharingModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def selectedGroundingWithoutSharingRoute :
    let model := setupWithoutBound.selectedModel
    setupWithoutBound.TheoryModelGroundingAt
      allTripartiteClaimsDeclaredTrue () () model := by
  dsimp only
  apply
    setupWithoutBound
      |>.theory_model_inputs_establish_grounding
        allTripartiteClaimsDeclaredTrue
  · exact ⟨rfl, setup_does_not_supply_sharing_bound.1⟩
  · trivial
  · trivial
  · intro _claim _modelClaim
    trivial
  · intro _claim _modelClaim
    trivial

theorem theory_model_grounding_does_not_supply_sharing_route :
    let model := setupWithoutBound.selectedModel
    setupWithoutBound.TheoryModelGroundingAt
        allTripartiteClaimsDeclaredTrue () () model ∧
      ¬setupWithoutBound.TripartiteSharingConstraintRouteApplicableAt
        model := by
  dsimp only
  exact
    ⟨selectedGroundingWithoutSharingRoute,
      fun route => setup_does_not_supply_sharing_bound.2 route.2.2⟩

theorem selected_tripartite_setup_can_ground_without_sharing_bound :
    let model := setupWithoutBound.selectedModel
    setupWithoutBound.TheoryModelGroundingAt
        allTripartiteClaimsDeclaredTrue () () model ∧
      setupWithoutBound.SelectedTripartiteSharingSetupAt model ∧
        ¬setupWithoutBound.SharingBoundAt model ∧
          ¬setupWithoutBound.EstablishedTripartiteSharingConstraintAt
            model := by
  dsimp only
  have noBound := setup_does_not_supply_sharing_bound.2
  refine
    ⟨selectedGroundingWithoutSharingRoute,
      ⟨rfl, setup_does_not_supply_sharing_bound.1⟩, noBound, ?_⟩
  intro established
  exact noBound established.2.1

theorem sharing_outputs_without_tripartite_setup_cannot_ground :
    nominallyTripartiteCollapsedSubsystemContext.SelectedTripartiteSharingSemanticsAt
        nominallyTripartiteCollapsedSubsystemModel ∧
      nominallyTripartiteCollapsedSubsystemContext.SharingBoundAt
          nominallyTripartiteCollapsedSubsystemModel ∧
        nominallyTripartiteCollapsedSubsystemContext.DominantDemandAt
            nominallyTripartiteCollapsedSubsystemModel ∧
          ¬nominallyTripartiteCollapsedSubsystemContext.PositiveCompetingDemandAt
              nominallyTripartiteCollapsedSubsystemModel ∧
            ¬nominallyTripartiteCollapsedSubsystemContext.TripartiteSharingSetupAt
                nominallyTripartiteCollapsedSubsystemModel ∧
              ¬nominallyTripartiteCollapsedSubsystemContext.TheoryModelGroundingAt
                  collapsedTripartiteClaimsDeclaredTrue () ()
                    nominallyTripartiteCollapsedSubsystemModel := by
  have noSetup :=
    nominal_tripartite_predicate_does_not_supply_three_subsystems.2.2.1
  refine ⟨rfl, ?_, ?_, ?_, noSetup, ?_⟩
  · norm_num [nominallyTripartiteCollapsedSubsystemModel,
      nominallyTripartiteCollapsedSubsystemContext, selectedModel, modelAt,
      SharingBoundAt, TripartiteSharingModel.SharingBound]
  · norm_num [nominallyTripartiteCollapsedSubsystemModel,
      nominallyTripartiteCollapsedSubsystemContext, selectedModel, modelAt,
      DominantDemandAt, TripartiteSharingModel.DominantDemand]
  · norm_num [nominallyTripartiteCollapsedSubsystemModel,
      nominallyTripartiteCollapsedSubsystemContext, selectedModel, modelAt,
      PositiveCompetingDemandAt,
      TripartiteSharingModel.PositiveCompetingDemand]
  · intro grounding
    exact noSetup
      (nominallyTripartiteCollapsedSubsystemContext
        |>.theory_model_grounding_exposes_selected_tripartite_setup
          collapsedTripartiteClaimsDeclaredTrue grounding).2

theorem theory_and_world_claims_do_not_reconstruct_sharing_route :
    let model := setupWithoutBound.selectedModel
    let semantics :=
      setupWithoutBound.toTheoryModelContext
        allTripartiteClaimsDeclaredTrue
    (∀ claim,
      semantics.theoryEntails
        (sharingTheoryAt () model) claim ()) ∧
      (∀ claim,
        semantics.trueIn
          (sharingWorldAt () model) claim ()) ∧
        ¬setupWithoutBound.TripartiteSharingConstraintRouteApplicableAt
          model := by
  dsimp
  constructor
  · intro claim
    exact ⟨trivial, trivial⟩
  · constructor
    · intro claim
      exact ⟨trivial, trivial⟩
    · intro route
      exact setup_does_not_supply_sharing_bound.2 route.2.2

def rejectedTripartiteInterpretation :
    TripartiteSharingInterpretation
      Unit Unit TestDescription TestSystem TestRegime where
  theoryUsesTripartiteSharingModel := fun _ _ => True
  tripartiteSharingModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => False
  physicalClaim := fun _ _ _ => True

def completedTripartiteSharing :
    TripartiteSharingContext TestDescription TestSystem TestRegime where
  selectedDescription := .selected
  selectedFirstSubsystem := .first
  selectedSecondSubsystem := .second
  selectedThirdSubsystem := .third
  selectedRegime := .selected
  validity := { validAt := fun _ _ => True }
  tripartiteSystem := fun _ _ _ _ _ => True
  firstDemand := fun _ _ _ _ _ => 1
  secondDemand := fun _ _ _ _ _ => 0
  jointCapacity := fun _ _ _ _ _ => 1

theorem completed_sharing_constraint_does_not_supply_theory_model_grounding :
    let model := completedTripartiteSharing.selectedModel
    completedTripartiteSharing.EstablishedTripartiteSharingConstraintAt
        model ∧
      ¬completedTripartiteSharing.TheoryModelGroundingAt
        rejectedTripartiteInterpretation () () model := by
  let model := completedTripartiteSharing.selectedModel
  have applicable :
      completedTripartiteSharing
        |>.TripartiteSharingConstraintRouteApplicableAt model := by
    refine ⟨rfl, ?_, ?_⟩
    · trivial
    · norm_num [model, completedTripartiteSharing, selectedModel, modelAt,
        TripartiteSharingModel.SharingBound]
  have established :
      completedTripartiteSharing
        |>.EstablishedTripartiteSharingConstraintAt model :=
    completedTripartiteSharing
      |>.applicable_route_establishes_tripartite_sharing_constraint
        applicable
  refine ⟨established, ?_⟩
  intro grounding
  exact
    (grounding.1.2 .selectedTripartiteSharingSemantics
      established.1.1).2

theorem completed_sharing_constraint_realizes_structural_explanation :
    let model := completedTripartiteSharing.selectedModel
    completedTripartiteSharing
      |>.DirectStructuralTripartiteSharingExclusionExplanationAt model := by
  let model := completedTripartiteSharing.selectedModel
  apply
    completedTripartiteSharing
      |>.applicable_route_and_dominant_demand_realize_structural_tripartite_exclusion
  · refine ⟨rfl, ?_, ?_⟩
    · trivial
    · norm_num [model, completedTripartiteSharing, selectedModel, modelAt,
        TripartiteSharingModel.SharingBound]
  · norm_num [model, completedTripartiteSharing, selectedModel, modelAt,
      DominantDemandAt, TripartiteSharingModel.DominantDemand]

/--
Complete sharing, the ordinary structural explanation, and the exclusion
phenomenon do not reconstruct which paper-local calculation supplied the
sharing route.
-/
theorem
    complete_sharing_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    let model := completedTripartiteSharing.selectedModel
    completedTripartiteSharing.EstablishedTripartiteSharingConstraintAt
        model ∧
      (completedTripartiteSharing
        |>.TripartiteSharingConstraintRouteApplicableAt model) ∧
        (completedTripartiteSharing
          |>.DirectStructuralTripartiteSharingExclusionExplanationAt
            model) ∧
          ((completedTripartiteSharing
            |>.toSourceStructuralExplanationContext
              model () (fun _ : Unit => False))
            |>.phenomenonObtains model
              model.selectedPositiveCompetingDemandExclusionPhenomenon
                model.regime) ∧
            ¬(completedTripartiteSharing
              |>.SourceStructuralTripartiteSharingExclusionExplanationAt
                model () (fun _ : Unit => False)) := by
  let model := completedTripartiteSharing.selectedModel
  have applicable :
      completedTripartiteSharing
        |>.TripartiteSharingConstraintRouteApplicableAt model := by
    refine ⟨rfl, ?_, ?_⟩
    · trivial
    · norm_num [model, completedTripartiteSharing, selectedModel, modelAt,
        TripartiteSharingModel.SharingBound]
  have dominant :
      completedTripartiteSharing.DominantDemandAt model := by
    norm_num [model, completedTripartiteSharing, selectedModel, modelAt,
      DominantDemandAt, TripartiteSharingModel.DominantDemand]
  have established :=
    completedTripartiteSharing
      |>.applicable_route_establishes_tripartite_sharing_constraint
        applicable
  have ordinary :=
    completedTripartiteSharing
      |>.applicable_route_and_dominant_demand_realize_structural_tripartite_exclusion
        applicable dominant
  have phenomenon :=
    structural_explanation_entails_explained_phenomenon
      (completedTripartiteSharing.toStructuralExplanationContext model)
      model model.selectedPositiveCompetingDemandExclusionPhenomenon
        model.regime ordinary
  refine ⟨established, applicable, ordinary, phenomenon, ?_⟩
  intro sourceExplanation
  rcases sourceExplanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/--
The selected triple and excluded positive demand obtain, but no sharing bound
does. Occurrence of the exclusion therefore does not explain itself.
-/
def excludedCompetingDemandWithoutSharingBound :
    TripartiteSharingContext TestDescription TestSystem TestRegime where
  selectedDescription := .selected
  selectedFirstSubsystem := .first
  selectedSecondSubsystem := .second
  selectedThirdSubsystem := .third
  selectedRegime := .selected
  validity := { validAt := fun _ _ => True }
  tripartiteSystem := fun _ _ _ _ _ => True
  firstDemand := fun _ _ _ _ _ => 2
  secondDemand := fun _ _ _ _ _ => 0
  jointCapacity := fun _ _ _ _ _ => 1

theorem
    competing_demand_exclusion_without_sharing_bound_does_not_structurally_explain_exclusion :
    let model := excludedCompetingDemandWithoutSharingBound.selectedModel
    ((excludedCompetingDemandWithoutSharingBound
        |>.toStructuralExplanationContext model)
      |>.phenomenonObtains model
        model.selectedPositiveCompetingDemandExclusionPhenomenon
          model.regime) ∧
      ¬(excludedCompetingDemandWithoutSharingBound
        |>.DirectStructuralTripartiteSharingExclusionExplanationAt model) := by
  let model := excludedCompetingDemandWithoutSharingBound.selectedModel
  have setup :
      excludedCompetingDemandWithoutSharingBound
        |>.TripartiteSharingSetupAt model := by
    exact ⟨trivial, ⟨by decide, by decide, by decide⟩, trivial⟩
  have noPositive :
      ¬(excludedCompetingDemandWithoutSharingBound
        |>.PositiveCompetingDemandAt model) := by
    norm_num [model, excludedCompetingDemandWithoutSharingBound, selectedModel,
      modelAt, PositiveCompetingDemandAt,
      TripartiteSharingModel.PositiveCompetingDemand]
  have noBound :
      ¬(excludedCompetingDemandWithoutSharingBound
        |>.SharingBoundAt model) := by
    norm_num [model, excludedCompetingDemandWithoutSharingBound, selectedModel,
      modelAt, SharingBoundAt, TripartiteSharingModel.SharingBound]
  constructor
  · exact ⟨rfl, rfl, rfl, setup, noPositive⟩
  · intro explanation
    rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
    have route := satisfies.2.2.2.1
    exact noBound route.2.2

inductive SensitivitySubsystem where
  | first
  | second
  | third
  | alternate
deriving DecidableEq

def selectedSemanticsContext :
    TripartiteSharingContext Bool SensitivitySubsystem Bool where
  selectedDescription := false
  selectedFirstSubsystem := .first
  selectedSecondSubsystem := .second
  selectedThirdSubsystem := .third
  selectedRegime := false
  validity :=
    { validAt := fun description regime =>
        description = false ∧ regime = false }
  tripartiteSystem :=
    fun description firstSubsystem secondSubsystem thirdSubsystem regime =>
      description = false ∧ firstSubsystem = .first ∧
        secondSubsystem = .second ∧ thirdSubsystem = .third ∧
          regime = false
  firstDemand := fun description firstSubsystem secondSubsystem
      thirdSubsystem regime =>
    if description = false ∧ firstSubsystem = .first ∧
        secondSubsystem = .second ∧ thirdSubsystem = .third ∧
          regime = false then 2 else 0
  secondDemand := fun description firstSubsystem secondSubsystem
      thirdSubsystem regime =>
    if description = false ∧ firstSubsystem = .first ∧
        secondSubsystem = .second ∧ thirdSubsystem = .third ∧
          regime = false then 0 else 1
  jointCapacity := fun description firstSubsystem secondSubsystem
      thirdSubsystem regime =>
    if description = false ∧ firstSubsystem = .first ∧
        secondSubsystem = .second ∧ thirdSubsystem = .third ∧
          regime = false then 2 else 0

def selectedSemanticsModel :
    TripartiteSharingModel Bool SensitivitySubsystem Bool :=
  selectedSemanticsContext.selectedModel

def changedDescriptionModel :
    TripartiteSharingModel Bool SensitivitySubsystem Bool :=
  { selectedSemanticsModel with description := true }

def changedFirstSubsystemModel :
    TripartiteSharingModel Bool SensitivitySubsystem Bool :=
  { selectedSemanticsModel with firstSubsystem := .alternate }

def changedSecondSubsystemModel :
    TripartiteSharingModel Bool SensitivitySubsystem Bool :=
  { selectedSemanticsModel with secondSubsystem := .alternate }

def changedThirdSubsystemModel :
    TripartiteSharingModel Bool SensitivitySubsystem Bool :=
  { selectedSemanticsModel with thirdSubsystem := .alternate }

def changedRegimeModel :
    TripartiteSharingModel Bool SensitivitySubsystem Bool :=
  { selectedSemanticsModel with regime := true }

def changedValidityModel :
    TripartiteSharingModel Bool SensitivitySubsystem Bool :=
  { selectedSemanticsModel with validAt := fun _ _ => False }

def changedTripartiteSystemModel :
    TripartiteSharingModel Bool SensitivitySubsystem Bool :=
  { selectedSemanticsModel with tripartiteSystem := fun _ _ _ _ _ => False }

def changedFirstDemandModel :
    TripartiteSharingModel Bool SensitivitySubsystem Bool :=
  { selectedSemanticsModel with firstDemand := fun _ _ _ _ _ => 1 }

def changedSecondDemandModel :
    TripartiteSharingModel Bool SensitivitySubsystem Bool :=
  { selectedSemanticsModel with secondDemand := fun _ _ _ _ _ => 1 }

def changedJointCapacityModel :
    TripartiteSharingModel Bool SensitivitySubsystem Bool :=
  { selectedSemanticsModel with jointCapacity := fun _ _ _ _ _ => 3 }

/--
The finite selected model realizes the complete route with a positive first
demand and capacity. The first demand saturates the capacity, so the checked
shared inference excludes a positive competing demand.
-/
theorem selected_semantics_model_has_nonvacuous_saturated_sharing_route :
    selectedSemanticsContext.EstablishedTripartiteSharingConstraintAt
        selectedSemanticsModel ∧
      selectedSemanticsContext.DominantDemandAt selectedSemanticsModel ∧
      ¬selectedSemanticsContext.PositiveCompetingDemandAt
        selectedSemanticsModel ∧
      0 < selectedSemanticsModel.firstDemand
        selectedSemanticsModel.description
        selectedSemanticsModel.firstSubsystem
        selectedSemanticsModel.secondSubsystem
        selectedSemanticsModel.thirdSubsystem
        selectedSemanticsModel.regime ∧
      0 < selectedSemanticsModel.jointCapacity
        selectedSemanticsModel.description
        selectedSemanticsModel.firstSubsystem
        selectedSemanticsModel.secondSubsystem
        selectedSemanticsModel.thirdSubsystem
        selectedSemanticsModel.regime := by
  have setup :
      selectedSemanticsContext.TripartiteSharingSetupAt
        selectedSemanticsModel := by
    simp [TripartiteSharingSetupAt,
      TripartiteSharingModel.TripartiteSharingSetup,
      TripartiteSharingModel.PairwiseDistinctSubsystems,
      selectedSemanticsModel, selectedSemanticsContext, selectedModel,
      modelAt]
  have bound :
      selectedSemanticsContext.SharingBoundAt selectedSemanticsModel := by
    norm_num [SharingBoundAt, TripartiteSharingModel.SharingBound,
      selectedSemanticsModel, selectedSemanticsContext, selectedModel,
      modelAt]
  have applicable :=
    selectedSemanticsContext.setup_and_bound_make_route_applicable
      (model := selectedSemanticsModel) rfl setup bound
  have established :=
    selectedSemanticsContext
      |>.applicable_route_establishes_tripartite_sharing_constraint
        applicable
  have dominant :
      selectedSemanticsContext.DominantDemandAt
        selectedSemanticsModel := by
    norm_num [DominantDemandAt, TripartiteSharingModel.DominantDemand,
      selectedSemanticsModel, selectedSemanticsContext, selectedModel,
      modelAt]
  refine
    ⟨established, dominant,
      selectedSemanticsContext
        |>.established_constraint_excludes_joint_demands established dominant,
      ?_, ?_⟩
  · norm_num [selectedSemanticsModel, selectedSemanticsContext,
      selectedModel, modelAt]
  · norm_num [selectedSemanticsModel, selectedSemanticsContext,
      selectedModel, modelAt]

/-- The selected finite model reaches the direct, antecedent-realized end. -/
theorem
    selected_semantics_model_exhibits_nonvacuous_tripartite_sharing_constraint :
    selectedSemanticsContext.NonvacuousTripartiteSharingConstraintAt
      selectedSemanticsModel := by
  rcases selected_semantics_model_has_nonvacuous_saturated_sharing_route with
    ⟨established, dominant, _excluded, _positiveFirst, _positiveCapacity⟩
  exact
    selectedSemanticsContext
      |>.established_constraint_and_dominant_demand_exhibit_nonvacuous_tripartite_sharing_constraint
        established dominant

/-- Every selected physical index changes the complete route setup. -/
theorem all_five_selected_tripartite_indices_are_semantically_active :
    (selectedSemanticsContext.TripartiteSharingSetupAt
        selectedSemanticsModel ∧
      ¬selectedSemanticsContext.TripartiteSharingSetupAt
        changedDescriptionModel) ∧
    (selectedSemanticsContext.TripartiteSharingSetupAt
        selectedSemanticsModel ∧
      ¬selectedSemanticsContext.TripartiteSharingSetupAt
        changedFirstSubsystemModel) ∧
    (selectedSemanticsContext.TripartiteSharingSetupAt
        selectedSemanticsModel ∧
      ¬selectedSemanticsContext.TripartiteSharingSetupAt
        changedSecondSubsystemModel) ∧
    (selectedSemanticsContext.TripartiteSharingSetupAt
        selectedSemanticsModel ∧
      ¬selectedSemanticsContext.TripartiteSharingSetupAt
        changedThirdSubsystemModel) ∧
    (selectedSemanticsContext.TripartiteSharingSetupAt
        selectedSemanticsModel ∧
      ¬selectedSemanticsContext.TripartiteSharingSetupAt
        changedRegimeModel) := by
  simp [TripartiteSharingSetupAt,
    TripartiteSharingModel.TripartiteSharingSetup,
    TripartiteSharingModel.PairwiseDistinctSubsystems,
    selectedSemanticsModel, selectedSemanticsContext,
    changedDescriptionModel, changedFirstSubsystemModel,
    changedSecondSubsystemModel, changedThirdSubsystemModel,
    changedRegimeModel, selectedModel, modelAt]

/-- Every retained predicate or function changes selected route semantics. -/
theorem all_five_tripartite_relation_families_change_selected_route_semantics :
    (selectedSemanticsModel.validAt false false ∧
      ¬changedValidityModel.validAt false false) ∧
    (selectedSemanticsModel.tripartiteSystem
        false .first .second .third false ∧
      ¬changedTripartiteSystemModel.tripartiteSystem
        false .first .second .third false) ∧
    (selectedSemanticsContext.DominantDemandAt selectedSemanticsModel ∧
      ¬selectedSemanticsContext.DominantDemandAt changedFirstDemandModel) ∧
    (selectedSemanticsContext.SharingBoundAt selectedSemanticsModel ∧
      ¬selectedSemanticsContext.SharingBoundAt changedSecondDemandModel) ∧
    (selectedSemanticsContext.DominantDemandAt selectedSemanticsModel ∧
      ¬selectedSemanticsContext.DominantDemandAt
        changedJointCapacityModel) := by
  norm_num [DominantDemandAt, TripartiteSharingModel.DominantDemand,
    SharingBoundAt, TripartiteSharingModel.SharingBound,
    selectedSemanticsModel, selectedSemanticsContext,
    changedValidityModel, changedTripartiteSystemModel,
    changedFirstDemandModel, changedSecondDemandModel,
    changedJointCapacityModel, selectedModel, modelAt]

/-- Every selected physical index changes the direct endpoint itself. -/
theorem
    all_five_selected_tripartite_indices_directly_change_nonvacuous_constraint :
    (selectedSemanticsContext.NonvacuousTripartiteSharingConstraintAt
        selectedSemanticsModel ∧
      ¬selectedSemanticsContext.NonvacuousTripartiteSharingConstraintAt
        changedDescriptionModel) ∧
    (selectedSemanticsContext.NonvacuousTripartiteSharingConstraintAt
        selectedSemanticsModel ∧
      ¬selectedSemanticsContext.NonvacuousTripartiteSharingConstraintAt
        changedFirstSubsystemModel) ∧
    (selectedSemanticsContext.NonvacuousTripartiteSharingConstraintAt
        selectedSemanticsModel ∧
      ¬selectedSemanticsContext.NonvacuousTripartiteSharingConstraintAt
        changedSecondSubsystemModel) ∧
    (selectedSemanticsContext.NonvacuousTripartiteSharingConstraintAt
        selectedSemanticsModel ∧
      ¬selectedSemanticsContext.NonvacuousTripartiteSharingConstraintAt
        changedThirdSubsystemModel) ∧
    (selectedSemanticsContext.NonvacuousTripartiteSharingConstraintAt
        selectedSemanticsModel ∧
      ¬selectedSemanticsContext.NonvacuousTripartiteSharingConstraintAt
        changedRegimeModel) := by
  norm_num [NonvacuousTripartiteSharingConstraintAt,
    TripartiteSharingSetupAt, SharingBoundAt, DominantDemandAt,
    PositiveCompetingDemandAt,
    TripartiteSharingModel.TripartiteSharingSetup,
    TripartiteSharingModel.PairwiseDistinctSubsystems,
    TripartiteSharingModel.SharingBound,
    TripartiteSharingModel.DominantDemand,
    TripartiteSharingModel.PositiveCompetingDemand,
    selectedSemanticsModel, selectedSemanticsContext,
    changedDescriptionModel, changedFirstSubsystemModel,
    changedSecondSubsystemModel, changedThirdSubsystemModel,
    changedRegimeModel, selectedModel, modelAt]; simp_all

/-- Every retained relation or function changes the direct endpoint itself. -/
theorem
    all_five_tripartite_relation_families_directly_change_nonvacuous_constraint :
    (selectedSemanticsContext.NonvacuousTripartiteSharingConstraintAt
        selectedSemanticsModel ∧
      ¬selectedSemanticsContext.NonvacuousTripartiteSharingConstraintAt
        changedValidityModel) ∧
    (selectedSemanticsContext.NonvacuousTripartiteSharingConstraintAt
        selectedSemanticsModel ∧
      ¬selectedSemanticsContext.NonvacuousTripartiteSharingConstraintAt
        changedTripartiteSystemModel) ∧
    (selectedSemanticsContext.NonvacuousTripartiteSharingConstraintAt
        selectedSemanticsModel ∧
      ¬selectedSemanticsContext.NonvacuousTripartiteSharingConstraintAt
        changedFirstDemandModel) ∧
    (selectedSemanticsContext.NonvacuousTripartiteSharingConstraintAt
        selectedSemanticsModel ∧
      ¬selectedSemanticsContext.NonvacuousTripartiteSharingConstraintAt
        changedSecondDemandModel) ∧
    (selectedSemanticsContext.NonvacuousTripartiteSharingConstraintAt
        selectedSemanticsModel ∧
      ¬selectedSemanticsContext.NonvacuousTripartiteSharingConstraintAt
        changedJointCapacityModel) := by
  norm_num [NonvacuousTripartiteSharingConstraintAt,
    TripartiteSharingSetupAt, SharingBoundAt, DominantDemandAt,
    PositiveCompetingDemandAt,
    TripartiteSharingModel.TripartiteSharingSetup,
    TripartiteSharingModel.PairwiseDistinctSubsystems,
    TripartiteSharingModel.SharingBound,
    TripartiteSharingModel.DominantDemand,
    TripartiteSharingModel.PositiveCompetingDemand,
    selectedSemanticsModel, selectedSemanticsContext,
    changedValidityModel, changedTripartiteSystemModel,
    changedFirstDemandModel, changedSecondDemandModel,
    changedJointCapacityModel, selectedModel, modelAt]; simp_all

/-- All ten realized model components are active in the direct endpoint. -/
theorem
    all_ten_tripartite_components_directly_change_nonvacuous_constraint :
    (selectedSemanticsContext.NonvacuousTripartiteSharingConstraintAt
        selectedSemanticsModel ∧
      ¬selectedSemanticsContext.NonvacuousTripartiteSharingConstraintAt
        changedDescriptionModel ∧
      ¬selectedSemanticsContext.NonvacuousTripartiteSharingConstraintAt
        changedFirstSubsystemModel ∧
      ¬selectedSemanticsContext.NonvacuousTripartiteSharingConstraintAt
        changedSecondSubsystemModel ∧
      ¬selectedSemanticsContext.NonvacuousTripartiteSharingConstraintAt
        changedThirdSubsystemModel ∧
      ¬selectedSemanticsContext.NonvacuousTripartiteSharingConstraintAt
        changedRegimeModel) ∧
    (¬selectedSemanticsContext.NonvacuousTripartiteSharingConstraintAt
        changedValidityModel ∧
      ¬selectedSemanticsContext.NonvacuousTripartiteSharingConstraintAt
        changedTripartiteSystemModel ∧
      ¬selectedSemanticsContext.NonvacuousTripartiteSharingConstraintAt
        changedFirstDemandModel ∧
      ¬selectedSemanticsContext.NonvacuousTripartiteSharingConstraintAt
        changedSecondDemandModel ∧
      ¬selectedSemanticsContext.NonvacuousTripartiteSharingConstraintAt
        changedJointCapacityModel) := by
  rcases
      all_five_selected_tripartite_indices_directly_change_nonvacuous_constraint with
    ⟨⟨direct, changedDescription⟩, ⟨_direct, changedFirst⟩,
      ⟨_direct, changedSecond⟩, ⟨_direct, changedThird⟩,
      ⟨_direct, changedRegime⟩⟩
  rcases
      all_five_tripartite_relation_families_directly_change_nonvacuous_constraint with
    ⟨⟨_direct, changedValidity⟩, ⟨_direct, changedSystem⟩,
      ⟨_direct, changedFirstDemand⟩, ⟨_direct, changedSecondDemand⟩,
      ⟨_direct, changedCapacity⟩⟩
  exact
    ⟨⟨direct, changedDescription, changedFirst, changedSecond,
        changedThird, changedRegime⟩,
      changedValidity, changedSystem, changedFirstDemand,
        changedSecondDemand, changedCapacity⟩

theorem all_five_selected_tripartite_indices_are_observable :
    selectedSemanticsContext.SelectedTripartiteSharingSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedTripartiteSharingSemanticsAt
        changedDescriptionModel) ∧
      (¬selectedSemanticsContext.SelectedTripartiteSharingSemanticsAt
        changedFirstSubsystemModel) ∧
      (¬selectedSemanticsContext.SelectedTripartiteSharingSemanticsAt
        changedSecondSubsystemModel) ∧
      (¬selectedSemanticsContext.SelectedTripartiteSharingSemanticsAt
        changedThirdSubsystemModel) ∧
        ¬selectedSemanticsContext.SelectedTripartiteSharingSemanticsAt
          changedRegimeModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro equal
    have changed := congrArg (fun model => model.description) equal
    simp [changedDescriptionModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.firstSubsystem) equal
    simp [changedFirstSubsystemModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.secondSubsystem) equal
    simp [changedSecondSubsystemModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.thirdSubsystem) equal
    simp [changedThirdSubsystemModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.regime) equal
    simp [changedRegimeModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed

theorem all_five_tripartite_relation_families_are_observable :
    (¬selectedSemanticsContext.SelectedTripartiteSharingSemanticsAt
        changedValidityModel) ∧
      (¬selectedSemanticsContext.SelectedTripartiteSharingSemanticsAt
        changedTripartiteSystemModel) ∧
      (¬selectedSemanticsContext.SelectedTripartiteSharingSemanticsAt
        changedFirstDemandModel) ∧
      (¬selectedSemanticsContext.SelectedTripartiteSharingSemanticsAt
        changedSecondDemandModel) ∧
      ¬selectedSemanticsContext.SelectedTripartiteSharingSemanticsAt
        changedJointCapacityModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed :=
      congrArg (fun model => model.validAt false false) selected
    simp [changedValidityModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.tripartiteSystem
          false .first .second .third false)
        selected
    simp [changedTripartiteSystemModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.firstDemand
          false .first .second .third false)
        selected
    norm_num [changedFirstDemandModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.secondDemand
          false .first .second .third false)
        selected
    norm_num [changedSecondDemandModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.jointCapacity
          false .first .second .third false)
        selected
    norm_num [changedJointCapacityModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed

theorem selected_tripartite_sharing_indices_and_relations_are_not_semantically_inert :
    (selectedSemanticsContext.SelectedTripartiteSharingSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedTripartiteSharingSemanticsAt
        changedDescriptionModel) ∧
      (¬selectedSemanticsContext.SelectedTripartiteSharingSemanticsAt
        changedFirstSubsystemModel) ∧
      (¬selectedSemanticsContext.SelectedTripartiteSharingSemanticsAt
        changedSecondSubsystemModel) ∧
      (¬selectedSemanticsContext.SelectedTripartiteSharingSemanticsAt
        changedThirdSubsystemModel) ∧
        ¬selectedSemanticsContext.SelectedTripartiteSharingSemanticsAt
          changedRegimeModel) ∧
    ((¬selectedSemanticsContext.SelectedTripartiteSharingSemanticsAt
        changedValidityModel) ∧
      (¬selectedSemanticsContext.SelectedTripartiteSharingSemanticsAt
        changedTripartiteSystemModel) ∧
      (¬selectedSemanticsContext.SelectedTripartiteSharingSemanticsAt
        changedFirstDemandModel) ∧
      (¬selectedSemanticsContext.SelectedTripartiteSharingSemanticsAt
        changedSecondDemandModel) ∧
      ¬selectedSemanticsContext.SelectedTripartiteSharingSemanticsAt
        changedJointCapacityModel) :=
  ⟨all_five_selected_tripartite_indices_are_observable,
    all_five_tripartite_relation_families_are_observable⟩

inductive PhysicalSharingSource where
  | coffmanKunduWootters2000
  | almheiriMarolfPolchinskiSully2012
deriving DecidableEq, Repr

inductive PhysicalSharingDescription where
  | pureThreeQubitSpinFlipState
  | postPageEvaporatingHorizonEntropyPartition
deriving DecidableEq, Repr

inductive PhysicalSharingSubsystem where
  | qubitA
  | qubitB
  | qubitC
  | earlyHawkingRadiation
  | outgoingLateHawkingMode
  | interiorHawkingPartner
deriving DecidableEq, Repr

inductive PhysicalSharingRegime where
  | selectedPureThreeQubitPairSaturation
  | selectedPostPageBlackHoleEntropyBoundary
  | mixedStateConvexRoofExtension
  | arbitraryQubitCountConjecture
  | beforePageTimeControl
  | nonevaporatingHorizonControl
deriving DecidableEq, Repr

inductive PhysicalSharingQuantity where
  | squaredSpinFlipConcurrenceTangle
  | vonNeumannSubsystemEntropy
  | entanglementOfFormationControl
deriving DecidableEq, Repr

inductive PhysicalSharingHorizon where
  | noHorizonThreeQubitSystem
  | evaporatingFiniteEntropyBlackHole
  | infiniteEntropyRindlerHorizon
  | finiteEntropyNonevaporatingDeSitterHorizon
deriving DecidableEq, Repr

inductive PhysicalSharingSourceBridge where
  | ckwSpinFlipUsesTwoQubitSigmaYTensor
  | ckwTangleIsSquaredOrderedRootConcurrence
  | ckwPureThreeQubitCompositeTangleIsFourTimesReducedDeterminant
  | ckwSingleExcitationFamilySaturatesTangleBound
  | ckwFormationValuesPointSixZeroOneViolateAdditiveMonogamy
  | ckwMixedExtensionRequiresSeparateConvexRoofInput
  | ckwResidualTangleIsPermutationInvariant
  | ckwArbitraryQubitCountRemainsConjectural
  | ampsEarlyLateInteriorSubsystemsRemainDistinct
  | ampsOldHoleRadiationEntropyStrictlyDecreases
  | ampsNoDramaInteriorPairIsPure
  | ampsPairFactorizationIsSeparateFromPairPurity
  | ampsStrongSubadditivityUsesThreeSubsystemEntropies
  | ampsMaximalPageDecreaseIsStrongerThanNeeded
  | ampsPostulateThreeIsNotNeededForCoreContradiction
  | ampsBeforePageExtensionRequiresAdditionalTypicality
  | ampsRindlerHorizonDoesNotEvaporateOrBecomeOld
  | ampsDeSitterHorizonConclusionIsLeftOpen
deriving DecidableEq, Repr

inductive PhysicalSharingInterpretiveClaim where
  | sourceQualifiedTripartiteSharingEstablished
  | everyEntanglementMeasureSatisfiesCKWMonogamy
  | ckwProvesArbitraryQubitCountMonogamy
  | ckwMixedExtensionNeedsNoConvexRoof
  | interiorPurityAloneImpliesEarlyFactorization
  | ampsDerivesFirewallAsUniqueResolution
  | ampsBeforePageExtensionNeedsNoTypicality
  | ampsAppliesUnconditionallyToRindlerHorizons
  | ampsEstablishesDeSitterFirewall
  | maximalPageDecreaseIsNecessaryForAMPS
deriving DecidableEq, Repr

structure PhysicalTripartiteSharingReadout where
  source : PhysicalSharingSource
  selectedQuantity : PhysicalSharingQuantity
  horizon : PhysicalSharingHorizon
  qubitDimension : Nat
  pureThreeQubitState : Bool
  spinFlipConstructed : Bool
  spinFlipRootOne : Real
  spinFlipRootTwo : Real
  spinFlipRootThree : Real
  spinFlipRootFour : Real
  tangleAB : Real
  tangleAC : Real
  compositeTangleAWithBC : Real
  residualThreeWayTangle : Real
  mixedConvexRoofInputAvailable : Bool
  arbitraryQubitCountBoundProved : Bool
  firstDemandValue : Real
  competingDemandValue : Real
  jointCapacityValue : Real
  earlyRadiationEntropy : Real
  lateHawkingModeEntropy : Real
  earlyLateEntropy : Real
  lateInteriorEntropy : Real
  earlyLateInteriorEntropy : Real
  earlyHilbertSpaceDimension : Nat
  lateHilbertSpaceDimension : Nat
  afterPageTime : Bool
  finiteHorizonEntropy : Bool
  horizonEvaporates : Bool
  outgoingModeAccessible : Bool
  unitaryRadiationAssumed : Bool
  semiclassicalExteriorAssumed : Bool
  noDramaInteriorPairAssumed : Bool
  pairFactorizationAssumed : Bool
  strongSubadditivityAssumed : Bool
  maximalPageDecreaseAssumed : Bool

noncomputable def physicalCKWSharingReadout :
    PhysicalTripartiteSharingReadout where
  source := .coffmanKunduWootters2000
  selectedQuantity := .squaredSpinFlipConcurrenceTangle
  horizon := .noHorizonThreeQubitSystem
  qubitDimension := 2
  pureThreeQubitState := true
  spinFlipConstructed := true
  spinFlipRootOne := 1
  spinFlipRootTwo := 0
  spinFlipRootThree := 0
  spinFlipRootFour := 0
  tangleAB := 1
  tangleAC := 0
  compositeTangleAWithBC := 1
  residualThreeWayTangle := 0
  mixedConvexRoofInputAvailable := true
  arbitraryQubitCountBoundProved := false
  firstDemandValue := 1
  competingDemandValue := 0
  jointCapacityValue := 1
  earlyRadiationEntropy := 0
  lateHawkingModeEntropy := 0
  earlyLateEntropy := 0
  lateInteriorEntropy := 0
  earlyLateInteriorEntropy := 0
  earlyHilbertSpaceDimension := 0
  lateHilbertSpaceDimension := 0
  afterPageTime := false
  finiteHorizonEntropy := false
  horizonEvaporates := false
  outgoingModeAccessible := false
  unitaryRadiationAssumed := false
  semiclassicalExteriorAssumed := false
  noDramaInteriorPairAssumed := false
  pairFactorizationAssumed := false
  strongSubadditivityAssumed := false
  maximalPageDecreaseAssumed := false

noncomputable def physicalAMPSInformationLossBoundaryReadout :
    PhysicalTripartiteSharingReadout where
  source := .almheiriMarolfPolchinskiSully2012
  selectedQuantity := .vonNeumannSubsystemEntropy
  horizon := .evaporatingFiniteEntropyBlackHole
  qubitDimension := 0
  pureThreeQubitState := false
  spinFlipConstructed := false
  spinFlipRootOne := 0
  spinFlipRootTwo := 0
  spinFlipRootThree := 0
  spinFlipRootFour := 0
  tangleAB := 0
  tangleAC := 0
  compositeTangleAWithBC := 0
  residualThreeWayTangle := 0
  mixedConvexRoofInputAvailable := false
  arbitraryQubitCountBoundProved := false
  firstDemandValue := 2
  competingDemandValue := 0
  jointCapacityValue := 2
  earlyRadiationEntropy := 2
  lateHawkingModeEntropy := 0
  earlyLateEntropy := 2
  lateInteriorEntropy := 0
  earlyLateInteriorEntropy := 2
  earlyHilbertSpaceDimension := 100
  lateHilbertSpaceDimension := 2
  afterPageTime := true
  finiteHorizonEntropy := true
  horizonEvaporates := true
  outgoingModeAccessible := true
  unitaryRadiationAssumed := false
  semiclassicalExteriorAssumed := true
  noDramaInteriorPairAssumed := true
  pairFactorizationAssumed := true
  strongSubadditivityAssumed := true
  maximalPageDecreaseAssumed := false

noncomputable def physicalSharingReadoutAt :
    PhysicalSharingSource → PhysicalTripartiteSharingReadout
  | .coffmanKunduWootters2000 => physicalCKWSharingReadout
  | .almheiriMarolfPolchinskiSully2012 =>
      physicalAMPSInformationLossBoundaryReadout

def physicalSharingDescriptionAt :
    PhysicalSharingSource → PhysicalSharingDescription
  | .coffmanKunduWootters2000 => .pureThreeQubitSpinFlipState
  | .almheiriMarolfPolchinskiSully2012 =>
      .postPageEvaporatingHorizonEntropyPartition

def physicalSharingFirstSubsystemAt :
    PhysicalSharingSource → PhysicalSharingSubsystem
  | .coffmanKunduWootters2000 => .qubitA
  | .almheiriMarolfPolchinskiSully2012 => .earlyHawkingRadiation

def physicalSharingSecondSubsystemAt :
    PhysicalSharingSource → PhysicalSharingSubsystem
  | .coffmanKunduWootters2000 => .qubitB
  | .almheiriMarolfPolchinskiSully2012 => .outgoingLateHawkingMode

def physicalSharingThirdSubsystemAt :
    PhysicalSharingSource → PhysicalSharingSubsystem
  | .coffmanKunduWootters2000 => .qubitC
  | .almheiriMarolfPolchinskiSully2012 => .interiorHawkingPartner

def physicalSharingRegimeAt :
    PhysicalSharingSource → PhysicalSharingRegime
  | .coffmanKunduWootters2000 => .selectedPureThreeQubitPairSaturation
  | .almheiriMarolfPolchinskiSully2012 =>
      .selectedPostPageBlackHoleEntropyBoundary

def PhysicalCKWSpinFlipTangleAt
    (readout : PhysicalTripartiteSharingReadout) : Prop :=
  readout.source = .coffmanKunduWootters2000 ∧
    readout.selectedQuantity = .squaredSpinFlipConcurrenceTangle ∧
      readout.qubitDimension = 2 ∧
        readout.pureThreeQubitState = true ∧
          readout.spinFlipConstructed = true ∧
            0 ≤ readout.spinFlipRootFour ∧
              readout.spinFlipRootFour ≤ readout.spinFlipRootThree ∧
                readout.spinFlipRootThree ≤ readout.spinFlipRootTwo ∧
                  readout.spinFlipRootTwo ≤ readout.spinFlipRootOne ∧
                    readout.tangleAB =
                        (max
                          (readout.spinFlipRootOne -
                            readout.spinFlipRootTwo -
                              readout.spinFlipRootThree -
                                readout.spinFlipRootFour)
                          0) ^ 2 ∧
                      readout.tangleAB + readout.tangleAC =
                          readout.compositeTangleAWithBC ∧
                        readout.residualThreeWayTangle =
                            readout.compositeTangleAWithBC -
                              readout.tangleAB - readout.tangleAC ∧
                          readout.firstDemandValue = readout.tangleAB ∧
                            readout.competingDemandValue = readout.tangleAC ∧
                              readout.jointCapacityValue =
                                readout.compositeTangleAWithBC

def PhysicalCKWMixedConvexRoofExtensionAt
    (readout : PhysicalTripartiteSharingReadout) : Prop :=
  readout.source = .coffmanKunduWootters2000 ∧
    readout.qubitDimension = 2 ∧
      readout.mixedConvexRoofInputAvailable = true

def PhysicalAMPSStrongSubadditivityAt
    (readout : PhysicalTripartiteSharingReadout) : Prop :=
  readout.lateHawkingModeEntropy + readout.earlyLateInteriorEntropy ≤
    readout.earlyLateEntropy + readout.lateInteriorEntropy

def PhysicalAMPSHorizonApplicabilityAt
    (readout : PhysicalTripartiteSharingReadout) : Prop :=
  readout.source = .almheiriMarolfPolchinskiSully2012 ∧
    readout.horizon = .evaporatingFiniteEntropyBlackHole ∧
      readout.afterPageTime = true ∧
        readout.finiteHorizonEntropy = true ∧
          readout.horizonEvaporates = true

def PhysicalAMPSConsistentSharingBoundaryAt
    (readout : PhysicalTripartiteSharingReadout) : Prop :=
  PhysicalAMPSHorizonApplicabilityAt readout ∧
    readout.selectedQuantity = .vonNeumannSubsystemEntropy ∧
      readout.lateHilbertSpaceDimension <
          readout.earlyHilbertSpaceDimension ∧
        readout.outgoingModeAccessible = true ∧
          readout.noDramaInteriorPairAssumed = true ∧
            readout.pairFactorizationAssumed = true ∧
              readout.strongSubadditivityAssumed = true ∧
                PhysicalAMPSStrongSubadditivityAt readout ∧
                  readout.lateInteriorEntropy = 0 ∧
                    readout.earlyLateInteriorEntropy =
                        readout.earlyRadiationEntropy ∧
                      readout.earlyLateEntropy =
                          readout.earlyRadiationEntropy ∧
                        readout.lateHawkingModeEntropy = 0 ∧
                          readout.unitaryRadiationAssumed = false ∧
                            readout.firstDemandValue =
                                readout.earlyLateInteriorEntropy ∧
                              readout.competingDemandValue =
                                  readout.lateHawkingModeEntropy ∧
                                readout.jointCapacityValue =
                                  readout.earlyLateEntropy +
                                    readout.lateInteriorEntropy

def PhysicalSourceSharingReadoutAt
    (source : PhysicalSharingSource)
    (readout : PhysicalTripartiteSharingReadout) : Prop :=
  (source = .coffmanKunduWootters2000 ∧
      PhysicalCKWSpinFlipTangleAt readout) ∨
    (source = .almheiriMarolfPolchinskiSully2012 ∧
      PhysicalAMPSConsistentSharingBoundaryAt readout)

noncomputable def physicalSharingContextAt
    (source : PhysicalSharingSource) :
    TripartiteSharingContext
      PhysicalSharingDescription PhysicalSharingSubsystem PhysicalSharingRegime where
  selectedDescription := physicalSharingDescriptionAt source
  selectedFirstSubsystem := physicalSharingFirstSubsystemAt source
  selectedSecondSubsystem := physicalSharingSecondSubsystemAt source
  selectedThirdSubsystem := physicalSharingThirdSubsystemAt source
  selectedRegime := physicalSharingRegimeAt source
  validity :=
    { validAt := fun description regime =>
        description = physicalSharingDescriptionAt source ∧
          regime = physicalSharingRegimeAt source ∧
            PhysicalSourceSharingReadoutAt
              source (physicalSharingReadoutAt source) }
  tripartiteSystem := fun description first second third regime =>
    description = physicalSharingDescriptionAt source ∧
      first = physicalSharingFirstSubsystemAt source ∧
        second = physicalSharingSecondSubsystemAt source ∧
          third = physicalSharingThirdSubsystemAt source ∧
            regime = physicalSharingRegimeAt source ∧
              PhysicalSourceSharingReadoutAt
                source (physicalSharingReadoutAt source)
  firstDemand := fun _ _ _ _ _ =>
    (physicalSharingReadoutAt source).firstDemandValue
  secondDemand := fun _ _ _ _ _ =>
    (physicalSharingReadoutAt source).competingDemandValue
  jointCapacity := fun _ _ _ _ _ =>
    (physicalSharingReadoutAt source).jointCapacityValue

noncomputable def physicalCKWSharingContext :=
  physicalSharingContextAt .coffmanKunduWootters2000

noncomputable def physicalAMPSSharingContext :=
  physicalSharingContextAt .almheiriMarolfPolchinskiSully2012

noncomputable def physicalSharingModelAt
    (source : PhysicalSharingSource) :
    TripartiteSharingModel
      PhysicalSharingDescription PhysicalSharingSubsystem PhysicalSharingRegime :=
  (physicalSharingContextAt source).selectedModel

noncomputable def physicalCKWSharingModel :=
  physicalSharingModelAt .coffmanKunduWootters2000

noncomputable def physicalAMPSSharingModel :=
  physicalSharingModelAt .almheiriMarolfPolchinskiSully2012

def PhysicalSourceTripartiteSharingAt
    (source : PhysicalSharingSource)
    (readout : PhysicalTripartiteSharingReadout)
    (model : TripartiteSharingModel
      PhysicalSharingDescription PhysicalSharingSubsystem PhysicalSharingRegime) :
    Prop :=
  model.description = physicalSharingDescriptionAt source ∧
    model.firstSubsystem = physicalSharingFirstSubsystemAt source ∧
      model.secondSubsystem = physicalSharingSecondSubsystemAt source ∧
        model.thirdSubsystem = physicalSharingThirdSubsystemAt source ∧
          PhysicalSourceSharingReadoutAt source readout ∧
            (physicalSharingContextAt source).NonvacuousTripartiteSharingConstraintAt
              model

def physicalSharingSourceBridges :
    PhysicalSharingSource → List PhysicalSharingSourceBridge
  | .coffmanKunduWootters2000 =>
      [.ckwSpinFlipUsesTwoQubitSigmaYTensor,
        .ckwTangleIsSquaredOrderedRootConcurrence,
        .ckwPureThreeQubitCompositeTangleIsFourTimesReducedDeterminant,
        .ckwSingleExcitationFamilySaturatesTangleBound,
        .ckwFormationValuesPointSixZeroOneViolateAdditiveMonogamy,
        .ckwMixedExtensionRequiresSeparateConvexRoofInput,
        .ckwResidualTangleIsPermutationInvariant,
        .ckwArbitraryQubitCountRemainsConjectural]
  | .almheiriMarolfPolchinskiSully2012 =>
      [.ampsEarlyLateInteriorSubsystemsRemainDistinct,
        .ampsOldHoleRadiationEntropyStrictlyDecreases,
        .ampsNoDramaInteriorPairIsPure,
        .ampsPairFactorizationIsSeparateFromPairPurity,
        .ampsStrongSubadditivityUsesThreeSubsystemEntropies,
        .ampsMaximalPageDecreaseIsStrongerThanNeeded,
        .ampsPostulateThreeIsNotNeededForCoreContradiction,
        .ampsBeforePageExtensionRequiresAdditionalTypicality,
        .ampsRindlerHorizonDoesNotEvaporateOrBecomeOld,
        .ampsDeSitterHorizonConclusionIsLeftOpen]

def physicalSharingSourceBridgeAt
    (source : PhysicalSharingSource)
    (bridge : PhysicalSharingSourceBridge) : Prop :=
  bridge ∈ physicalSharingSourceBridges source

def physicalSharingInterpretationPossibility :
    PossibilityStatusContext PhysicalSharingInterpretiveClaim PhysicalSharingSource
    where
  consideredPossibleAt := fun claim source =>
    (claim = .everyEntanglementMeasureSatisfiesCKWMonogamy ∧
        source = .coffmanKunduWootters2000) ∨
      (claim = .ckwProvesArbitraryQubitCountMonogamy ∧
          source = .coffmanKunduWootters2000) ∨
        (claim = .ckwMixedExtensionNeedsNoConvexRoof ∧
            source = .coffmanKunduWootters2000) ∨
          (claim = .interiorPurityAloneImpliesEarlyFactorization ∧
              source = .almheiriMarolfPolchinskiSully2012) ∨
            (claim = .ampsDerivesFirewallAsUniqueResolution ∧
                source = .almheiriMarolfPolchinskiSully2012) ∨
              (claim = .ampsBeforePageExtensionNeedsNoTypicality ∧
                  source = .almheiriMarolfPolchinskiSully2012) ∨
                (claim = .ampsAppliesUnconditionallyToRindlerHorizons ∧
                    source = .almheiriMarolfPolchinskiSully2012) ∨
                  (claim = .ampsEstablishesDeSitterFirewall ∧
                      source = .almheiriMarolfPolchinskiSully2012) ∨
                    (claim = .maximalPageDecreaseIsNecessaryForAMPS ∧
                        source = .almheiriMarolfPolchinskiSully2012)

def physicalSharingInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalSharingInterpretiveClaim PhysicalSharingSource where
  establishedAt := fun claim _source =>
    claim = .sourceQualifiedTripartiteSharingEstablished

theorem physical_ckw_spin_flip_and_saturated_qubit_sharing_are_nonvacuous :
    PhysicalSourceTripartiteSharingAt .coffmanKunduWootters2000
      physicalCKWSharingReadout physicalCKWSharingModel := by
  norm_num [PhysicalSourceTripartiteSharingAt,
    NonvacuousTripartiteSharingConstraintAt,
    TripartiteSharingSetupAt, SharingBoundAt, DominantDemandAt,
    PositiveCompetingDemandAt,
    TripartiteSharingModel.TripartiteSharingSetup,
    TripartiteSharingModel.PairwiseDistinctSubsystems,
    TripartiteSharingModel.SharingBound,
    TripartiteSharingModel.DominantDemand,
    TripartiteSharingModel.PositiveCompetingDemand,
    physicalCKWSharingModel, physicalSharingModelAt, selectedModel, modelAt,
    physicalSharingContextAt, physicalSharingDescriptionAt,
    physicalSharingFirstSubsystemAt, physicalSharingSecondSubsystemAt,
    physicalSharingThirdSubsystemAt, physicalSharingRegimeAt,
    physicalSharingReadoutAt, PhysicalSourceSharingReadoutAt,
    PhysicalCKWSpinFlipTangleAt, physicalCKWSharingReadout]
  exact ⟨by decide, by decide, by decide⟩

theorem
    physical_amps_information_loss_boundary_and_entropy_sharing_are_nonvacuous :
    PhysicalSourceTripartiteSharingAt
      .almheiriMarolfPolchinskiSully2012
        physicalAMPSInformationLossBoundaryReadout physicalAMPSSharingModel := by
  norm_num [PhysicalSourceTripartiteSharingAt,
    NonvacuousTripartiteSharingConstraintAt,
    TripartiteSharingSetupAt, SharingBoundAt, DominantDemandAt,
    PositiveCompetingDemandAt,
    TripartiteSharingModel.TripartiteSharingSetup,
    TripartiteSharingModel.PairwiseDistinctSubsystems,
    TripartiteSharingModel.SharingBound,
    TripartiteSharingModel.DominantDemand,
    TripartiteSharingModel.PositiveCompetingDemand,
    physicalAMPSSharingModel, physicalSharingModelAt, selectedModel, modelAt,
    physicalSharingContextAt, physicalSharingDescriptionAt,
    physicalSharingFirstSubsystemAt, physicalSharingSecondSubsystemAt,
    physicalSharingThirdSubsystemAt, physicalSharingRegimeAt,
    physicalSharingReadoutAt, PhysicalSourceSharingReadoutAt,
    PhysicalAMPSConsistentSharingBoundaryAt,
    PhysicalAMPSHorizonApplicabilityAt,
    PhysicalAMPSStrongSubadditivityAt,
    physicalAMPSInformationLossBoundaryReadout]
  exact ⟨by decide, by decide, by decide⟩

structure PhysicalCKWFormationReadout where
  pairABTangle : Real
  pairACTangle : Real
  compositeTangle : Real
  pairABFormation : Real
  pairACFormation : Real
  compositeFormation : Real

noncomputable def physicalCKWFormationCounterexample :
    PhysicalCKWFormationReadout where
  pairABTangle := 1 / 2
  pairACTangle := 1 / 2
  compositeTangle := 1
  pairABFormation := 601 / 1000
  pairACFormation := 601 / 1000
  compositeFormation := 1

def PhysicalCKWFormationCounterexampleAt
    (readout : PhysicalCKWFormationReadout) : Prop :=
  readout.pairABTangle + readout.pairACTangle =
      readout.compositeTangle ∧
    readout.pairABFormation = 601 / 1000 ∧
      readout.pairACFormation = 601 / 1000 ∧
        readout.compositeFormation = 1 ∧
          readout.compositeFormation <
            readout.pairABFormation + readout.pairACFormation

noncomputable def physicalCKWMissingSpinFlip :=
  { physicalCKWSharingReadout with spinFlipConstructed := false }

noncomputable def physicalCKWWrongTangleNormalization :=
  { physicalCKWSharingReadout with spinFlipRootOne := 1 / 2 }

noncomputable def physicalCKWMissingMixedConvexRoof :=
  { physicalCKWSharingReadout with mixedConvexRoofInputAvailable := false }

noncomputable def physicalAMPSOldHoleConflictReadout :=
  { physicalAMPSInformationLossBoundaryReadout with
    firstDemandValue := 2
    competingDemandValue := 1
    jointCapacityValue := 1
    lateHawkingModeEntropy := 1
    earlyLateEntropy := 1
    unitaryRadiationAssumed := true
    strongSubadditivityAssumed := false }

def PhysicalAMPSOldHolePremisesAt
    (readout : PhysicalTripartiteSharingReadout) : Prop :=
  PhysicalAMPSHorizonApplicabilityAt readout ∧
    readout.selectedQuantity = .vonNeumannSubsystemEntropy ∧
      readout.lateHilbertSpaceDimension <
          readout.earlyHilbertSpaceDimension ∧
        readout.outgoingModeAccessible = true ∧
          readout.unitaryRadiationAssumed = true ∧
            readout.semiclassicalExteriorAssumed = true ∧
              readout.noDramaInteriorPairAssumed = true ∧
                readout.pairFactorizationAssumed = true ∧
                  readout.earlyLateEntropy <
                      readout.earlyRadiationEntropy ∧
                    0 < readout.lateHawkingModeEntropy ∧
                      readout.lateInteriorEntropy = 0 ∧
                        readout.earlyLateInteriorEntropy =
                          readout.earlyRadiationEntropy

noncomputable def physicalAMPSMissingPairFactorization :=
  { physicalAMPSOldHoleConflictReadout with
    firstDemandValue := 0
    earlyLateInteriorEntropy := 0
    pairFactorizationAssumed := false
    strongSubadditivityAssumed := true }

def PhysicalAMPSPremisesWithoutFactorizationAt
    (readout : PhysicalTripartiteSharingReadout) : Prop :=
  PhysicalAMPSHorizonApplicabilityAt readout ∧
    readout.unitaryRadiationAssumed = true ∧
      readout.noDramaInteriorPairAssumed = true ∧
        readout.earlyLateEntropy < readout.earlyRadiationEntropy ∧
          0 < readout.lateHawkingModeEntropy ∧
            readout.lateInteriorEntropy = 0 ∧
              PhysicalAMPSStrongSubadditivityAt readout ∧
                readout.pairFactorizationAssumed = false ∧
                  readout.earlyLateInteriorEntropy ≠
                    readout.earlyRadiationEntropy

noncomputable def physicalAMPSYoungBlackHole :=
  { physicalAMPSOldHoleConflictReadout with afterPageTime := false }

noncomputable def physicalAMPSRindlerHorizon :=
  { physicalAMPSOldHoleConflictReadout with
    horizon := .infiniteEntropyRindlerHorizon
    finiteHorizonEntropy := false
    horizonEvaporates := false }

noncomputable def physicalAMPSDeSitterHorizon :=
  { physicalAMPSOldHoleConflictReadout with
    horizon := .finiteEntropyNonevaporatingDeSitterHorizon
    horizonEvaporates := false }

noncomputable def physicalAMPSWithoutExteriorAssumption :=
  { physicalAMPSOldHoleConflictReadout with
    semiclassicalExteriorAssumed := false }

noncomputable def physicalAMPSWithoutNoDramaAssumption :=
  { physicalAMPSOldHoleConflictReadout with
    noDramaInteriorPairAssumed := false }

theorem
    ckw_tangle_definition_mixed_convexity_and_formation_monogamy_are_distinct :
    PhysicalCKWSpinFlipTangleAt physicalCKWSharingReadout ∧
      ¬PhysicalCKWSpinFlipTangleAt physicalCKWMissingSpinFlip ∧
        ¬PhysicalCKWSpinFlipTangleAt physicalCKWWrongTangleNormalization ∧
          PhysicalCKWMixedConvexRoofExtensionAt physicalCKWSharingReadout ∧
            ¬PhysicalCKWMixedConvexRoofExtensionAt
                physicalCKWMissingMixedConvexRoof ∧
              PhysicalCKWFormationCounterexampleAt
                  physicalCKWFormationCounterexample ∧
                physicalCKWSharingReadout.arbitraryQubitCountBoundProved =
                  false := by
  norm_num [PhysicalCKWSpinFlipTangleAt,
    PhysicalCKWMixedConvexRoofExtensionAt,
    PhysicalCKWFormationCounterexampleAt, physicalCKWSharingReadout,
    physicalCKWMissingSpinFlip, physicalCKWWrongTangleNormalization,
    physicalCKWMissingMixedConvexRoof, physicalCKWFormationCounterexample]

theorem
    amps_old_hole_premises_require_factorization_and_violate_strong_subadditivity :
    PhysicalAMPSOldHolePremisesAt physicalAMPSOldHoleConflictReadout ∧
      ¬PhysicalAMPSStrongSubadditivityAt physicalAMPSOldHoleConflictReadout ∧
        PhysicalAMPSPremisesWithoutFactorizationAt
            physicalAMPSMissingPairFactorization ∧
          ¬PhysicalAMPSOldHolePremisesAt
              physicalAMPSMissingPairFactorization ∧
            ¬PhysicalAMPSOldHolePremisesAt
                physicalAMPSWithoutExteriorAssumption ∧
              ¬PhysicalAMPSOldHolePremisesAt
                  physicalAMPSWithoutNoDramaAssumption ∧
                physicalAMPSOldHoleConflictReadout.maximalPageDecreaseAssumed =
                  false := by
  norm_num [PhysicalAMPSOldHolePremisesAt,
    PhysicalAMPSHorizonApplicabilityAt,
    PhysicalAMPSStrongSubadditivityAt,
    PhysicalAMPSPremisesWithoutFactorizationAt,
    physicalAMPSOldHoleConflictReadout,
    physicalAMPSInformationLossBoundaryReadout,
    physicalAMPSMissingPairFactorization,
    physicalAMPSWithoutExteriorAssumption,
    physicalAMPSWithoutNoDramaAssumption]

theorem amps_horizon_scope_excludes_young_rindler_and_nonevaporating_desitter :
    PhysicalAMPSHorizonApplicabilityAt physicalAMPSOldHoleConflictReadout ∧
      ¬PhysicalAMPSHorizonApplicabilityAt physicalAMPSYoungBlackHole ∧
        ¬PhysicalAMPSHorizonApplicabilityAt physicalAMPSRindlerHorizon ∧
          ¬PhysicalAMPSHorizonApplicabilityAt physicalAMPSDeSitterHorizon := by
  norm_num [PhysicalAMPSHorizonApplicabilityAt,
    physicalAMPSOldHoleConflictReadout,
    physicalAMPSInformationLossBoundaryReadout,
    physicalAMPSYoungBlackHole, physicalAMPSRindlerHorizon,
    physicalAMPSDeSitterHorizon]

theorem tripartite_sharing_source_overclaims_remain_epistemically_open :
    physicalSharingInterpretationPossibility.TentativeAt
        physicalSharingInterpretationEstablishment
          .everyEntanglementMeasureSatisfiesCKWMonogamy
            .coffmanKunduWootters2000 ∧
      physicalSharingInterpretationPossibility.TentativeAt
          physicalSharingInterpretationEstablishment
            .ckwProvesArbitraryQubitCountMonogamy
              .coffmanKunduWootters2000 ∧
        physicalSharingInterpretationPossibility.TentativeAt
            physicalSharingInterpretationEstablishment
              .ckwMixedExtensionNeedsNoConvexRoof
                .coffmanKunduWootters2000 ∧
          physicalSharingInterpretationPossibility.TentativeAt
              physicalSharingInterpretationEstablishment
                .interiorPurityAloneImpliesEarlyFactorization
                  .almheiriMarolfPolchinskiSully2012 ∧
            physicalSharingInterpretationPossibility.TentativeAt
                physicalSharingInterpretationEstablishment
                  .ampsDerivesFirewallAsUniqueResolution
                    .almheiriMarolfPolchinskiSully2012 ∧
              physicalSharingInterpretationPossibility.TentativeAt
                  physicalSharingInterpretationEstablishment
                    .ampsBeforePageExtensionNeedsNoTypicality
                      .almheiriMarolfPolchinskiSully2012 ∧
                physicalSharingInterpretationPossibility.TentativeAt
                    physicalSharingInterpretationEstablishment
                      .ampsAppliesUnconditionallyToRindlerHorizons
                        .almheiriMarolfPolchinskiSully2012 ∧
                  physicalSharingInterpretationPossibility.TentativeAt
                      physicalSharingInterpretationEstablishment
                        .ampsEstablishesDeSitterFirewall
                          .almheiriMarolfPolchinskiSully2012 ∧
                    physicalSharingInterpretationPossibility.TentativeAt
                        physicalSharingInterpretationEstablishment
                          .maximalPageDecreaseIsNecessaryForAMPS
                            .almheiriMarolfPolchinskiSully2012 := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalSharingInterpretationPossibility,
    physicalSharingInterpretationEstablishment]

theorem
    tripartite_sharing_distinguishes_qubit_tangle_hawking_entropy_factorization_and_source_scope :
    PhysicalSourceTripartiteSharingAt .coffmanKunduWootters2000
        physicalCKWSharingReadout physicalCKWSharingModel ∧
      PhysicalSourceTripartiteSharingAt
          .almheiriMarolfPolchinskiSully2012
            physicalAMPSInformationLossBoundaryReadout physicalAMPSSharingModel ∧
        physicalCKWSharingModel.description ≠
            physicalAMPSSharingModel.description ∧
          physicalCKWSharingReadout.selectedQuantity ≠
              physicalAMPSInformationLossBoundaryReadout.selectedQuantity ∧
            physicalCKWFormationCounterexample.pairABFormation =
                601 / 1000 ∧
              physicalCKWFormationCounterexample.pairACFormation =
                  601 / 1000 ∧
                physicalCKWFormationCounterexample.compositeFormation <
                    physicalCKWFormationCounterexample.pairABFormation +
                      physicalCKWFormationCounterexample.pairACFormation ∧
                  physicalCKWSharingReadout.arbitraryQubitCountBoundProved =
                      false ∧
                    PhysicalAMPSOldHolePremisesAt
                        physicalAMPSOldHoleConflictReadout ∧
                      ¬PhysicalAMPSStrongSubadditivityAt
                          physicalAMPSOldHoleConflictReadout ∧
                        PhysicalAMPSPremisesWithoutFactorizationAt
                            physicalAMPSMissingPairFactorization ∧
                          ¬PhysicalAMPSHorizonApplicabilityAt
                              physicalAMPSYoungBlackHole ∧
                            ¬PhysicalAMPSHorizonApplicabilityAt
                                physicalAMPSRindlerHorizon ∧
                              ¬PhysicalAMPSHorizonApplicabilityAt
                                  physicalAMPSDeSitterHorizon ∧
                                physicalSharingSourceBridgeAt
                                    .coffmanKunduWootters2000
                                      .ckwFormationValuesPointSixZeroOneViolateAdditiveMonogamy ∧
                                  ¬physicalSharingSourceBridgeAt
                                      .coffmanKunduWootters2000
                                        .ampsStrongSubadditivityUsesThreeSubsystemEntropies ∧
                                    physicalSharingSourceBridgeAt
                                        .almheiriMarolfPolchinskiSully2012
                                          .ampsPairFactorizationIsSeparateFromPairPurity := by
  refine
    ⟨physical_ckw_spin_flip_and_saturated_qubit_sharing_are_nonvacuous,
      physical_amps_information_loss_boundary_and_entropy_sharing_are_nonvacuous,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · rfl
  · rfl
  · norm_num [physicalCKWFormationCounterexample]
  · rfl
  · exact
      amps_old_hole_premises_require_factorization_and_violate_strong_subadditivity.1
  · exact
      amps_old_hole_premises_require_factorization_and_violate_strong_subadditivity.2.1
  · exact
      amps_old_hole_premises_require_factorization_and_violate_strong_subadditivity.2.2.1
  · exact
      amps_horizon_scope_excludes_young_rindler_and_nonevaporating_desitter.2.1
  · exact
      amps_horizon_scope_excludes_young_rindler_and_nonevaporating_desitter.2.2.1
  · exact
      amps_horizon_scope_excludes_young_rindler_and_nonevaporating_desitter.2.2.2
  · simp [physicalSharingSourceBridgeAt, physicalSharingSourceBridges]
  · simp [physicalSharingSourceBridgeAt, physicalSharingSourceBridges]
  · simp [physicalSharingSourceBridgeAt, physicalSharingSourceBridges]

end Countermodels

end TripartiteSharingContext

/-- Which ordered sharing demand is carried by the selected entangled pair. -/
inductive EntangledPairDemandRole where
  | dominant
  | competing
deriving DecidableEq

/--
Proof-free data connecting an actual bipartite state with an independently
selected tripartite calculation. The paper-local relation is retained rather
than inferred from matching subsystem names or matching real values.
-/
structure EntangledPairTripartiteSharingHandoff
    (Description : Type uDescription)
    (ParentState : Type uParent)
    (JointState : Type uJoint)
    (System : Type uSystem)
    (Regime : Type uRegime) where
  entanglementContext :
    BipartiteEntanglementContext
      Description ParentState JointState System Regime
  entanglementModel :
    BipartiteEntanglementModel
      Description ParentState JointState System Regime
  sharingContext : TripartiteSharingContext Description System Regime
  sharingModel : TripartiteSharingModel Description System Regime
  pairDemandRole : EntangledPairDemandRole
  paperLocalPairSharingCalculationAt :
    BipartiteEntanglementModel
        Description ParentState JointState System Regime ->
      TripartiteSharingModel Description System Regime ->
        EntangledPairDemandRole -> Prop

namespace EntangledPairTripartiteSharingHandoff

variable
  {Description : Type uDescription}
  {ParentState : Type uParent}
  {JointState : Type uJoint}
  {System : Type uSystem}
  {Regime : Type uRegime}

/-- Exact selection and ordered subsystem placement, with both pair roles. -/
def SelectedEntangledPairSharingAlignmentAt
    (handoff :
      EntangledPairTripartiteSharingHandoff
        Description ParentState JointState System Regime) : Prop :=
  handoff.entanglementContext.SelectedBipartiteEntanglementSemanticsAt
      handoff.entanglementModel ∧
    handoff.sharingContext.SelectedTripartiteSharingSemanticsAt
        handoff.sharingModel ∧
      handoff.entanglementModel.description = handoff.sharingModel.description ∧
        handoff.entanglementModel.regime = handoff.sharingModel.regime ∧
          match handoff.pairDemandRole with
          | .dominant =>
              handoff.entanglementModel.firstSubsystem =
                  handoff.sharingModel.firstSubsystem ∧
                handoff.entanglementModel.secondSubsystem =
                  handoff.sharingModel.secondSubsystem
          | .competing =>
              handoff.entanglementModel.firstSubsystem =
                  handoff.sharingModel.secondSubsystem ∧
                handoff.entanglementModel.secondSubsystem =
                  handoff.sharingModel.thirdSubsystem

/-- The positive pair witness is the exact selected demand, not a proxy. -/
def PairWitnessMatchesSelectedSharingDemandAt
    (handoff :
      EntangledPairTripartiteSharingHandoff
        Description ParentState JointState System Regime) : Prop :=
  handoff.entanglementModel.witnessValue
      handoff.entanglementModel.jointState =
    match handoff.pairDemandRole with
    | .dominant =>
        handoff.sharingModel.firstDemand
          handoff.sharingModel.description
          handoff.sharingModel.firstSubsystem
          handoff.sharingModel.secondSubsystem
          handoff.sharingModel.thirdSubsystem
          handoff.sharingModel.regime
    | .competing =>
        handoff.sharingModel.secondDemand
          handoff.sharingModel.description
          handoff.sharingModel.firstSubsystem
          handoff.sharingModel.secondSubsystem
          handoff.sharingModel.thirdSubsystem
          handoff.sharingModel.regime

/-- Both exact physical alignments still require the paper-local calculation. -/
def SelectedEntangledPairSharingHandoffAt
    (handoff :
      EntangledPairTripartiteSharingHandoff
        Description ParentState JointState System Regime) : Prop :=
  handoff.SelectedEntangledPairSharingAlignmentAt /\
    handoff.PairWitnessMatchesSelectedSharingDemandAt /\
      handoff.paperLocalPairSharingCalculationAt
        handoff.entanglementModel handoff.sharingModel handoff.pairDemandRole

/--
The source-sensitive handoff retains the selected physical join, independently
source-sensitive bipartite and tripartite explanations, and a third typed
derivation for the paper-local pair-to-demand calculation.
-/
def SourceSensitiveEntangledPairSharingHandoffAt
    (handoff :
      EntangledPairTripartiteSharingHandoff
        Description ParentState JointState System Regime)
    {EntanglementDerivation SharingDerivation HandoffDerivation :
      Type uDerivation}
    (entanglementSourceDerivation : EntanglementDerivation)
    (entanglementDerivationObtains : EntanglementDerivation -> Prop)
    (sharingSourceDerivation : SharingDerivation)
    (sharingDerivationObtains : SharingDerivation -> Prop)
    (handoffSourceDerivation : HandoffDerivation)
    (handoffDerivationObtains : HandoffDerivation -> Prop) : Prop :=
  handoff.SelectedEntangledPairSharingHandoffAt ∧
    (handoff.entanglementContext
      |>.SourceStructuralBipartiteEntanglementExplanationAt
        handoff.entanglementModel entanglementSourceDerivation
          entanglementDerivationObtains) ∧
      (handoff.sharingContext
        |>.SourceStructuralTripartiteSharingExclusionExplanationAt
          handoff.sharingModel sharingSourceDerivation
            sharingDerivationObtains) ∧
        handoffDerivationObtains handoffSourceDerivation

/-- A dominant entangled pair and a completed sharing exclusion can coexist. -/
def NonvacuousEntanglementGroundedTripartiteSharingAt
    (handoff :
      EntangledPairTripartiteSharingHandoff
        Description ParentState JointState System Regime) : Prop :=
  handoff.pairDemandRole = .dominant /\
    handoff.entanglementModel.NonvacuousBipartiteEntanglementAt /\
      handoff.SelectedEntangledPairSharingHandoffAt /\
        handoff.sharingContext.NonvacuousTripartiteSharingConstraintAt
          handoff.sharingModel

/--
The dominant-pair composition strengthened by the independently sourced
bipartite witness, sharing exclusion, and pair-to-demand handoff.
-/
def SourceSensitiveEntanglementGroundedTripartiteSharingAt
    (handoff :
      EntangledPairTripartiteSharingHandoff
        Description ParentState JointState System Regime)
    {EntanglementDerivation SharingDerivation HandoffDerivation :
      Type uDerivation}
    (entanglementSourceDerivation : EntanglementDerivation)
    (entanglementDerivationObtains : EntanglementDerivation -> Prop)
    (sharingSourceDerivation : SharingDerivation)
    (sharingDerivationObtains : SharingDerivation -> Prop)
    (handoffSourceDerivation : HandoffDerivation)
    (handoffDerivationObtains : HandoffDerivation -> Prop) : Prop :=
  handoff.NonvacuousEntanglementGroundedTripartiteSharingAt ∧
    handoff.SourceSensitiveEntangledPairSharingHandoffAt
      entanglementSourceDerivation entanglementDerivationObtains
        sharingSourceDerivation sharingDerivationObtains
          handoffSourceDerivation handoffDerivationObtains

theorem entangled_dominant_pair_and_sharing_constraint_realize_composition
    (handoff :
      EntangledPairTripartiteSharingHandoff
        Description ParentState JointState System Regime)
    (dominant : handoff.pairDemandRole = .dominant)
    (pair : handoff.entanglementModel.NonvacuousBipartiteEntanglementAt)
    (calculation : handoff.SelectedEntangledPairSharingHandoffAt)
    (sharing :
      handoff.sharingContext.NonvacuousTripartiteSharingConstraintAt
        handoff.sharingModel) :
    handoff.NonvacuousEntanglementGroundedTripartiteSharingAt :=
  ⟨dominant, pair, calculation, sharing⟩

/--
The exact selected handoff and independently sourced child explanations
require a separate realized source derivation for their physical join.
-/
theorem
    source_explanations_and_handoff_derivation_realize_source_sensitive_pair_sharing_handoff
    (handoff :
      EntangledPairTripartiteSharingHandoff
        Description ParentState JointState System Regime)
    {EntanglementDerivation SharingDerivation HandoffDerivation :
      Type uDerivation}
    (entanglementSourceDerivation : EntanglementDerivation)
    (entanglementDerivationObtains : EntanglementDerivation -> Prop)
    (sharingSourceDerivation : SharingDerivation)
    (sharingDerivationObtains : SharingDerivation -> Prop)
    (handoffSourceDerivation : HandoffDerivation)
    (handoffDerivationObtains : HandoffDerivation -> Prop)
    (calculation : handoff.SelectedEntangledPairSharingHandoffAt)
    (entanglementExplanation :
      handoff.entanglementContext
        |>.SourceStructuralBipartiteEntanglementExplanationAt
          handoff.entanglementModel entanglementSourceDerivation
            entanglementDerivationObtains)
    (sharingExplanation :
      handoff.sharingContext
        |>.SourceStructuralTripartiteSharingExclusionExplanationAt
          handoff.sharingModel sharingSourceDerivation
            sharingDerivationObtains)
    (handoffSourceRealized :
      handoffDerivationObtains handoffSourceDerivation) :
    handoff.SourceSensitiveEntangledPairSharingHandoffAt
      entanglementSourceDerivation entanglementDerivationObtains
        sharingSourceDerivation sharingDerivationObtains
          handoffSourceDerivation handoffDerivationObtains :=
  ⟨calculation, entanglementExplanation, sharingExplanation,
    handoffSourceRealized⟩

/--
The source-sensitive constructive composition keeps its ordinary dominant
physical endpoint and all three paper-local derivation obligations.
-/
theorem
    source_explanations_and_handoff_derivation_realize_source_sensitive_sharing_composition
    (handoff :
      EntangledPairTripartiteSharingHandoff
        Description ParentState JointState System Regime)
    {EntanglementDerivation SharingDerivation HandoffDerivation :
      Type uDerivation}
    (entanglementSourceDerivation : EntanglementDerivation)
    (entanglementDerivationObtains : EntanglementDerivation -> Prop)
    (sharingSourceDerivation : SharingDerivation)
    (sharingDerivationObtains : SharingDerivation -> Prop)
    (handoffSourceDerivation : HandoffDerivation)
    (handoffDerivationObtains : HandoffDerivation -> Prop)
    (composed : handoff.NonvacuousEntanglementGroundedTripartiteSharingAt)
    (entanglementExplanation :
      handoff.entanglementContext
        |>.SourceStructuralBipartiteEntanglementExplanationAt
          handoff.entanglementModel entanglementSourceDerivation
            entanglementDerivationObtains)
    (sharingExplanation :
      handoff.sharingContext
        |>.SourceStructuralTripartiteSharingExclusionExplanationAt
          handoff.sharingModel sharingSourceDerivation
            sharingDerivationObtains)
    (handoffSourceRealized :
      handoffDerivationObtains handoffSourceDerivation) :
    handoff.SourceSensitiveEntanglementGroundedTripartiteSharingAt
      entanglementSourceDerivation entanglementDerivationObtains
        sharingSourceDerivation sharingDerivationObtains
          handoffSourceDerivation handoffDerivationObtains :=
  ⟨composed,
    handoff
      |>.source_explanations_and_handoff_derivation_realize_source_sensitive_pair_sharing_handoff
        entanglementSourceDerivation entanglementDerivationObtains
          sharingSourceDerivation sharingDerivationObtains
            handoffSourceDerivation handoffDerivationObtains
              composed.2.2.1 entanglementExplanation sharingExplanation
                handoffSourceRealized⟩

/-- Forgetting all source derivations preserves ordinary dominant sharing. -/
theorem source_sensitive_sharing_composition_entails_ordinary_composition
    (handoff :
      EntangledPairTripartiteSharingHandoff
        Description ParentState JointState System Regime)
    {EntanglementDerivation SharingDerivation HandoffDerivation :
      Type uDerivation}
    {entanglementSourceDerivation : EntanglementDerivation}
    {entanglementDerivationObtains : EntanglementDerivation -> Prop}
    {sharingSourceDerivation : SharingDerivation}
    {sharingDerivationObtains : SharingDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourceSensitive :
      handoff.SourceSensitiveEntanglementGroundedTripartiteSharingAt
        entanglementSourceDerivation entanglementDerivationObtains
          sharingSourceDerivation sharingDerivationObtains
            handoffSourceDerivation handoffDerivationObtains) :
    handoff.NonvacuousEntanglementGroundedTripartiteSharingAt :=
  sourceSensitive.1

/-- A source-sensitive handoff exposes its bipartite derivation. -/
theorem source_sensitive_pair_sharing_handoff_exposes_entanglement_derivation
    (handoff :
      EntangledPairTripartiteSharingHandoff
        Description ParentState JointState System Regime)
    {EntanglementDerivation SharingDerivation HandoffDerivation :
      Type uDerivation}
    {entanglementSourceDerivation : EntanglementDerivation}
    {entanglementDerivationObtains : EntanglementDerivation -> Prop}
    {sharingSourceDerivation : SharingDerivation}
    {sharingDerivationObtains : SharingDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourceSensitive :
      handoff.SourceSensitiveEntangledPairSharingHandoffAt
        entanglementSourceDerivation entanglementDerivationObtains
          sharingSourceDerivation sharingDerivationObtains
            handoffSourceDerivation handoffDerivationObtains) :
    entanglementDerivationObtains entanglementSourceDerivation :=
  handoff.entanglementContext
    |>.source_structural_bipartite_entanglement_explanation_exposes_derivation
      sourceSensitive.2.1

/-- A source-sensitive handoff exposes its tripartite derivation. -/
theorem source_sensitive_pair_sharing_handoff_exposes_sharing_derivation
    (handoff :
      EntangledPairTripartiteSharingHandoff
        Description ParentState JointState System Regime)
    {EntanglementDerivation SharingDerivation HandoffDerivation :
      Type uDerivation}
    {entanglementSourceDerivation : EntanglementDerivation}
    {entanglementDerivationObtains : EntanglementDerivation -> Prop}
    {sharingSourceDerivation : SharingDerivation}
    {sharingDerivationObtains : SharingDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourceSensitive :
      handoff.SourceSensitiveEntangledPairSharingHandoffAt
        entanglementSourceDerivation entanglementDerivationObtains
          sharingSourceDerivation sharingDerivationObtains
            handoffSourceDerivation handoffDerivationObtains) :
    sharingDerivationObtains sharingSourceDerivation :=
  handoff.sharingContext
    |>.source_structural_tripartite_exclusion_exposes_derivation
      sourceSensitive.2.2.1

/-- A source-sensitive handoff exposes its paper-local join derivation. -/
theorem source_sensitive_pair_sharing_handoff_exposes_handoff_derivation
    (handoff :
      EntangledPairTripartiteSharingHandoff
        Description ParentState JointState System Regime)
    {EntanglementDerivation SharingDerivation HandoffDerivation :
      Type uDerivation}
    {entanglementSourceDerivation : EntanglementDerivation}
    {entanglementDerivationObtains : EntanglementDerivation -> Prop}
    {sharingSourceDerivation : SharingDerivation}
    {sharingDerivationObtains : SharingDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (sourceSensitive :
      handoff.SourceSensitiveEntangledPairSharingHandoffAt
        entanglementSourceDerivation entanglementDerivationObtains
          sharingSourceDerivation sharingDerivationObtains
            handoffSourceDerivation handoffDerivationObtains) :
    handoffDerivationObtains handoffSourceDerivation :=
  sourceSensitive.2.2.2

theorem composed_tripartite_sharing_retains_nonvacuous_bipartite_entanglement
    (handoff :
      EntangledPairTripartiteSharingHandoff
        Description ParentState JointState System Regime)
    (composed : handoff.NonvacuousEntanglementGroundedTripartiteSharingAt) :
    handoff.entanglementModel.NonvacuousBipartiteEntanglementAt :=
  composed.2.1

theorem composed_tripartite_sharing_retains_nonvacuous_sharing_constraint
    (handoff :
      EntangledPairTripartiteSharingHandoff
        Description ParentState JointState System Regime)
    (composed : handoff.NonvacuousEntanglementGroundedTripartiteSharingAt) :
    handoff.sharingContext.NonvacuousTripartiteSharingConstraintAt
      handoff.sharingModel :=
  composed.2.2.2

/--
An actually entangled competing pair contradicts the completed exclusion.
The contradiction uses its positive witness and the exact paper-local demand
identification; it is not postulated as an opaque endpoint.
-/
theorem entangled_competing_pair_and_sharing_constraint_are_inconsistent
    (handoff :
      EntangledPairTripartiteSharingHandoff
        Description ParentState JointState System Regime)
    (competing : handoff.pairDemandRole = .competing)
    (pair : handoff.entanglementModel.NonvacuousBipartiteEntanglementAt)
    (calculation : handoff.SelectedEntangledPairSharingHandoffAt)
    (sharing :
      handoff.sharingContext.NonvacuousTripartiteSharingConstraintAt
        handoff.sharingModel) :
    False := by
  have demandAgreement :
      handoff.entanglementModel.witnessValue
          handoff.entanglementModel.jointState =
        handoff.sharingModel.secondDemand
          handoff.sharingModel.description
          handoff.sharingModel.firstSubsystem
          handoff.sharingModel.secondSubsystem
          handoff.sharingModel.thirdSubsystem
          handoff.sharingModel.regime := by
    simpa [PairWitnessMatchesSelectedSharingDemandAt, competing]
      using calculation.2.1
  apply sharing.2.2.2
  change
    0 < handoff.sharingModel.secondDemand
      handoff.sharingModel.description
      handoff.sharingModel.firstSubsystem
      handoff.sharingModel.secondSubsystem
      handoff.sharingModel.thirdSubsystem
      handoff.sharingModel.regime
  rw [<- demandAgreement]
  exact pair.2.1

/--
A source-sensitive competing-pair handoff is itself inconsistent. Its
bipartite source explanation supplies the actual positive entangled pair,
while its sharing source explanation supplies the completed exclusion; the
exact paper-local handoff identifies the competing demand.
-/
theorem source_sensitive_competing_pair_sharing_handoff_is_inconsistent
    (handoff :
      EntangledPairTripartiteSharingHandoff
        Description ParentState JointState System Regime)
    {EntanglementDerivation SharingDerivation HandoffDerivation :
      Type uDerivation}
    {entanglementSourceDerivation : EntanglementDerivation}
    {entanglementDerivationObtains : EntanglementDerivation -> Prop}
    {sharingSourceDerivation : SharingDerivation}
    {sharingDerivationObtains : SharingDerivation -> Prop}
    {handoffSourceDerivation : HandoffDerivation}
    {handoffDerivationObtains : HandoffDerivation -> Prop}
    (competing : handoff.pairDemandRole = .competing)
    (sourceSensitive :
      handoff.SourceSensitiveEntangledPairSharingHandoffAt
        entanglementSourceDerivation entanglementDerivationObtains
          sharingSourceDerivation sharingDerivationObtains
            handoffSourceDerivation handoffDerivationObtains) :
    False := by
  have pair :=
    handoff.entanglementContext
      |>.structural_bipartite_entanglement_explanation_entails_nonvacuous_state
        (handoff.entanglementContext
          |>.source_structural_bipartite_entanglement_explanation_entails_ordinary_explanation
            sourceSensitive.2.1)
  have sharing :=
    handoff.sharingContext
      |>.source_structural_tripartite_exclusion_entails_nonvacuous_sharing_constraint
        sourceSensitive.2.2.1
  exact
    handoff.entangled_competing_pair_and_sharing_constraint_are_inconsistent
      competing pair sourceSensitive.1 sharing

namespace Countermodels

open TripartiteSharingContext.Countermodels

def dominantEntangledPair :
    BipartiteEntanglementModel
      TestDescription Unit Unit TestSystem TestRegime where
  description := .selected
  parentState := ()
  jointState := ()
  firstSubsystem := .first
  secondSubsystem := .second
  regime := .selected
  validAt := fun _ _ => True
  parentStatePreparedAt := fun _ _ _ => True
  jointStateReducedFromAt := fun _ _ _ _ _ => True
  separableAt := fun _ _ _ _ => False
  classicallyCorrelatedAt := fun _ _ _ _ => False
  jointStatePureAt := fun _ _ => True
  witnessCalibrationAt := fun _ _ _ _ => True
  witnessValue := fun _ => 1
  firstMarginalEntropy := fun _ => 1

/-- The exact context selecting the finite dominant entangled pair. -/
def dominantEntangledPairContext :
    BipartiteEntanglementContext
      TestDescription Unit Unit TestSystem TestRegime where
  selectedDescription := .selected
  selectedParentState := ()
  selectedJointState := ()
  selectedFirstSubsystem := .first
  selectedSecondSubsystem := .second
  selectedRegime := .selected
  validity := { validAt := fun _ _ => True }
  parentStatePreparedAt := fun _ _ _ => True
  jointStateReducedFromAt := fun _ _ _ _ _ => True
  separableAt := fun _ _ _ _ => False
  classicallyCorrelatedAt := fun _ _ _ _ => False
  jointStatePureAt := fun _ _ => True
  witnessCalibrationAt := fun _ _ _ _ => True
  witnessValue := fun _ => 1
  firstMarginalEntropy := fun _ => 1

def completedDominantPairSharing :
    EntangledPairTripartiteSharingHandoff
      TestDescription Unit Unit TestSystem TestRegime where
  entanglementContext := dominantEntangledPairContext
  entanglementModel := dominantEntangledPair
  sharingContext := completedTripartiteSharing
  sharingModel := completedTripartiteSharing.selectedModel
  pairDemandRole := .dominant
  paperLocalPairSharingCalculationAt := fun _ _ role => role = .dominant

theorem dominant_entangled_pair_and_completed_sharing_really_coexist :
    completedDominantPairSharing
      |>.NonvacuousEntanglementGroundedTripartiteSharingAt := by
  dsimp [NonvacuousEntanglementGroundedTripartiteSharingAt,
    BipartiteEntanglementModel.NonvacuousBipartiteEntanglementAt,
    BipartiteEntanglementModel.SelectedBipartiteSetupAt,
    BipartiteEntanglementModel.PositiveEntanglementWitnessAt,
    BipartiteEntanglementModel.SeparableAt,
    SelectedEntangledPairSharingHandoffAt,
    SelectedEntangledPairSharingAlignmentAt,
    PairWitnessMatchesSelectedSharingDemandAt,
    BipartiteEntanglementContext.SelectedBipartiteEntanglementSemanticsAt,
    BipartiteEntanglementContext.selectedModel,
    BipartiteEntanglementContext.modelAt,
    TripartiteSharingContext.SelectedTripartiteSharingSemanticsAt,
    TripartiteSharingContext.NonvacuousTripartiteSharingConstraintAt,
    TripartiteSharingContext.TripartiteSharingSetupAt,
    TripartiteSharingContext.SharingBoundAt,
    TripartiteSharingContext.DominantDemandAt,
    TripartiteSharingContext.PositiveCompetingDemandAt,
    TripartiteSharingModel.TripartiteSharingSetup,
    TripartiteSharingModel.PairwiseDistinctSubsystems,
    TripartiteSharingModel.SharingBound,
    TripartiteSharingModel.DominantDemand,
    TripartiteSharingModel.PositiveCompetingDemand,
    TripartiteSharingContext.selectedModel,
    TripartiteSharingContext.modelAt,
    completedDominantPairSharing, dominantEntangledPairContext,
    dominantEntangledPair,
    completedTripartiteSharing]
  norm_num
  exact ⟨by decide, by decide, by decide⟩

/-- The finite dominant pair has the complete calibrated witness route. -/
theorem dominant_entangled_pair_has_applicable_calibrated_witness_route :
    dominantEntangledPairContext.BipartiteEntanglementRouteApplicableAt
      dominantEntangledPair := by
  norm_num [BipartiteEntanglementContext.BipartiteEntanglementRouteApplicableAt,
    BipartiteEntanglementContext.SelectedBipartiteEntanglementSemanticsAt,
    BipartiteEntanglementContext.selectedModel,
    BipartiteEntanglementContext.modelAt,
    BipartiteEntanglementModel.SelectedBipartiteSetupAt,
    BipartiteEntanglementModel.PositiveEntanglementWitnessAt,
    BipartiteEntanglementModel.SeparableWitnessUpperBoundAt,
    BipartiteEntanglementModel.SeparableAt,
    dominantEntangledPairContext, dominantEntangledPair]
  exact by decide

/-- Both child calculations may have independently realized provenance. -/
def availablePairSharingChildDerivationObtains : Unit -> Prop :=
  fun _ => True

/-- A deliberately absent source for the pair-to-demand handoff itself. -/
inductive MissingEntangledPairSharingHandoffDerivation where
  | absent
deriving DecidableEq, Repr

def missingEntangledPairSharingHandoffDerivationObtains :
    MissingEntangledPairSharingHandoffDerivation -> Prop :=
  fun _ => False

/--
Completed dominant sharing and both source-sensitive child explanations do
not manufacture the paper-local pair-to-demand derivation.
-/
theorem
    completed_sharing_composition_and_child_sources_without_handoff_derivation_have_no_source_sensitive_composition :
    (completedDominantPairSharing
      |>.NonvacuousEntanglementGroundedTripartiteSharingAt) ∧
      (dominantEntangledPairContext
        |>.SourceStructuralBipartiteEntanglementExplanationAt
          dominantEntangledPair () availablePairSharingChildDerivationObtains) ∧
        (completedTripartiteSharing
          |>.SourceStructuralTripartiteSharingExclusionExplanationAt
            completedTripartiteSharing.selectedModel
              () availablePairSharingChildDerivationObtains) ∧
          ¬(completedDominantPairSharing
            |>.SourceSensitiveEntanglementGroundedTripartiteSharingAt
              () availablePairSharingChildDerivationObtains
                () availablePairSharingChildDerivationObtains
                  .absent
                    missingEntangledPairSharingHandoffDerivationObtains) := by
  have composed :=
    dominant_entangled_pair_and_completed_sharing_really_coexist
  have entanglementExplanation :
      dominantEntangledPairContext
        |>.SourceStructuralBipartiteEntanglementExplanationAt
          dominantEntangledPair ()
            availablePairSharingChildDerivationObtains :=
    dominantEntangledPairContext
      |>.source_derivation_and_applicable_witness_route_realize_source_structural_bipartite_entanglement_explanation
        () availablePairSharingChildDerivationObtains trivial
          dominant_entangled_pair_has_applicable_calibrated_witness_route
  have sharingRoute :
      completedTripartiteSharing
        |>.TripartiteSharingConstraintRouteApplicableAt
          completedTripartiteSharing.selectedModel :=
    ⟨rfl, composed.2.2.2.1, composed.2.2.2.2.1⟩
  have sharingExplanation :
      completedTripartiteSharing
        |>.SourceStructuralTripartiteSharingExclusionExplanationAt
          completedTripartiteSharing.selectedModel
            () availablePairSharingChildDerivationObtains :=
    completedTripartiteSharing
      |>.source_derivation_route_and_dominant_demand_realize_source_structural_tripartite_exclusion
        () availablePairSharingChildDerivationObtains trivial
          sharingRoute composed.2.2.2.2.2.1
  refine ⟨composed, entanglementExplanation, sharingExplanation, ?_⟩
  intro sourceSensitive
  have missing :=
    completedDominantPairSharing
      |>.source_sensitive_pair_sharing_handoff_exposes_handoff_derivation
        sourceSensitive.2
  exact missing

def completedPairAndSharingWithoutCalculation :
    EntangledPairTripartiteSharingHandoff
      TestDescription Unit Unit TestSystem TestRegime :=
  { completedDominantPairSharing with
    paperLocalPairSharingCalculationAt := fun _ _ _ => False }

theorem completed_pair_and_sharing_do_not_supply_paper_local_handoff :
    BipartiteEntanglementModel.NonvacuousBipartiteEntanglementAt
        completedPairAndSharingWithoutCalculation.entanglementModel /\
      TripartiteSharingContext.NonvacuousTripartiteSharingConstraintAt
          completedPairAndSharingWithoutCalculation.sharingContext
          completedPairAndSharingWithoutCalculation.sharingModel /\
        Not (SelectedEntangledPairSharingHandoffAt
          completedPairAndSharingWithoutCalculation) := by
  have completed := dominant_entangled_pair_and_completed_sharing_really_coexist
  refine ⟨completed.2.1, completed.2.2.2, ?_⟩
  intro handoff
  exact handoff.2.2

def competingEntangledPair :
    BipartiteEntanglementModel
      TestDescription Unit Unit TestSystem TestRegime :=
  { dominantEntangledPair with
    firstSubsystem := .second
    secondSubsystem := .third }

/-- The exact context selecting the finite competing entangled pair. -/
def competingEntangledPairContext :
    BipartiteEntanglementContext
      TestDescription Unit Unit TestSystem TestRegime :=
  { dominantEntangledPairContext with
    selectedFirstSubsystem := .second
    selectedSecondSubsystem := .third }

def competingPairWithoutSharingBound :
    EntangledPairTripartiteSharingHandoff
      TestDescription Unit Unit TestSystem TestRegime where
  entanglementContext := competingEntangledPairContext
  entanglementModel := competingEntangledPair
  sharingContext := setupWithoutBound
  sharingModel := setupWithoutBound.selectedModel
  pairDemandRole := .competing
  paperLocalPairSharingCalculationAt := fun _ _ role => role = .competing

theorem competing_pair_handoff_does_not_supply_the_sharing_bound :
    BipartiteEntanglementModel.NonvacuousBipartiteEntanglementAt
        competingPairWithoutSharingBound.entanglementModel /\
      SelectedEntangledPairSharingHandoffAt competingPairWithoutSharingBound /\
        Not (TripartiteSharingContext.SharingBoundAt
          competingPairWithoutSharingBound.sharingContext
          competingPairWithoutSharingBound.sharingModel) := by
  dsimp [BipartiteEntanglementModel.NonvacuousBipartiteEntanglementAt,
    BipartiteEntanglementModel.SelectedBipartiteSetupAt,
    BipartiteEntanglementModel.PositiveEntanglementWitnessAt,
    BipartiteEntanglementModel.SeparableAt,
    SelectedEntangledPairSharingHandoffAt,
    SelectedEntangledPairSharingAlignmentAt,
    PairWitnessMatchesSelectedSharingDemandAt,
    BipartiteEntanglementContext.SelectedBipartiteEntanglementSemanticsAt,
    BipartiteEntanglementContext.selectedModel,
    BipartiteEntanglementContext.modelAt,
    TripartiteSharingContext.SelectedTripartiteSharingSemanticsAt,
    TripartiteSharingContext.SharingBoundAt,
    TripartiteSharingModel.SharingBound,
    TripartiteSharingContext.selectedModel,
    TripartiteSharingContext.modelAt,
    competingPairWithoutSharingBound, competingEntangledPairContext,
    competingEntangledPair, dominantEntangledPairContext,
    dominantEntangledPair, setupWithoutBound]
  norm_num
  decide

theorem dominant_pair_cannot_be_reclassified_as_competing :
    let changed :=
      { completedDominantPairSharing with pairDemandRole := .competing }
    Not changed.SelectedEntangledPairSharingAlignmentAt := by
  intro changed alignment
  have firstRole := alignment.2.2.2.2.1
  exact TestSystem.noConfusion firstRole

end Countermodels

end EntangledPairTripartiteSharingHandoff

end PhysicsLogic.Framework
