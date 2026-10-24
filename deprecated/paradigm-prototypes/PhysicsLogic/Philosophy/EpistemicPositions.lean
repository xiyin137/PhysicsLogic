/-!
Archived prototype removed from the active package after a semantic-client
audit found no paper, framework, or non-aggregate foundation user and no
primary-source grounding for its author-level acceptance predicates. The
source-facing epistemic-status vocabulary remains active in
`PhysicsLogic/Philosophy/EpistemicStatus.lean`.
-/

import PhysicsLogic.Philosophy.Observability
import PhysicsLogic.Philosophy.Representation
import PhysicsLogic.Philosophy.TheoryModel

/-!
# Epistemic and Representational Positions

Positions are defined as commitments over neutral semantic relations.  The
truth or adequacy of a model is kept separate from an agent's commitment to
truth or adequacy.  Entity representation and structural representation are
also independent.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy.EpistemicPositions

open PhysicsLogic.Philosophy.Observability
open PhysicsLogic.Philosophy.Representation
open PhysicsLogic.Philosophy.TheoryModel

universe uAgent uWorld uTheory uModel uClaim uSystem uDescription uRegime
  uObservable uValue

structure AcceptanceContext
    (Agent : Type uAgent) (World : Type uWorld) (Theory : Type uTheory)
    (Model : Type uModel) (Claim : Type uClaim) (System : Type uSystem)
    (Description : Type uDescription) (Regime : Type uRegime)
    (Observable : Type uObservable) (Value : Type uValue) where
  empirical : EmpiricalContext System Description Regime Observable Value
  theoryModel : TheoryModelContext World Theory Model Claim Regime
  descriptionUsesModel : Description → Model → Prop
  acceptsTheory : Agent → Theory → Regime → Prop
  usesDescription : Agent → Description → Regime → Prop
  commitsToTruth : Agent → Theory → World → Regime → Prop
  commitsToAdequacy :
    Agent → Description → System → Regime → Prop

variable
  {Agent : Type uAgent} {World : Type uWorld} {Theory : Type uTheory}
  {Model : Type uModel} {Claim : Type uClaim} {System : Type uSystem}
  {Description : Type uDescription} {Regime : Type uRegime}
  {Observable : Type uObservable} {Value : Type uValue}

def AcceptanceContext.WorldDirectedCommitmentAt
    (context :
      AcceptanceContext Agent World Theory Model Claim System
        Description Regime Observable Value)
    (agent : Agent) (world : World) (theory : Theory)
    (regime : Regime) : Prop :=
  context.acceptsTheory agent theory regime ∧
    context.commitsToTruth agent theory world regime

def AcceptanceContext.AdequacyCommitmentAt
    (context :
      AcceptanceContext Agent World Theory Model Claim System
        Description Regime Observable Value)
    (agent : Agent) (description : Description) (system : System)
    (regime : Regime) : Prop :=
  context.usesDescription agent description regime ∧
    context.commitsToAdequacy agent description system regime

def AcceptanceContext.AcceptanceTargetAt
    (context :
      AcceptanceContext Agent World Theory Model Claim System
        Description Regime Observable Value)
    (theory : Theory) (model : Model) (description : Description) : Prop :=
  context.descriptionUsesModel description model ∧
    context.theoryModel.modelOf model theory

/--
A world-directed acceptance stance records what the agent accepts and commits
to. It does not assert that the accepted theory is true, world-sound, or even
empirically adequate.
-/
def AcceptanceContext.WorldDirectedAcceptanceAt
    (context :
      AcceptanceContext Agent World Theory Model Claim System
        Description Regime Observable Value)
    (agent : Agent) (world : World) (theory : Theory) (model : Model)
    (description : Description) (system : System) (regime : Regime) : Prop :=
  context.WorldDirectedCommitmentAt agent world theory regime ∧
    context.AdequacyCommitmentAt agent description system regime ∧
      context.AcceptanceTargetAt theory model description

def AcceptanceContext.AdequacyOnlyAcceptanceAt
    (context :
      AcceptanceContext Agent World Theory Model Claim System
        Description Regime Observable Value)
    (agent : Agent) (world : World) (theory : Theory) (model : Model)
    (description : Description) (system : System) (regime : Regime) : Prop :=
  context.acceptsTheory agent theory regime ∧
    context.AdequacyCommitmentAt agent description system regime ∧
      ¬context.commitsToTruth agent theory world regime ∧
        context.AcceptanceTargetAt theory model description

def AcceptanceContext.InstrumentalUseAt
    (context :
      AcceptanceContext Agent World Theory Model Claim System
        Description Regime Observable Value)
    (agent : Agent) (description : Description) (regime : Regime) : Prop :=
  context.usesDescription agent description regime

def AcceptanceContext.EmpiricallySuccessfulUseAt
    (context :
      AcceptanceContext Agent World Theory Model Claim System
        Description Regime Observable Value)
    (agent : Agent) (description : Description) (system : System)
    (regime : Regime) (sector : Observable → Prop) : Prop :=
  context.InstrumentalUseAt agent description regime ∧
    context.empirical.EmpiricallyAdequate
      description system regime sector

def AcceptanceContext.WorldDirectedAcceptanceVindicatedAt
    (context :
      AcceptanceContext Agent World Theory Model Claim System
        Description Regime Observable Value)
    (agent : Agent) (world : World) (theory : Theory) (model : Model)
    (description : Description) (system : System) (regime : Regime)
    (sector : Observable → Prop) : Prop :=
  context.WorldDirectedAcceptanceAt
      agent world theory model description system regime ∧
    context.theoryModel.ModelConclusionsAreWorldSound model world regime ∧
      context.empirical.EmpiricallyAdequate
        description system regime sector

def AcceptanceContext.AdequacyOnlyAcceptanceVindicatedAt
    (context :
      AcceptanceContext Agent World Theory Model Claim System
        Description Regime Observable Value)
    (agent : Agent) (world : World) (theory : Theory) (model : Model)
    (description : Description) (system : System) (regime : Regime)
    (sector : Observable → Prop) : Prop :=
  context.AdequacyOnlyAcceptanceAt
      agent world theory model description system regime ∧
    context.empirical.EmpiricallyAdequate
      description system regime sector

theorem world_directed_acceptance_exposes_commitments_and_target
    (context :
      AcceptanceContext Agent World Theory Model Claim System
        Description Regime Observable Value)
    (agent : Agent) (world : World) (theory : Theory) (model : Model)
    (description : Description) (system : System) (regime : Regime)
    (acceptance :
      context.WorldDirectedAcceptanceAt agent world theory model
        description system regime) :
    context.WorldDirectedCommitmentAt agent world theory regime ∧
      context.AdequacyCommitmentAt agent description system regime ∧
        context.AcceptanceTargetAt theory model description :=
  acceptance

theorem adequacy_only_acceptance_exposes_commitment_and_target
    (context :
      AcceptanceContext Agent World Theory Model Claim System
        Description Regime Observable Value)
    (agent : Agent) (world : World) (theory : Theory) (model : Model)
    (description : Description) (system : System) (regime : Regime)
    (acceptance :
      context.AdequacyOnlyAcceptanceAt agent world theory model
        description system regime) :
    context.AdequacyCommitmentAt agent description system regime ∧
      ¬context.commitsToTruth agent theory world regime ∧
        context.AcceptanceTargetAt theory model description :=
  acceptance.2

theorem vindicated_world_directed_acceptance_contains_soundness_and_adequacy
    (context :
      AcceptanceContext Agent World Theory Model Claim System
        Description Regime Observable Value)
    (agent : Agent) (world : World) (theory : Theory) (model : Model)
    (description : Description) (system : System) (regime : Regime)
    (sector : Observable → Prop)
    (acceptance :
      context.WorldDirectedAcceptanceVindicatedAt agent world theory model
        description system regime sector) :
    context.theoryModel.ModelConclusionsAreWorldSound model world regime ∧
      context.empirical.EmpiricallyAdequate
        description system regime sector :=
  acceptance.2

theorem adequacy_only_acceptance_is_instrumental_use
    (context :
      AcceptanceContext Agent World Theory Model Claim System
        Description Regime Observable Value)
    (agent : Agent) (world : World) (theory : Theory) (model : Model)
    (description : Description) (system : System) (regime : Regime)
    (acceptance :
      context.AdequacyOnlyAcceptanceAt agent world theory
        model description system regime) :
    context.InstrumentalUseAt agent description regime :=
  acceptance.2.1.1

theorem vindicated_adequacy_only_acceptance_is_empirically_successful_use
    (context :
      AcceptanceContext Agent World Theory Model Claim System
        Description Regime Observable Value)
    (agent : Agent) (world : World) (theory : Theory) (model : Model)
    (description : Description) (system : System) (regime : Regime)
    (sector : Observable → Prop)
    (acceptance :
      context.AdequacyOnlyAcceptanceVindicatedAt agent world theory
        model description system regime sector) :
    context.EmpiricallySuccessfulUseAt
      agent description system regime sector :=
  ⟨acceptance.1.2.1.1, acceptance.2⟩

universe uModelEntity uWorldEntity uModelRelation uWorldRelation

structure StructuralRepresentationContext
    (Model : Type uModel) (World : Type uWorld)
    (ModelEntity : Type uModelEntity) (WorldEntity : Type uWorldEntity)
    (ModelRelation : Type uModelRelation)
    (WorldRelation : Type uWorldRelation) (Regime : Type uRegime) where
  entityInModel : ModelEntity → Model → Prop
  entityInWorld : WorldEntity → World → Prop
  relationInModel : ModelRelation → Model → Prop
  relationInWorld : WorldRelation → World → Prop
  representsEntity :
    ModelEntity → WorldEntity → Model → World → Regime → Prop
  representsRelation :
    ModelRelation → WorldRelation → Model → World → Regime → Prop

variable
  {ModelEntity : Type uModelEntity} {WorldEntity : Type uWorldEntity}
  {ModelRelation : Type uModelRelation}
  {WorldRelation : Type uWorldRelation}

def StructuralRepresentationContext.EntityRepresentationAt
    (context :
      StructuralRepresentationContext Model World ModelEntity WorldEntity
        ModelRelation WorldRelation Regime)
    (model : Model) (world : World) (regime : Regime) : Prop :=
  ∀ modelEntity,
    context.entityInModel modelEntity model →
      ∃ worldEntity,
        context.entityInWorld worldEntity world ∧
          context.representsEntity
            modelEntity worldEntity model world regime

def StructuralRepresentationContext.StructuralRepresentationAt
    (context :
      StructuralRepresentationContext Model World ModelEntity WorldEntity
        ModelRelation WorldRelation Regime)
    (model : Model) (world : World) (regime : Regime) : Prop :=
  ∀ modelRelation,
    context.relationInModel modelRelation model →
      ∃ worldRelation,
        context.relationInWorld worldRelation world ∧
          context.representsRelation
            modelRelation worldRelation model world regime

def StructuralRepresentationContext.StructureWithoutEntityCommitmentAt
    (context :
      StructuralRepresentationContext Model World ModelEntity WorldEntity
        ModelRelation WorldRelation Regime)
    (model : Model) (world : World) (regime : Regime) : Prop :=
  context.StructuralRepresentationAt model world regime ∧
    ¬context.EntityRepresentationAt model world regime

theorem structure_without_entity_commitment_preserves_relations_only
    (context :
      StructuralRepresentationContext Model World ModelEntity WorldEntity
        ModelRelation WorldRelation Regime)
    (model : Model) (world : World) (regime : Regime)
    (structural :
      context.StructureWithoutEntityCommitmentAt model world regime) :
    context.StructuralRepresentationAt model world regime ∧
      ¬context.EntityRepresentationAt model world regime :=
  structural

def OperationalExistenceCommitment
    {Quantity : Type uObservable} {Procedure : Type uDescription}
    {Apparatus : Type uModel} {Observer : Type uAgent}
    (context :
      MeasurementContext System Quantity Procedure Apparatus Observer Regime) :
    Prop :=
  context.OperationalExistencePrinciple

namespace Countermodels

inductive Stance where
  | worldDirected
  | adequacyOnly
deriving DecidableEq

def sharedAdequateTheory :
    AcceptanceContext
      Stance Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  empirical :=
    { observableIn := fun _ _ => True
      predicts := fun _ _ _ => True
      describes := fun _ _ _ => True
      obtains := fun _ _ _ => True }
  theoryModel :=
    { modelOf := fun _ _ => True
      represents := fun _ _ _ => True
      modelEntails := fun _ _ _ => True
      theoryEntails := fun _ _ _ => True
      trueIn := fun _ _ _ => True }
  descriptionUsesModel := fun _ _ => True
  acceptsTheory := fun _ _ _ => True
  usesDescription := fun _ _ _ => True
  commitsToTruth := fun stance _ _ _ => stance = .worldDirected
  commitsToAdequacy := fun _ _ _ _ => True

theorem world_directed_stance_accepts_shared_theory :
    sharedAdequateTheory.WorldDirectedAcceptanceAt
      .worldDirected () () () () () () := by
  exact ⟨⟨trivial, rfl⟩, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩

theorem adequacy_only_stance_accepts_shared_theory :
    sharedAdequateTheory.AdequacyOnlyAcceptanceAt
      .adequacyOnly () () () () () () := by
  refine ⟨trivial, ⟨trivial, trivial⟩, ?_, ⟨trivial, trivial⟩⟩
  · intro equality
    cases equality

theorem world_directed_stance_is_vindicated_for_shared_theory :
    sharedAdequateTheory.WorldDirectedAcceptanceVindicatedAt
      .worldDirected () () () () () () (fun _ => True) := by
  exact
    ⟨world_directed_stance_accepts_shared_theory,
      ⟨trivial, fun claim entails => trivial⟩,
      ⟨trivial, fun observable selected observableIn value => Iff.rfl⟩⟩

theorem adequacy_only_stance_is_vindicated_for_shared_theory :
    sharedAdequateTheory.AdequacyOnlyAcceptanceVindicatedAt
      .adequacyOnly () () () () () () (fun _ => True) := by
  exact
    ⟨adequacy_only_stance_accepts_shared_theory,
      ⟨trivial, fun observable selected observableIn value => Iff.rfl⟩⟩

theorem identical_empirical_success_allows_distinct_epistemic_commitments :
    sharedAdequateTheory.WorldDirectedAcceptanceVindicatedAt
        .worldDirected () () () () () () (fun _ => True) ∧
      sharedAdequateTheory.AdequacyOnlyAcceptanceVindicatedAt
        .adequacyOnly () () () () () () (fun _ => True) :=
  ⟨world_directed_stance_is_vindicated_for_shared_theory,
    adequacy_only_stance_is_vindicated_for_shared_theory⟩

theorem adequacy_only_commitment_does_not_assert_theory_false :
    sharedAdequateTheory.AdequacyOnlyAcceptanceAt
        .adequacyOnly () () () () () () ∧
      sharedAdequateTheory.theoryModel.trueIn () () () :=
  ⟨adequacy_only_stance_accepts_shared_theory, trivial⟩

def truthCommittedButUnsound :
    AcceptanceContext Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  empirical :=
    { observableIn := fun _ _ => True
      predicts := fun _ _ _ => True
      describes := fun _ _ _ => True
      obtains := fun _ _ _ => True }
  theoryModel :=
    { modelOf := fun _ _ => True
      represents := fun _ _ _ => False
      modelEntails := fun _ _ _ => True
      theoryEntails := fun _ _ _ => True
      trueIn := fun _ _ _ => False }
  descriptionUsesModel := fun _ _ => True
  acceptsTheory := fun _ _ _ => True
  usesDescription := fun _ _ _ => True
  commitsToTruth := fun _ _ _ _ => True
  commitsToAdequacy := fun _ _ _ _ => True

theorem truth_commitment_does_not_establish_world_soundness :
    truthCommittedButUnsound.WorldDirectedCommitmentAt () () () () ∧
      ¬(truthCommittedButUnsound.theoryModel.ModelConclusionsAreWorldSound
        () () ()) := by
  constructor
  · exact ⟨trivial, trivial⟩
  · intro sound
    exact sound.1

theorem world_directed_acceptance_does_not_establish_world_soundness :
    truthCommittedButUnsound.WorldDirectedAcceptanceAt
        () () () () () () () ∧
      ¬(truthCommittedButUnsound.theoryModel.ModelConclusionsAreWorldSound
        () () ()) := by
  constructor
  · exact
      ⟨⟨trivial, trivial⟩,
        ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩
  · intro sound
    exact sound.1

theorem world_soundness_does_not_establish_truth_commitment :
    sharedAdequateTheory.theoryModel.ModelConclusionsAreWorldSound () () () ∧
      ¬sharedAdequateTheory.WorldDirectedCommitmentAt
        .adequacyOnly () () () := by
  constructor
  · exact ⟨trivial, fun claim entails => trivial⟩
  · intro commitment
    cases commitment.2

theorem world_soundness_does_not_establish_world_directed_acceptance :
    sharedAdequateTheory.theoryModel.ModelConclusionsAreWorldSound () () () ∧
      ¬sharedAdequateTheory.WorldDirectedAcceptanceAt
        .adequacyOnly () () () () () () := by
  constructor
  · exact ⟨trivial, fun claim entails => trivial⟩
  · intro acceptance
    cases acceptance.1.2

def adequacyCommittedButUnsuccessful :
    AcceptanceContext Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  empirical :=
    { observableIn := fun _ _ => True
      predicts := fun _ _ _ => True
      describes := fun _ _ _ => True
      obtains := fun _ _ _ => False }
  theoryModel :=
    { modelOf := fun _ _ => True
      represents := fun _ _ _ => True
      modelEntails := fun _ _ _ => True
      theoryEntails := fun _ _ _ => True
      trueIn := fun _ _ _ => True }
  descriptionUsesModel := fun _ _ => True
  acceptsTheory := fun _ _ _ => True
  usesDescription := fun _ _ _ => True
  commitsToTruth := fun _ _ _ _ => False
  commitsToAdequacy := fun _ _ _ _ => True

theorem adequacy_commitment_does_not_establish_empirical_adequacy :
    adequacyCommittedButUnsuccessful.AdequacyCommitmentAt () () () () ∧
      ¬(adequacyCommittedButUnsuccessful.empirical.EmpiricallyAdequate
        () () () (fun _ => True)) := by
  constructor
  · exact ⟨trivial, trivial⟩
  · intro adequate
    exact (adequate.2 () trivial trivial ()).mp trivial

theorem adequacy_only_acceptance_does_not_establish_empirical_adequacy :
    adequacyCommittedButUnsuccessful.AdequacyOnlyAcceptanceAt
        () () () () () () () ∧
      ¬(adequacyCommittedButUnsuccessful.empirical.EmpiricallyAdequate
        () () () (fun _ => True)) := by
  constructor
  · exact ⟨trivial, ⟨trivial, trivial⟩, id, ⟨trivial, trivial⟩⟩
  · intro adequate
    exact (adequate.2 () trivial trivial ()).mp trivial

def adequateWithoutAdequacyCommitment :
    AcceptanceContext Stance Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  { sharedAdequateTheory with
      commitsToAdequacy := fun _ _ _ _ => False }

theorem empirical_adequacy_does_not_establish_adequacy_commitment :
    adequateWithoutAdequacyCommitment.empirical.EmpiricallyAdequate
        () () () (fun _ => True) ∧
      ¬adequateWithoutAdequacyCommitment.AdequacyCommitmentAt
        .adequacyOnly () () () := by
  constructor
  · exact ⟨trivial, fun observable selected observableIn value => Iff.rfl⟩
  · intro commitment
    exact commitment.2

theorem empirical_adequacy_does_not_establish_adequacy_only_acceptance :
    adequateWithoutAdequacyCommitment.empirical.EmpiricallyAdequate
        () () () (fun _ => True) ∧
      ¬adequateWithoutAdequacyCommitment.AdequacyOnlyAcceptanceAt
        .adequacyOnly () () () () () () := by
  constructor
  · exact ⟨trivial, fun observable selected observableIn value => Iff.rfl⟩
  · intro acceptance
    exact acceptance.2.1.2

def structureWithoutEntities :
    StructuralRepresentationContext Unit Unit Unit Unit Unit Unit Unit where
  entityInModel := fun _ _ => True
  entityInWorld := fun _ _ => True
  relationInModel := fun _ _ => True
  relationInWorld := fun _ _ => True
  representsEntity := fun _ _ _ _ _ => False
  representsRelation := fun _ _ _ _ _ => True

theorem structural_representation_without_entity_representation :
    structureWithoutEntities.StructureWithoutEntityCommitmentAt
      () () () := by
  constructor
  · intro modelRelation inModel
    exact ⟨(), trivial, trivial⟩
  · intro entityRepresentation
    obtain ⟨worldEntity, inWorld, represents⟩ :=
      entityRepresentation () trivial
    exact represents

def entitiesWithoutStructure :
    StructuralRepresentationContext Unit Unit Unit Unit Unit Unit Unit where
  entityInModel := fun _ _ => True
  entityInWorld := fun _ _ => True
  relationInModel := fun _ _ => True
  relationInWorld := fun _ _ => True
  representsEntity := fun _ _ _ _ _ => True
  representsRelation := fun _ _ _ _ _ => False

theorem entity_representation_does_not_force_structural_representation :
    entitiesWithoutStructure.EntityRepresentationAt () () () ∧
      ¬entitiesWithoutStructure.StructuralRepresentationAt () () () := by
  constructor
  · intro modelEntity inModel
    exact ⟨(), trivial, trivial⟩
  · intro structural
    obtain ⟨worldRelation, inWorld, represents⟩ :=
      structural () trivial
    exact represents

end Countermodels

end PhysicsLogic.Philosophy.EpistemicPositions
