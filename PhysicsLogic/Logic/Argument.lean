import PhysicsLogic.Logic.Formula

/-!
# Paper Argument Syntax

This file records claims and the directed inference steps asserted by a paper.
Justification classifications are descriptive: none of them supplies a proof
of the conclusion formula.
-/

set_option autoImplicit false

namespace PhysicsLogic.Logic

universe u v w

inductive SourceRelation where
  | directStatement
  | normalizedStatement
  | reconstructedStep
  | laterClarification
deriving DecidableEq, Repr

structure SourceRef where
  work : String
  locator : String
  relation : SourceRelation
deriving DecidableEq, Repr

inductive ClaimRole where
  | termDefinition
  | setupPremise
  | intermediate
  | evidence
  | mainConclusion
  | interpretation
deriving DecidableEq, Repr

structure Claim (ClaimId : Type u) (Atom : Type v) where
  id : ClaimId
  formula : Formula Atom
  role : ClaimRole
  sources : List SourceRef := []
deriving Repr

inductive InferenceKind where
  | introduce
  | logicalComposition
  | transport
  | deformation
  | approximation
  | reduction
  | computation
  | obstruction
  | evidentialSupport
  | interpretation
deriving DecidableEq, Repr

inductive JustificationStatus where
  | definition
  | logicalRule
  | reductioHypothesis
  | physicalPrinciple
  | conjecture
  | authorExpectation
  | paperDerivation
  | importedResult
  | deferredCalculation
  | controlledApproximation
  | deformationArgument
  | interpretiveInference
  | openObligation
deriving DecidableEq, Repr

/--
Coarser epistemic classes used to summarize which kinds of input a claim
inherits through the paper's actual premise graph.
-/
inductive EpistemicClass where
  | deductive
  | temporaryAssumption
  | physicalInput
  | conjectural
  | expected
  | imported
  | deferred
  | approximate
  | deformation
  | interpretive
  | unresolved
deriving DecidableEq, Repr

namespace JustificationStatus

def epistemicClass : JustificationStatus → EpistemicClass
  | .definition
  | .logicalRule
  | .paperDerivation => .deductive
  | .reductioHypothesis => .temporaryAssumption
  | .physicalPrinciple => .physicalInput
  | .conjecture => .conjectural
  | .authorExpectation => .expected
  | .importedResult => .imported
  | .deferredCalculation => .deferred
  | .controlledApproximation => .approximate
  | .deformationArgument => .deformation
  | .interpretiveInference => .interpretive
  | .openObligation => .unresolved

end JustificationStatus

structure ArgumentStep (StepId : Type u) (ClaimId : Type v) where
  id : StepId
  premises : List ClaimId
  conclusion : ClaimId
  inference : InferenceKind
  justification : JustificationStatus
  /--
  Temporary reductio-introduction steps discharged by this inference.
  Discharge removes only those exact origins from the conclusion's epistemic
  basis; it does not assert the temporary hypotheses globally.
  -/
  discharges : List StepId := []
  sources : List SourceRef := []
deriving Repr

structure JustificationOrigin (StepId : Type u) where
  step : StepId
  status : JustificationStatus
deriving DecidableEq, Repr

structure PaperArgument
    (ClaimId : Type u) (StepId : Type v) (Atom : Type w) where
  title : String
  sources : List SourceRef
  claims : List (Claim ClaimId Atom)
  steps : List (ArgumentStep StepId ClaimId)
  mainConclusion : ClaimId
deriving Repr

namespace PaperArgument

variable {ClaimId : Type u} {StepId : Type v} {Atom : Type w}

def claimIds (argument : PaperArgument ClaimId StepId Atom) : List ClaimId :=
  argument.claims.map Claim.id

def stepIds (argument : PaperArgument ClaimId StepId Atom) : List StepId :=
  argument.steps.map ArgumentStep.id

def conclusionIds (argument : PaperArgument ClaimId StepId Atom) : List ClaimId :=
  argument.steps.map ArgumentStep.conclusion

abbrev ClaimJustificationBasis (ClaimId : Type u) (StepId : Type v) :=
  List (ClaimId × List (JustificationOrigin StepId))

private def lookupClaimJustificationOrigins [DecidableEq ClaimId]
    (id : ClaimId) : ClaimJustificationBasis ClaimId StepId →
      List (JustificationOrigin StepId)
  | [] => []
  | (candidate, origins) :: rest =>
      if candidate = id then
        origins
      else
        lookupClaimJustificationOrigins id rest

private def replaceClaimJustificationOrigins [DecidableEq ClaimId]
    (id : ClaimId) (origins : List (JustificationOrigin StepId))
    (basis : ClaimJustificationBasis ClaimId StepId) :
    ClaimJustificationBasis ClaimId StepId :=
  (id, origins) ::
    basis.filter fun entry => decide (entry.1 ≠ id)

/--
Build the epistemic dependency basis in paper order. A conclusion inherits the
justification origin of its own step and every origin already attached to its
premises.
-/
private def buildClaimJustificationBasis
    [DecidableEq ClaimId] [DecidableEq StepId]
    (basis : ClaimJustificationBasis ClaimId StepId) :
    List (ArgumentStep StepId ClaimId) →
      ClaimJustificationBasis ClaimId StepId
  | [] => basis
  | step :: rest =>
      let inherited :=
        step.premises.flatMap fun premise =>
          lookupClaimJustificationOrigins premise basis
      let previous :=
        lookupClaimJustificationOrigins step.conclusion basis
      let origin : JustificationOrigin StepId :=
        { step := step.id, status := step.justification }
      let activeInherited :=
        inherited.filter fun inheritedOrigin =>
          !step.discharges.contains inheritedOrigin.step
      let origins :=
        (origin :: previous ++ activeInherited).eraseDups
      buildClaimJustificationBasis
        (replaceClaimJustificationOrigins step.conclusion origins basis) rest

/--
Every source-mapped step whose justification contributes to the claim through
declared premise-to-conclusion steps.
-/
def claimJustificationOrigins [DecidableEq ClaimId] [DecidableEq StepId]
    (argument : PaperArgument ClaimId StepId Atom)
    (id : ClaimId) : List (JustificationOrigin StepId) :=
  lookupClaimJustificationOrigins id
    (buildClaimJustificationBasis [] argument.steps)

/--
All justification statuses contributed by the exact source-mapped origins of
a claim. This records epistemic provenance; it does not assert any paper claim
or discharge any physical assumption.
-/
def claimJustifications [DecidableEq ClaimId] [DecidableEq StepId]
    (argument : PaperArgument ClaimId StepId Atom)
    (id : ClaimId) : List JustificationStatus :=
  (argument.claimJustificationOrigins id).map
    JustificationOrigin.status |>.eraseDups

def claimDependencyStepIds [DecidableEq ClaimId] [DecidableEq StepId]
    (argument : PaperArgument ClaimId StepId Atom)
    (id : ClaimId) : List StepId :=
  (argument.claimJustificationOrigins id).map
    JustificationOrigin.step |>.eraseDups

def claimEpistemicClasses [DecidableEq ClaimId] [DecidableEq StepId]
    (argument : PaperArgument ClaimId StepId Atom)
    (id : ClaimId) : List EpistemicClass :=
  (argument.claimJustifications id).map
    JustificationStatus.epistemicClass |>.eraseDups

def claimDependsOnJustification [DecidableEq ClaimId] [DecidableEq StepId]
    (argument : PaperArgument ClaimId StepId Atom)
    (id : ClaimId) (status : JustificationStatus) : Bool :=
  (argument.claimJustifications id).contains status

def claimDependsOnEpistemicClass [DecidableEq ClaimId] [DecidableEq StepId]
    (argument : PaperArgument ClaimId StepId Atom)
    (id : ClaimId) (epistemicClass : EpistemicClass) : Bool :=
  (argument.claimEpistemicClasses id).contains epistemicClass

def claimDependsOnStep [DecidableEq ClaimId] [DecidableEq StepId]
    (argument : PaperArgument ClaimId StepId Atom)
    (id : ClaimId) (stepId : StepId) : Bool :=
  (argument.claimDependencyStepIds id).contains stepId

def claimHasJustificationOrigin
    [DecidableEq ClaimId] [DecidableEq StepId]
    (argument : PaperArgument ClaimId StepId Atom)
    (id : ClaimId) (stepId : StepId)
    (status : JustificationStatus) : Bool :=
  (argument.claimJustificationOrigins id).contains
    { step := stepId, status := status }

abbrev ClaimReliesOnJustification
    [DecidableEq ClaimId] [DecidableEq StepId]
    (argument : PaperArgument ClaimId StepId Atom)
    (id : ClaimId) (status : JustificationStatus) : Prop :=
  argument.claimDependsOnJustification id status = true

abbrev ClaimIndependentOfJustification
    [DecidableEq ClaimId] [DecidableEq StepId]
    (argument : PaperArgument ClaimId StepId Atom)
    (id : ClaimId) (status : JustificationStatus) : Prop :=
  argument.claimDependsOnJustification id status = false

abbrev ClaimReliesOnStep [DecidableEq ClaimId] [DecidableEq StepId]
    (argument : PaperArgument ClaimId StepId Atom)
    (id : ClaimId) (stepId : StepId) : Prop :=
  argument.claimDependsOnStep id stepId = true

abbrev ClaimIndependentOfStep [DecidableEq ClaimId] [DecidableEq StepId]
    (argument : PaperArgument ClaimId StepId Atom)
    (id : ClaimId) (stepId : StepId) : Prop :=
  argument.claimDependsOnStep id stepId = false

abbrev ClaimReliesOnJustificationOrigin
    [DecidableEq ClaimId] [DecidableEq StepId]
    (argument : PaperArgument ClaimId StepId Atom)
    (id : ClaimId) (stepId : StepId)
    (status : JustificationStatus) : Prop :=
  argument.claimHasJustificationOrigin id stepId status = true

private def findStep? [DecidableEq StepId] (id : StepId) :
    List (ArgumentStep StepId ClaimId) →
      Option (ArgumentStep StepId ClaimId)
  | [] => none
  | step :: rest =>
      if step.id = id then some step else findStep? id rest

/-- The declared argument step with the requested identifier, when present. -/
def step? [DecidableEq StepId]
    (argument : PaperArgument ClaimId StepId Atom)
    (id : StepId) : Option (ArgumentStep StepId ClaimId) :=
  findStep? id argument.steps

/-- The premise list and conclusion attached to a declared step identifier. -/
def stepRule? [DecidableEq StepId]
    (argument : PaperArgument ClaimId StepId Atom)
    (id : StepId) : Option (List ClaimId × ClaimId) :=
  (argument.step? id).map fun step => (step.premises, step.conclusion)

private theorem mem_of_findStep?_eq_some [DecidableEq StepId]
    (id : StepId) (steps : List (ArgumentStep StepId ClaimId))
    (expected : ArgumentStep StepId ClaimId)
    (lookup : findStep? id steps = some expected) :
    expected ∈ steps := by
  induction steps with
  | nil =>
      simp [findStep?] at lookup
  | cons step rest inductionHypothesis =>
      simp only [findStep?] at lookup
      split at lookup
      · simp_all
      · exact List.mem_cons_of_mem step (inductionHypothesis lookup)

private theorem id_eq_of_findStep?_eq_some [DecidableEq StepId]
    (id : StepId) (steps : List (ArgumentStep StepId ClaimId))
    (expected : ArgumentStep StepId ClaimId)
    (lookup : findStep? id steps = some expected) :
    expected.id = id := by
  induction steps with
  | nil =>
      simp [findStep?] at lookup
  | cons step rest inductionHypothesis =>
      simp only [findStep?] at lookup
      split at lookup
      · simp_all
      · exact inductionHypothesis lookup

theorem step_mem_of_step?_eq_some [DecidableEq StepId]
    (argument : PaperArgument ClaimId StepId Atom)
    (id : StepId) (expected : ArgumentStep StepId ClaimId)
    (lookup : argument.step? id = some expected) :
    expected ∈ argument.steps :=
  mem_of_findStep?_eq_some id argument.steps expected lookup

theorem step_id_eq_of_step?_eq_some [DecidableEq StepId]
    (argument : PaperArgument ClaimId StepId Atom)
    (id : StepId) (expected : ArgumentStep StepId ClaimId)
    (lookup : argument.step? id = some expected) :
    expected.id = id :=
  id_eq_of_findStep?_eq_some id argument.steps expected lookup

private def findClaimRole? [DecidableEq ClaimId] (id : ClaimId) :
    List (Claim ClaimId Atom) -> Option ClaimRole
  | [] => none
  | claim :: rest =>
      if claim.id = id then some claim.role else findClaimRole? id rest

def claimRole? [DecidableEq ClaimId]
    (argument : PaperArgument ClaimId StepId Atom)
    (id : ClaimId) : Option ClaimRole :=
  findClaimRole? id argument.claims

def claimsHaveSources (argument : PaperArgument ClaimId StepId Atom) : Bool :=
  argument.claims.all fun claim => !claim.sources.isEmpty

def stepsHaveSources (argument : PaperArgument ClaimId StepId Atom) : Bool :=
  argument.steps.all fun step => !step.sources.isEmpty

def allClaimsProduced [DecidableEq ClaimId]
    (argument : PaperArgument ClaimId StepId Atom) : Bool :=
  let producedClaims := argument.conclusionIds
  argument.claimIds.all producedClaims.contains

def claimsHaveUniqueProducer [DecidableEq ClaimId]
    (argument : PaperArgument ClaimId StepId Atom) : Bool :=
  argument.conclusionIds.Nodup

def claimsHaveEpistemicBasis [DecidableEq ClaimId] [DecidableEq StepId]
    (argument : PaperArgument ClaimId StepId Atom) : Bool :=
  argument.claimIds.all fun id =>
    !(argument.claimJustifications id).isEmpty

def reductioStepIds
    (argument : PaperArgument ClaimId StepId Atom) : List StepId :=
  (argument.steps.filter fun step =>
    step.justification == .reductioHypothesis).map ArgumentStep.id

def dischargedStepIds
    (argument : PaperArgument ClaimId StepId Atom) : List StepId :=
  argument.steps.flatMap ArgumentStep.discharges

def dischargeTargetsAreReductioSteps [DecidableEq StepId]
    (argument : PaperArgument ClaimId StepId Atom) : Bool :=
  argument.steps.all fun step =>
    step.discharges.all fun dischargedId =>
      match argument.step? dischargedId with
      | none => false
      | some discharged =>
          discharged.justification == .reductioHypothesis

def dischargeStepsUseTemporaryAssumptions
    [DecidableEq ClaimId] [DecidableEq StepId]
    (argument : PaperArgument ClaimId StepId Atom) : Bool :=
  argument.steps.all fun step =>
    step.discharges.all fun dischargedId =>
      step.premises.any fun premise =>
        argument.claimDependsOnStep premise dischargedId

def dischargeClassificationConsistent
    (argument : PaperArgument ClaimId StepId Atom) : Bool :=
  argument.steps.all fun step =>
    if step.discharges.isEmpty then
      true
    else
      step.inference == .obstruction &&
        step.justification == .logicalRule

def reductioLifecycleValid
    [DecidableEq ClaimId] [DecidableEq StepId]
    (argument : PaperArgument ClaimId StepId Atom) : Bool :=
  argument.dischargedStepIds.Nodup &&
    argument.reductioStepIds.all argument.dischargedStepIds.contains &&
    argument.dischargedStepIds.all argument.reductioStepIds.contains &&
    argument.dischargeTargetsAreReductioSteps &&
    argument.dischargeStepsUseTemporaryAssumptions &&
    argument.dischargeClassificationConsistent

private def derivationOrderValidFrom [DecidableEq ClaimId]
    (available : List ClaimId) :
    List (ArgumentStep StepId ClaimId) -> Bool
  | [] => true
  | step :: rest =>
      step.premises.all available.contains &&
        derivationOrderValidFrom (step.conclusion :: available) rest

def derivationOrderValid [DecidableEq ClaimId]
    (argument : PaperArgument ClaimId StepId Atom) : Bool :=
  derivationOrderValidFrom [] argument.steps

def mainConclusionHasRole [DecidableEq ClaimId]
    (argument : PaperArgument ClaimId StepId Atom) : Bool :=
  argument.claimRole? argument.mainConclusion == some .mainConclusion

def isInterpretationClaim [DecidableEq ClaimId]
    (argument : PaperArgument ClaimId StepId Atom) (id : ClaimId) : Bool :=
  argument.claimRole? id == some .interpretation

def interpretationUseIsolated [DecidableEq ClaimId]
    (argument : PaperArgument ClaimId StepId Atom) : Bool :=
  argument.steps.all fun step =>
    if step.premises.any (argument.isInterpretationClaim) then
      step.inference == .interpretation &&
        step.justification == .interpretiveInference
    else
      true

def interpretationClassificationConsistent [DecidableEq ClaimId]
    (argument : PaperArgument ClaimId StepId Atom) : Bool :=
  argument.steps.all fun step =>
    let conclusionIsInterpretation :=
      argument.isInterpretationClaim step.conclusion
    (step.inference == .interpretation) == conclusionIsInterpretation &&
      if conclusionIsInterpretation then
        step.justification == .interpretiveInference
      else
        true

def isEvidenceClaim [DecidableEq ClaimId]
    (argument : PaperArgument ClaimId StepId Atom) (id : ClaimId) : Bool :=
  argument.claimRole? id == some .evidence

def evidenceClassificationConsistent [DecidableEq ClaimId]
    (argument : PaperArgument ClaimId StepId Atom) : Bool :=
  argument.steps.all fun step =>
    (step.inference == .evidentialSupport) ==
      argument.isEvidenceClaim step.conclusion

def wellFormed [DecidableEq ClaimId] [DecidableEq StepId]
    (argument : PaperArgument ClaimId StepId Atom) : Bool :=
  let declaredClaims := argument.claimIds
  declaredClaims.Nodup &&
    argument.stepIds.Nodup &&
    declaredClaims.contains argument.mainConclusion &&
    argument.steps.all fun step =>
      declaredClaims.contains step.conclusion &&
        step.premises.all declaredClaims.contains

def auditable [DecidableEq ClaimId] [DecidableEq StepId]
    (argument : PaperArgument ClaimId StepId Atom) : Bool :=
  argument.wellFormed &&
    argument.claimsHaveSources &&
    argument.stepsHaveSources &&
    argument.allClaimsProduced &&
    argument.claimsHaveUniqueProducer &&
    argument.claimsHaveEpistemicBasis &&
    argument.reductioLifecycleValid &&
    argument.derivationOrderValid &&
    argument.mainConclusionHasRole &&
    argument.interpretationUseIsolated &&
    argument.interpretationClassificationConsistent &&
    argument.evidenceClassificationConsistent

theorem auditable_implies_wellFormed
    [DecidableEq ClaimId] [DecidableEq StepId]
    (argument : PaperArgument ClaimId StepId Atom)
    (auditable : argument.auditable = true) :
    argument.wellFormed = true := by
  unfold PaperArgument.auditable at auditable
  cases wellFormed : argument.wellFormed with
  | false => simp [wellFormed] at auditable
  | true => rfl

end PaperArgument

end PhysicsLogic.Logic
