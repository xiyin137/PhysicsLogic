/-!
# Scoped Computational Evidence

Computations in physics can support model-scoped claims without thereby
supplying mathematical proof, physical establishment, exhaustive numerical
validation, or license to transfer the result to another regime.

The context below is neutral about deterministic versus stochastic
algorithms, discretization, convergence, sampling, error estimation, and the
physical content of the calculated claim. Paper-local or technical
frameworks provide those meanings.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.ComputationalEvidence

universe uModel uRun uResult uClaim uCheck uRegime

/-- Proof-free relation families for one computational inference problem. -/
structure ComputationalEvidenceContext
    (Model : Type uModel) (Run : Type uRun) (Result : Type uResult)
    (Claim : Type uClaim) (Check : Type uCheck) (Regime : Type uRegime) where
  modelScopedAt : Model -> Regime -> Prop
  runRepresentsModelAt : Run -> Model -> Regime -> Prop
  runExecutedAt : Run -> Model -> Regime -> Prop
  resultProducedAt : Result -> Run -> Model -> Regime -> Prop
  checkRelevantAt :
    Check -> Run -> Model -> Result -> Claim -> Regime -> Prop
  checkPassedAt :
    Check -> Run -> Model -> Result -> Claim -> Regime -> Prop
  resultSupportsClaimAt :
    Result -> Claim -> Run -> Model -> Regime -> Prop

/--
Mathematical certification is a separate contract layered over computational
support. It is used only by papers that explicitly compare a numerical claim
with proof status.
-/
structure MathematicalCertificationContext
    (Model : Type uModel) (Run : Type uRun) (Result : Type uResult)
    (Claim : Type uClaim) (Check : Type uCheck) (Regime : Type uRegime) where
  evidence : ComputationalEvidenceContext Model Run Result Claim Check Regime
  claimMathematicallyProvenAt : Claim -> Model -> Regime -> Prop

namespace ComputationalEvidenceContext

variable
  {Model : Type uModel} {Run : Type uRun} {Result : Type uResult}
  {Claim : Type uClaim} {Check : Type uCheck} {Regime : Type uRegime}

/-- A selected validation family is nonempty and every selected check matters. -/
def SelectedCheckFamilyAt
    (context : ComputationalEvidenceContext
      Model Run Result Claim Check Regime)
    (selected : Check -> Prop) (run : Run) (model : Model)
    (result : Result) (claim : Claim) (regime : Regime) : Prop :=
  (exists check, selected check) /\
    forall check,
      selected check ->
        context.checkRelevantAt check run model result claim regime

/-- Every check in the selected nonempty family passes. -/
def SelectedChecksPassAt
    (context : ComputationalEvidenceContext
      Model Run Result Claim Check Regime)
    (selected : Check -> Prop) (run : Run) (model : Model)
    (result : Result) (claim : Claim) (regime : Regime) : Prop :=
  context.SelectedCheckFamilyAt
      selected run model result claim regime /\
    forall check,
      selected check ->
        context.checkPassedAt check run model result claim regime

/-- Every check declared relevant to this result and claim passes. -/
def EveryRelevantCheckPassesAt
    (context : ComputationalEvidenceContext
      Model Run Result Claim Check Regime)
    (run : Run) (model : Model) (result : Result)
    (claim : Claim) (regime : Regime) : Prop :=
  forall check,
    context.checkRelevantAt check run model result claim regime ->
      context.checkPassedAt check run model result claim regime

/-- The selected family contains every check declared relevant. -/
def SelectionCoversEveryRelevantCheckAt
    (context : ComputationalEvidenceContext
      Model Run Result Claim Check Regime)
    (selected : Check -> Prop) (run : Run) (model : Model)
    (result : Result) (claim : Claim) (regime : Regime) : Prop :=
  forall check,
    context.checkRelevantAt check run model result claim regime ->
      selected check

/--
A model-scoped run was executed, produced the selected result, passed a
nonempty selected validation family, and supports the selected claim.
-/
def ScopedComputationalEvidenceAt
    (context : ComputationalEvidenceContext
      Model Run Result Claim Check Regime)
    (selected : Check -> Prop) (run : Run) (model : Model)
    (result : Result) (claim : Claim) (regime : Regime) : Prop :=
  context.modelScopedAt model regime /\
    context.runRepresentsModelAt run model regime /\
      context.runExecutedAt run model regime /\
        context.resultProducedAt result run model regime /\
          context.SelectedChecksPassAt
              selected run model result claim regime /\
            context.resultSupportsClaimAt
              result claim run model regime

/-- Scoped computational evidence with a relevant check still unpassed. -/
def OpenScopedComputationalEvidenceAt
    (context : ComputationalEvidenceContext
      Model Run Result Claim Check Regime)
    (selected : Check -> Prop) (run : Run) (model : Model)
    (result : Result) (claim : Claim) (regime : Regime) : Prop :=
  context.ScopedComputationalEvidenceAt
      selected run model result claim regime /\
    exists check,
      context.checkRelevantAt check run model result claim regime /\
        Not (context.checkPassedAt
          check run model result claim regime)

/-- Scoped support whose validation covers every relevant check. -/
def ExhaustivelyValidatedComputationalEvidenceAt
    (context : ComputationalEvidenceContext
      Model Run Result Claim Check Regime)
    (selected : Check -> Prop) (run : Run) (model : Model)
    (result : Result) (claim : Claim) (regime : Regime) : Prop :=
  context.ScopedComputationalEvidenceAt
      selected run model result claim regime /\
    context.EveryRelevantCheckPassesAt
      run model result claim regime

theorem selected_checks_with_coverage_yield_every_relevant_check
    (context : ComputationalEvidenceContext
      Model Run Result Claim Check Regime)
    (selected : Check -> Prop) (run : Run) (model : Model)
    (result : Result) (claim : Claim) (regime : Regime)
    (checks : context.SelectedChecksPassAt
      selected run model result claim regime)
    (coverage : context.SelectionCoversEveryRelevantCheckAt
      selected run model result claim regime) :
    context.EveryRelevantCheckPassesAt
      run model result claim regime := by
  intro check relevant
  exact checks.2 check (coverage check relevant)

theorem scoped_inputs_yield_computational_evidence
    (context : ComputationalEvidenceContext
      Model Run Result Claim Check Regime)
    (selected : Check -> Prop) (run : Run) (model : Model)
    (result : Result) (claim : Claim) (regime : Regime)
    (modelScope : context.modelScopedAt model regime)
    (represents : context.runRepresentsModelAt run model regime)
    (executed : context.runExecutedAt run model regime)
    (produced : context.resultProducedAt result run model regime)
    (checks : context.SelectedChecksPassAt
      selected run model result claim regime)
    (supports : context.resultSupportsClaimAt
      result claim run model regime) :
    context.ScopedComputationalEvidenceAt
      selected run model result claim regime :=
  ⟨modelScope, represents, executed, produced, checks, supports⟩

theorem open_scoped_evidence_is_not_exhaustively_validated
    (context : ComputationalEvidenceContext
      Model Run Result Claim Check Regime)
    (selected : Check -> Prop) (run : Run) (model : Model)
    (result : Result) (claim : Claim) (regime : Regime)
    (openEvidence : context.OpenScopedComputationalEvidenceAt
      selected run model result claim regime) :
    Not (context.ExhaustivelyValidatedComputationalEvidenceAt
      selected run model result claim regime) := by
  intro exhaustive
  obtain ⟨check, relevant, notPassed⟩ := openEvidence.2
  exact notPassed (exhaustive.2 check relevant)

end ComputationalEvidenceContext

namespace MathematicalCertificationContext

variable
  {Model : Type uModel} {Run : Type uRun} {Result : Type uResult}
  {Claim : Type uClaim} {Check : Type uCheck} {Regime : Type uRegime}

/-- Mathematical proof is an additional relation, not a validation synonym. -/
def MathematicallyCertifiedComputationalClaimAt
    (context : MathematicalCertificationContext
      Model Run Result Claim Check Regime)
    (selected : Check -> Prop) (run : Run) (model : Model)
    (result : Result) (claim : Claim) (regime : Regime) : Prop :=
  context.evidence.ScopedComputationalEvidenceAt
      selected run model result claim regime /\
    context.claimMathematicallyProvenAt claim model regime

theorem scoped_evidence_with_proof_is_mathematically_certified
    (context : MathematicalCertificationContext
      Model Run Result Claim Check Regime)
    (selected : Check -> Prop) (run : Run) (model : Model)
    (result : Result) (claim : Claim) (regime : Regime)
    (evidence : context.evidence.ScopedComputationalEvidenceAt
      selected run model result claim regime)
    (proof : context.claimMathematicallyProvenAt claim model regime) :
    context.MathematicallyCertifiedComputationalClaimAt
      selected run model result claim regime :=
  ⟨evidence, proof⟩

end MathematicalCertificationContext

namespace ComputationalEvidenceContext

namespace Countermodels

inductive TestCheck where
  | selected
  | unexamined
  | control
deriving DecidableEq

inductive TestRegime where
  | local
  | control
deriving DecidableEq

inductive TestModel where
  | selected
  | control
deriving DecidableEq

inductive TestRun where
  | selected
  | control
deriving DecidableEq

inductive TestResult where
  | selected
  | control
deriving DecidableEq

inductive TestClaim where
  | selected
  | control
deriving DecidableEq

def selectiveEvidence :
    ComputationalEvidenceContext
      TestModel TestRun TestResult TestClaim TestCheck TestRegime where
  modelScopedAt
    | .selected, .local => True
    | .control, .control => True
    | _, _ => False
  runRepresentsModelAt
    | .selected, .selected, .local => True
    | .control, .control, .control => True
    | _, _, _ => False
  runExecutedAt
    | .selected, .selected, .local => True
    | .control, .control, .control => True
    | _, _, _ => False
  resultProducedAt
    | .selected, .selected, .selected, .local => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  checkRelevantAt
    | .selected, .selected, .selected, .selected, .selected, .local => True
    | .unexamined, .selected, .selected, .selected, .selected, .local => True
    | .control, .control, .control, .control, .control, .control => True
    | _, _, _, _, _, _ => False
  checkPassedAt
    | .selected, .selected, .selected, .selected, .selected, .local => True
    | .control, .control, .control, .control, .control, .control => True
    | _, _, _, _, _, _ => False
  resultSupportsClaimAt
    | .selected, .selected, .selected, .selected, .local => True
    | .control, .control, .control, .control, .control => True
    | _, _, _, _, _ => False

def selectiveCertification :
    MathematicalCertificationContext
      TestModel TestRun TestResult TestClaim TestCheck TestRegime where
  evidence := selectiveEvidence
  claimMathematicallyProvenAt
    | .control, .control, .control => True
    | _, _, _ => False

def selectedCheck (check : TestCheck) : Prop :=
  check = .selected

theorem selected_checks_pass :
    selectiveEvidence.SelectedChecksPassAt
      selectedCheck .selected .selected .selected .selected .local := by
  constructor
  · constructor
    · exact ⟨.selected, rfl⟩
    · intro _check _selected
      subst _check
      trivial
  · intro check selected
    subst check
    exact trivial

theorem scoped_evidence_is_realized :
    selectiveEvidence.ScopedComputationalEvidenceAt
      selectedCheck .selected .selected .selected .selected .local :=
  ⟨trivial, trivial, trivial, trivial, selected_checks_pass, trivial⟩

theorem open_scoped_evidence_is_realized :
    selectiveEvidence.OpenScopedComputationalEvidenceAt
      selectedCheck .selected .selected .selected .selected .local := by
  refine ⟨scoped_evidence_is_realized, .unexamined, trivial, ?_⟩
  intro passed
  exact passed

theorem selected_validation_does_not_cover_every_relevant_check :
    selectiveEvidence.SelectedChecksPassAt
        selectedCheck .selected .selected .selected .selected .local /\
      Not (selectiveEvidence.EveryRelevantCheckPassesAt
        .selected .selected .selected .selected .local) := by
  refine ⟨selected_checks_pass, ?_⟩
  intro everyCheck
  have passed := everyCheck .unexamined trivial
  exact passed

theorem scoped_computational_evidence_does_not_supply_mathematical_proof :
    selectiveCertification.evidence.ScopedComputationalEvidenceAt
        selectedCheck .selected .selected .selected .selected .local /\
      Not (selectiveCertification.MathematicallyCertifiedComputationalClaimAt
        selectedCheck .selected .selected .selected .selected .local) := by
  refine ⟨scoped_evidence_is_realized, ?_⟩
  intro certified
  exact certified.2

def exhaustiveEvidence :
    ComputationalEvidenceContext
      TestModel TestRun TestResult TestClaim TestCheck TestRegime where
  modelScopedAt
    | .selected, .local => True
    | .control, .control => True
    | _, _ => False
  runRepresentsModelAt
    | .selected, .selected, .local => True
    | .control, .control, .control => True
    | _, _, _ => False
  runExecutedAt
    | .selected, .selected, .local => True
    | .control, .control, .control => True
    | _, _, _ => False
  resultProducedAt
    | .selected, .selected, .selected, .local => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  checkRelevantAt
    | .selected, .selected, .selected, .selected, .selected, .local => True
    | .unexamined, .selected, .selected, .selected, .selected, .local => True
    | .control, .control, .control, .control, .control, .control => True
    | _, _, _, _, _, _ => False
  checkPassedAt
    | .selected, .selected, .selected, .selected, .selected, .local => True
    | .unexamined, .selected, .selected, .selected, .selected, .local => True
    | .control, .control, .control, .control, .control, .control => True
    | _, _, _, _, _, _ => False
  resultSupportsClaimAt
    | .selected, .selected, .selected, .selected, .local => True
    | .control, .control, .control, .control, .control => True
    | _, _, _, _, _ => False

def exhaustiveWithoutProof :
    MathematicalCertificationContext
      TestModel TestRun TestResult TestClaim TestCheck TestRegime where
  evidence := exhaustiveEvidence
  claimMathematicallyProvenAt
    | .control, .control, .control => True
    | _, _, _ => False

theorem exhaustive_validation_does_not_supply_mathematical_proof :
    exhaustiveWithoutProof.evidence.ExhaustivelyValidatedComputationalEvidenceAt
        (fun check => check = .selected ∨ check = .unexamined)
          .selected .selected .selected .selected .local /\
      Not (exhaustiveWithoutProof.MathematicallyCertifiedComputationalClaimAt
        (fun check => check = .selected ∨ check = .unexamined)
          .selected .selected .selected .selected .local) := by
  have checks :
      exhaustiveWithoutProof.evidence.SelectedChecksPassAt
        (fun check => check = .selected ∨ check = .unexamined)
          .selected .selected .selected .selected .local := by
    refine ⟨⟨⟨.selected, Or.inl rfl⟩, ?_⟩, ?_⟩
    · intro check selected
      rcases selected with selected | unexamined
      · subst check
        exact trivial
      · subst check
        exact trivial
    · intro check selected
      rcases selected with selected | unexamined
      · subst check
        exact trivial
      · subst check
        exact trivial
  have scopedEvidence :
      exhaustiveWithoutProof.evidence.ScopedComputationalEvidenceAt
        (fun check => check = .selected ∨ check = .unexamined)
          .selected .selected .selected .selected .local :=
    ⟨trivial, trivial, trivial, trivial, checks, trivial⟩
  refine ⟨⟨scopedEvidence, ?_⟩, ?_⟩
  · intro check relevant
    cases check <;> exact relevant
  intro certified
  exact certified.2

theorem computational_roles_distinguish_models_runs_results_checks_and_proof_controls :
    selectiveEvidence.modelScopedAt .selected .local /\
      ¬selectiveEvidence.modelScopedAt .selected .control /\
      selectiveEvidence.runRepresentsModelAt
        .selected .selected .local /\
      ¬selectiveEvidence.runRepresentsModelAt
        .control .selected .local /\
      selectiveEvidence.checkRelevantAt
        .unexamined .selected .selected .selected .selected .local /\
      ¬selectiveEvidence.checkPassedAt
        .unexamined .selected .selected .selected .selected .local /\
      selectiveEvidence.modelScopedAt .control .control /\
      selectiveEvidence.checkPassedAt
        .control .control .control .control .control .control /\
      selectiveCertification.claimMathematicallyProvenAt
        .control .control .control /\
      ¬selectiveCertification.claimMathematicallyProvenAt
        .selected .selected .local /\
      exhaustiveEvidence.checkPassedAt
        .unexamined .selected .selected .selected .selected .local := by
  simp [selectiveEvidence, selectiveCertification, exhaustiveEvidence]

end Countermodels

end ComputationalEvidenceContext

end PhysicsLogic.Paradigm.ComputationalEvidence
