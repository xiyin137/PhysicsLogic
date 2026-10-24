import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.Causality
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.Locality
import Mathlib.Tactic

/-!
# Deterministic Bipartite Local Responses

Bell 1964 and CHSH 1969 independently use deterministic response functions
whose left value depends only on the left setting and shared hidden state, and
whose right value depends only on the right setting and shared hidden state.
This module extracts exactly that repeated technical structure.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework.DeterministicLocalResponse

open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes

universe uSetting uHiddenState uOutcome uTheory uWorld uDerivation

structure LocalResponses
    (Setting : Type uSetting)
    (HiddenState : Type uHiddenState)
    (Outcome : Type uOutcome) where
  left : Setting → HiddenState → Outcome
  right : Setting → HiddenState → Outcome

structure BipartiteResponses
    (Setting : Type uSetting)
    (HiddenState : Type uHiddenState)
    (Outcome : Type uOutcome) where
  left : Setting → Setting → HiddenState → Outcome
  right : Setting → Setting → HiddenState → Outcome

/--
The selected response calculation contains only the unrestricted bipartite
responses and the proposed local response functions. It carries no proof of
factorization, theory use, or physical representation.
-/
structure DeterministicLocalResponseCalculationModel
    (Setting : Type uSetting)
    (HiddenState : Type uHiddenState)
    (Outcome : Type uOutcome) where
  bipartite : BipartiteResponses Setting HiddenState Outcome
  localResponses : LocalResponses Setting HiddenState Outcome

/--
Proof-free constraint selecting one exact deterministic-response calculation.
It stores no factorization, nontrivial-domain, support-screening, or
no-signalling proof.
-/
structure DeterministicLocalResponseConstraint
    (Setting : Type uSetting)
    (HiddenState : Type uHiddenState)
    (Outcome : Type uOutcome) where
  calculation :
    DeterministicLocalResponseCalculationModel
      Setting HiddenState Outcome

/--
The selected response constraint plus one typed paper-local derivation. The
proposition-valued source relation keeps Bell's complete-state local
functional form distinct from CHSH's locally carried shared-information
premise.
-/
structure DeterministicLocalResponseDerivationConstraint
    (Setting : Type uSetting)
    (HiddenState : Type uHiddenState)
    (Outcome : Type uOutcome)
    (Derivation : Type uDerivation) where
  responseConstraint :
    DeterministicLocalResponseConstraint Setting HiddenState Outcome
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The selected situated deterministic local-response phenomenon. It retains the
unrestricted and local response functions but no factorization or support
proof.
-/
structure DeterministicLocalResponsePhenomenon
    (Setting : Type uSetting)
    (HiddenState : Type uHiddenState)
    (Outcome : Type uOutcome) where
  bipartite : BipartiteResponses Setting HiddenState Outcome
  localResponses : LocalResponses Setting HiddenState Outcome

/-- The theory using the response calculation is distinct from the calculation. -/
structure DeterministicLocalResponseTheory
    (Theory : Type uTheory)
    (Setting : Type uSetting)
    (HiddenState : Type uHiddenState)
    (Outcome : Type uOutcome) where
  theory : Theory
  calculation :
    DeterministicLocalResponseCalculationModel
      Setting HiddenState Outcome

/-- The represented bipartite experiment is distinct from model and theory. -/
structure DeterministicLocalResponseWorld
    (World : Type uWorld)
    (Setting : Type uSetting)
    (HiddenState : Type uHiddenState)
    (Outcome : Type uOutcome) where
  world : World
  calculation :
    DeterministicLocalResponseCalculationModel
      Setting HiddenState Outcome

/--
Only the response-factorization claims independently shared by Bell 1964 and
CHSH 1969 transfer through the interpretation. Correlations, probability
distributions, detector assumptions, inequalities, and apparatus physics are
not constructors.
-/
inductive DeterministicLocalResponseClaim where
  | exactLocalFactorization
  | genericLocalityFactorization
  | totalJointSupport
  | noSignallingSupport
  | establishedDeterministicLocalResponse
  | rectangularJointSupport

/--
Paper-local meanings for a selected response calculation, the theory using it,
and the bipartite experiment it represents.
-/
structure DeterministicLocalResponseInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Setting : Type uSetting)
    (HiddenState : Type uHiddenState)
    (Outcome : Type uOutcome) where
  theoryUsesDeterministicLocalResponseModel :
    Theory →
      DeterministicLocalResponseCalculationModel
        Setting HiddenState Outcome →
      Prop
  deterministicLocalResponseModelRepresentsWorld :
    DeterministicLocalResponseCalculationModel
        Setting HiddenState Outcome →
      World → Prop
  theoryClaim :
    Theory →
      DeterministicLocalResponseCalculationModel
        Setting HiddenState Outcome →
      DeterministicLocalResponseClaim → Prop
  physicalClaim :
    World →
      DeterministicLocalResponseCalculationModel
        Setting HiddenState Outcome →
      DeterministicLocalResponseClaim → Prop

def deterministicLocalResponseCalculationModelAt
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (bipartite : BipartiteResponses Setting HiddenState Outcome)
    (localResponses : LocalResponses Setting HiddenState Outcome) :
    DeterministicLocalResponseCalculationModel
      Setting HiddenState Outcome :=
  ⟨bipartite, localResponses⟩

/--
The pre-factorization content of a selected deterministic response model: the
unrestricted bipartite responses and proposed local response functions are
exactly the selected data. No factorization or established locality result is
included.
-/
def SelectedDeterministicLocalResponseModelAt
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (bipartite : BipartiteResponses Setting HiddenState Outcome)
    (localResponses : LocalResponses Setting HiddenState Outcome)
    (calculation :
      DeterministicLocalResponseCalculationModel
        Setting HiddenState Outcome) : Prop :=
  calculation =
    deterministicLocalResponseCalculationModelAt bipartite localResponses

/--
A physically nontrivial deterministic-response domain has an actual shared
hidden state and at least two distinguishable apparatus settings. Either
setting can also be used on the other wing; nontriviality requires one wing
to offer a genuine alternative choice.
-/
def NontrivialResponseDomain
    (Setting : Type uSetting)
    (HiddenState : Type uHiddenState) : Prop :=
  Nonempty HiddenState ∧
    ∃ leftSetting alternativeSetting : Setting,
      leftSetting ≠ alternativeSetting

/-- Exact selected response data together with its pre-factorization domain. -/
def SelectedDeterministicLocalResponseSetupAt
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (bipartite : BipartiteResponses Setting HiddenState Outcome)
    (localResponses : LocalResponses Setting HiddenState Outcome)
    (calculation :
      DeterministicLocalResponseCalculationModel
        Setting HiddenState Outcome) : Prop :=
  SelectedDeterministicLocalResponseModelAt
      bipartite localResponses calculation ∧
    NontrivialResponseDomain Setting HiddenState

def deterministicLocalResponseTheoryAt
    {Theory : Type uTheory}
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (theory : Theory)
    (calculation :
      DeterministicLocalResponseCalculationModel
        Setting HiddenState Outcome) :
    DeterministicLocalResponseTheory
      Theory Setting HiddenState Outcome :=
  ⟨theory, calculation⟩

def deterministicLocalResponseWorldAt
    {World : Type uWorld}
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (world : World)
    (calculation :
      DeterministicLocalResponseCalculationModel
        Setting HiddenState Outcome) :
    DeterministicLocalResponseWorld
      World Setting HiddenState Outcome :=
  ⟨world, calculation⟩

def Factorizes
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (bipartite : BipartiteResponses Setting HiddenState Outcome)
    (localResponses : LocalResponses Setting HiddenState Outcome) : Prop :=
  ∀ leftSetting rightSetting hiddenState,
    bipartite.left leftSetting rightSetting hiddenState =
        localResponses.left leftSetting hiddenState ∧
      bipartite.right leftSetting rightSetting hiddenState =
        localResponses.right rightSetting hiddenState

def responsePossibility
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (bipartite : BipartiteResponses Setting HiddenState Outcome) :
    PhysicsLogic.Paradigm.Locality.BipartiteResponse
      Setting Outcome HiddenState where
  possible leftSetting rightSetting hiddenState leftOutcome rightOutcome :=
    bipartite.left leftSetting rightSetting hiddenState = leftOutcome ∧
      bipartite.right leftSetting rightSetting hiddenState = rightOutcome

/--
Interpret one hidden-state value as common past information and the selected
apparatus settings as background conditions. The left and right conditional
supports are supplied by the exact local response functions. This is a
support relation, not a probability distribution.
-/
def supportScreeningContext
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (bipartite : BipartiteResponses Setting HiddenState Outcome)
    (localResponses : LocalResponses Setting HiddenState Outcome) :
    PhysicsLogic.Paradigm.Causality.SupportScreeningContext
      HiddenState Outcome Outcome (Setting × Setting) where
  conditionedJoint hiddenState leftOutcome rightOutcome settings :=
    bipartite.left settings.1 settings.2 hiddenState = leftOutcome ∧
      bipartite.right settings.1 settings.2 hiddenState = rightOutcome
  conditionedLeft hiddenState leftOutcome settings :=
    localResponses.left settings.1 hiddenState = leftOutcome
  conditionedRight hiddenState rightOutcome settings :=
    localResponses.right settings.2 hiddenState = rightOutcome

def FactorizationRouteApplicable
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (bipartite : BipartiteResponses Setting HiddenState Outcome)
    (localResponses : LocalResponses Setting HiddenState Outcome) : Prop :=
  Factorizes bipartite localResponses

/--
The weaker existential claim that some pair of local response functions
factorizes the selected bipartite responses.

Paper adapters should normally use `FactorizationRouteApplicable` so the exact
paper-local response pair remains visible in the established result.
-/
def AdmitsLocalFactorization
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (bipartite : BipartiteResponses Setting HiddenState Outcome) : Prop :=
  ∃ localResponses : LocalResponses Setting HiddenState Outcome,
    FactorizationRouteApplicable bipartite localResponses

/-- For deterministic functions, marginal possibility is a singleton.
This is the fixed-hidden-state locality of Bell (1964), p. 196, (1), and
CHSH (1969), p. 881, not no-signalling after averaging a hidden-state law. -/
theorem deterministic_support_no_signalling_iff_remote_setting_independence
    {Setting : Type uSetting} {HiddenState : Type uHiddenState} {Outcome : Type uOutcome}
    (bipartite : BipartiteResponses Setting HiddenState Outcome) (hidden : HiddenState) :
    (responsePossibility bipartite).NoSignallingAt hidden ↔
      (∀ left firstRight secondRight,
        bipartite.left left firstRight hidden = bipartite.left left secondRight hidden) ∧
      (∀ firstLeft secondLeft right,
        bipartite.right firstLeft right hidden = bipartite.right secondLeft right hidden) := by
  constructor
  · rintro ⟨leftLaw, rightLaw⟩
    constructor
    · intro left firstRight secondRight
      obtain ⟨_, same, _⟩ := (leftLaw left firstRight secondRight
        (bipartite.left left firstRight hidden)).mp
          ⟨bipartite.right left firstRight hidden, rfl, rfl⟩
      exact same.symm
    · intro firstLeft secondLeft right
      obtain ⟨_, _, same⟩ := (rightLaw firstLeft secondLeft right
        (bipartite.right firstLeft right hidden)).mp
          ⟨bipartite.left firstLeft right hidden, rfl, rfl⟩
      exact same.symm
  · rintro ⟨leftLaw, rightLaw⟩
    constructor
    · intro left firstRight secondRight outcome
      constructor
      · rintro ⟨_, same, _⟩
        exact ⟨bipartite.right left secondRight hidden,
          (leftLaw left firstRight secondRight).symm.trans same, rfl⟩
      · rintro ⟨_, same, _⟩
        exact ⟨bipartite.right left firstRight hidden,
          (leftLaw left firstRight secondRight).trans same, rfl⟩
    · intro firstLeft secondLeft right outcome
      constructor
      · rintro ⟨_, _, same⟩
        exact ⟨bipartite.left secondLeft right hidden, rfl,
          (rightLaw firstLeft secondLeft right).symm.trans same⟩
      · rintro ⟨_, _, same⟩
        exact ⟨bipartite.left firstLeft right hidden, rfl,
          (rightLaw firstLeft secondLeft right).trans same⟩

/-- The candidate local functions can be read directly from equal-setting
responses; no choice of an arbitrary reference setting is needed. This is a
law on the given functions, not a claim that the setting/hidden domain exists. -/
theorem admits_local_factorization_iff_remote_setting_independence
    {Setting : Type uSetting} {HiddenState : Type uHiddenState} {Outcome : Type uOutcome}
    (bipartite : BipartiteResponses Setting HiddenState Outcome) :
    AdmitsLocalFactorization bipartite ↔
      ∀ hidden,
        (∀ left firstRight secondRight,
          bipartite.left left firstRight hidden = bipartite.left left secondRight hidden) ∧
        (∀ firstLeft secondLeft right,
          bipartite.right firstLeft right hidden = bipartite.right secondLeft right hidden) := by
  constructor
  · rintro ⟨localResponses, factorizes⟩ hidden
    exact ⟨fun left firstRight secondRight =>
      (factorizes left firstRight hidden).1.trans (factorizes left secondRight hidden).1.symm,
      fun firstLeft secondLeft right =>
      (factorizes firstLeft right hidden).2.trans (factorizes secondLeft right hidden).2.symm⟩
  · intro independent
    refine ⟨⟨fun setting hidden => bipartite.left setting setting hidden,
      fun setting hidden => bipartite.right setting setting hidden⟩, ?_⟩
    intro left right hidden
    exact ⟨(independent hidden).1 left right left, (independent hidden).2 left right right⟩

theorem admits_local_factorization_iff_pointwise_no_signalling
    {Setting : Type uSetting} {HiddenState : Type uHiddenState} {Outcome : Type uOutcome}
    (bipartite : BipartiteResponses Setting HiddenState Outcome) :
    AdmitsLocalFactorization bipartite ↔
      ∀ hidden, (responsePossibility bipartite).NoSignallingAt hidden := by
  rw [admits_local_factorization_iff_remote_setting_independence]
  exact forall_congr' fun hidden =>
    (deterministic_support_no_signalling_iff_remote_setting_independence bipartite hidden).symm

def EstablishedDeterministicLocalResponse
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (bipartite : BipartiteResponses Setting HiddenState Outcome)
    (localResponses : LocalResponses Setting HiddenState Outcome) : Prop :=
  NontrivialResponseDomain Setting HiddenState ∧
    Factorizes bipartite localResponses ∧
      ∀ hiddenState,
        (responsePossibility bipartite).FactorizesAt hiddenState ∧
          (responsePossibility bipartite).TotalJointSupportAt hiddenState ∧
            (responsePossibility bipartite).NoSignallingAt hiddenState

namespace DeterministicLocalResponseCalculationModel

/-
Direct physical content of deterministic local factorization. The universal
factorization law is retained, but it must be exercised by one actual pair of
apparatus settings and one shared hidden-state value. A second distinct
setting keeps the locality and no-signalling statements from collapsing to a
one-setting tautology. At the selected witness the local functions
support-screen the outcomes, the deterministic response has total joint
support, and possibility-level no-signalling follows.
-/
def NonvacuousDeterministicLocalResponseAt
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (calculation :
      DeterministicLocalResponseCalculationModel
        Setting HiddenState Outcome) : Prop :=
  FactorizationRouteApplicable
      calculation.bipartite calculation.localResponses ∧
    ∃ leftSetting rightSetting alternativeSetting hiddenState,
      leftSetting ≠ alternativeSetting ∧
        (supportScreeningContext
            calculation.bipartite calculation.localResponses
          |>.SupportScreensOffAt
            hiddenState (leftSetting, rightSetting)) ∧
          (responsePossibility calculation.bipartite
            |>.TotalJointSupportAt hiddenState) ∧
            (responsePossibility calculation.bipartite
              |>.NoSignallingAt hiddenState)

/-- The proof-free response constraint selected by one calculation. -/
def selectedDeterministicLocalResponseConstraint
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (calculation :
      DeterministicLocalResponseCalculationModel
        Setting HiddenState Outcome) :
    DeterministicLocalResponseConstraint Setting HiddenState Outcome where
  calculation := calculation

/-- The selected response constraint with one paper-local derivation. -/
def selectedDeterministicLocalResponseDerivationConstraint
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (calculation :
      DeterministicLocalResponseCalculationModel
        Setting HiddenState Outcome)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    DeterministicLocalResponseDerivationConstraint
      Setting HiddenState Outcome Derivation where
  responseConstraint := calculation.selectedDeterministicLocalResponseConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The proof-free local-response phenomenon selected by one calculation. -/
def selectedDeterministicLocalResponsePhenomenon
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (calculation :
      DeterministicLocalResponseCalculationModel
        Setting HiddenState Outcome) :
    DeterministicLocalResponsePhenomenon Setting HiddenState Outcome where
  bipartite := calculation.bipartite
  localResponses := calculation.localResponses

end DeterministicLocalResponseCalculationModel

def DeterministicLocalResponseClaimHoldsAt
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (calculation :
      DeterministicLocalResponseCalculationModel
        Setting HiddenState Outcome)
    (claim : DeterministicLocalResponseClaim) : Prop :=
  match claim with
  | .exactLocalFactorization =>
      FactorizationRouteApplicable
        calculation.bipartite calculation.localResponses
  | .genericLocalityFactorization =>
      ∀ hiddenState,
        (responsePossibility calculation.bipartite).FactorizesAt hiddenState
  | .totalJointSupport =>
      ∀ hiddenState,
        (responsePossibility calculation.bipartite)
          |>.TotalJointSupportAt hiddenState
  | .noSignallingSupport =>
      ∀ hiddenState,
        (responsePossibility calculation.bipartite).NoSignallingAt hiddenState
  | .establishedDeterministicLocalResponse =>
      EstablishedDeterministicLocalResponse
        calculation.bipartite calculation.localResponses
  | .rectangularJointSupport =>
      ∀ hiddenState,
        (responsePossibility calculation.bipartite).RectangularAt hiddenState

/-!
The structural projection keeps the exact selected response calculation,
nontrivial response domain, and local-factorization route together. It
explains only the support-level deterministic local-response phenomenon:
factorization, one actual hidden-state/settings witness, support screening,
total support, and possibility-level no-signalling. It does not explain a
probability distribution, correlation inequality, or experimental verdict.
-/
def toStructuralExplanationContext
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (bipartite : BipartiteResponses Setting HiddenState Outcome)
    (localResponses : LocalResponses Setting HiddenState Outcome) :
    StructuralExplanationContext
      (DeterministicLocalResponseCalculationModel
        Setting HiddenState Outcome)
      (DeterministicLocalResponseConstraint Setting HiddenState Outcome)
      (DeterministicLocalResponsePhenomenon Setting HiddenState Outcome)
      Unit where
  satisfies := fun calculation constraint scope =>
    calculation =
        deterministicLocalResponseCalculationModelAt
          bipartite localResponses ∧
      constraint =
          calculation.selectedDeterministicLocalResponseConstraint ∧
        scope = () ∧
          SelectedDeterministicLocalResponseSetupAt
            bipartite localResponses calculation ∧
            FactorizationRouteApplicable bipartite localResponses
  phenomenonObtains := fun calculation phenomenon scope =>
    calculation =
        deterministicLocalResponseCalculationModelAt
          bipartite localResponses ∧
      phenomenon =
          calculation.selectedDeterministicLocalResponsePhenomenon ∧
        scope = () ∧
          calculation.NonvacuousDeterministicLocalResponseAt

/-- Ordinary structural explanation of one selected local-response route. -/
def DirectStructuralDeterministicLocalResponseExplanationAt
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (bipartite : BipartiteResponses Setting HiddenState Outcome)
    (localResponses : LocalResponses Setting HiddenState Outcome) :
    Prop :=
  let calculation :=
    deterministicLocalResponseCalculationModelAt bipartite localResponses
  (toStructuralExplanationContext bipartite localResponses)
    |>.StructurallyExplains calculation
      calculation.selectedDeterministicLocalResponsePhenomenon ()

def toSourceStructuralExplanationContext
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (bipartite : BipartiteResponses Setting HiddenState Outcome)
    (localResponses : LocalResponses Setting HiddenState Outcome)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (DeterministicLocalResponseCalculationModel
        Setting HiddenState Outcome)
      (DeterministicLocalResponseDerivationConstraint
        Setting HiddenState Outcome Derivation)
      (DeterministicLocalResponsePhenomenon Setting HiddenState Outcome)
      Unit where
  satisfies := fun calculation constraint scope =>
    calculation =
        deterministicLocalResponseCalculationModelAt
          bipartite localResponses ∧
      constraint =
          calculation.selectedDeterministicLocalResponseDerivationConstraint
            sourceDerivation derivationObtains ∧
        scope = () ∧
          derivationObtains sourceDerivation ∧
            ((toStructuralExplanationContext bipartite localResponses)
              |>.satisfies calculation
                calculation.selectedDeterministicLocalResponseConstraint
                  scope)
  phenomenonObtains :=
    (toStructuralExplanationContext bipartite localResponses)
      |>.phenomenonObtains

/-- Source-sensitive structural explanation of one selected response route. -/
def DirectSourceStructuralDeterministicLocalResponseExplanationAt
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (bipartite : BipartiteResponses Setting HiddenState Outcome)
    (localResponses : LocalResponses Setting HiddenState Outcome)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    Prop :=
  let calculation :=
    deterministicLocalResponseCalculationModelAt bipartite localResponses
  (toSourceStructuralExplanationContext
      bipartite localResponses sourceDerivation derivationObtains)
    |>.StructurallyExplains calculation
      calculation.selectedDeterministicLocalResponsePhenomenon ()

def toTheoryModelContext
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      DeterministicLocalResponseInterpretation
        Theory World Setting HiddenState Outcome)
    (bipartite : BipartiteResponses Setting HiddenState Outcome)
    (localResponses : LocalResponses Setting HiddenState Outcome) :
    TheoryModelContext
      (DeterministicLocalResponseWorld
        World Setting HiddenState Outcome)
      (DeterministicLocalResponseTheory
        Theory Setting HiddenState Outcome)
      (DeterministicLocalResponseCalculationModel
        Setting HiddenState Outcome)
      DeterministicLocalResponseClaim
      Unit where
  modelOf calculation theory :=
    SelectedDeterministicLocalResponseSetupAt
        bipartite localResponses calculation ∧
      theory.calculation = calculation ∧
        interpretation.theoryUsesDeterministicLocalResponseModel
          theory.theory calculation
  represents calculation world _scope :=
    SelectedDeterministicLocalResponseSetupAt
        bipartite localResponses calculation ∧
      world.calculation = calculation ∧
        interpretation.deterministicLocalResponseModelRepresentsWorld
          calculation world.world
  modelEntails calculation claim _scope :=
    SelectedDeterministicLocalResponseModelAt
        bipartite localResponses calculation ∧
      DeterministicLocalResponseClaimHoldsAt calculation claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesDeterministicLocalResponseModel
        theory.theory theory.calculation ∧
      interpretation.theoryClaim
        theory.theory theory.calculation claim
  trueIn world claim _scope :=
    interpretation.deterministicLocalResponseModelRepresentsWorld
        world.calculation world.world ∧
      interpretation.physicalClaim
        world.world world.calculation claim

def TheoryModelGroundingAt
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      DeterministicLocalResponseInterpretation
        Theory World Setting HiddenState Outcome)
    (theory : Theory)
    (world : World)
    (bipartite : BipartiteResponses Setting HiddenState Outcome)
    (localResponses : LocalResponses Setting HiddenState Outcome) : Prop :=
  let calculation :=
    deterministicLocalResponseCalculationModelAt
      bipartite localResponses
  (toTheoryModelContext interpretation bipartite localResponses
    |>.ModelConclusionsTransferToTheory
      calculation
      (deterministicLocalResponseTheoryAt theory calculation)
      ()) ∧
    (toTheoryModelContext interpretation bipartite localResponses
    |>.ModelConclusionsAreWorldSound
      calculation
      (deterministicLocalResponseWorldAt world calculation)
      ())

def TheoryModelGroundedDeterministicLocalResponseAt
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      DeterministicLocalResponseInterpretation
        Theory World Setting HiddenState Outcome)
    (theory : Theory)
    (world : World)
    (bipartite : BipartiteResponses Setting HiddenState Outcome)
    (localResponses : LocalResponses Setting HiddenState Outcome) : Prop :=
  EstablishedDeterministicLocalResponse bipartite localResponses ∧
    TheoryModelGroundingAt
      interpretation theory world bipartite localResponses

theorem factorization_realizes_generic_locality
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (bipartite : BipartiteResponses Setting HiddenState Outcome)
    (localResponses : LocalResponses Setting HiddenState Outcome)
    (factorizes : Factorizes bipartite localResponses)
    (hiddenState : HiddenState) :
    (responsePossibility bipartite).FactorizesAt hiddenState := by
  refine
    ⟨fun setting outcome =>
        localResponses.left setting hiddenState = outcome,
      fun setting outcome =>
        localResponses.right setting hiddenState = outcome,
      ?_⟩
  intro leftSetting rightSetting leftOutcome rightOutcome
  rcases factorizes leftSetting rightSetting hiddenState with
    ⟨leftLocal, rightLocal⟩
  simp only [responsePossibility]
  constructor
  · intro response
    exact
      ⟨leftLocal.symm.trans response.1,
        rightLocal.symm.trans response.2⟩
  · intro localData
    exact
      ⟨leftLocal.trans localData.1,
        rightLocal.trans localData.2⟩

/--
Exact local response factorization makes the selected hidden-state value
support-screen the two outcomes at fixed apparatus settings.
-/
theorem factorization_realizes_support_screening
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (bipartite : BipartiteResponses Setting HiddenState Outcome)
    (localResponses : LocalResponses Setting HiddenState Outcome)
    (factorizes : Factorizes bipartite localResponses)
    (hiddenState : HiddenState)
    (leftSetting rightSetting : Setting) :
    (supportScreeningContext bipartite localResponses
      |>.SupportScreensOffAt
        hiddenState (leftSetting, rightSetting)) := by
  intro leftOutcome rightOutcome
  rcases factorizes leftSetting rightSetting hiddenState with
    ⟨leftLocal, rightLocal⟩
  change
    (bipartite.left leftSetting rightSetting hiddenState = leftOutcome ∧
        bipartite.right leftSetting rightSetting hiddenState = rightOutcome) ↔
      (localResponses.left leftSetting hiddenState = leftOutcome ∧
        localResponses.right rightSetting hiddenState = rightOutcome)
  constructor
  · intro response
    exact
      ⟨leftLocal.symm.trans response.1,
        rightLocal.symm.trans response.2⟩
  · intro localData
    exact
      ⟨leftLocal.trans localData.1,
        rightLocal.trans localData.2⟩

/--
Supplying an actual hidden-state value turns the pointwise screening law into
a nonvacuous common-cause support-screening claim.
-/
theorem factorization_realizes_common_cause_support_screening
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (bipartite : BipartiteResponses Setting HiddenState Outcome)
    (localResponses : LocalResponses Setting HiddenState Outcome)
    (factorizes : Factorizes bipartite localResponses)
    (hiddenState : HiddenState)
    (leftSetting rightSetting : Setting) :
    (supportScreeningContext bipartite localResponses
      |>.HasSupportScreenedCommonCauseAt
        (leftSetting, rightSetting)) :=
  ⟨hiddenState,
    factorization_realizes_support_screening
      bipartite localResponses factorizes hiddenState
        leftSetting rightSetting⟩

theorem factorization_makes_route_applicable
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (bipartite : BipartiteResponses Setting HiddenState Outcome)
    (localResponses : LocalResponses Setting HiddenState Outcome)
    (factorizes : Factorizes bipartite localResponses) :
    FactorizationRouteApplicable bipartite localResponses :=
  factorizes

theorem applicable_route_establishes_deterministic_local_response
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (bipartite : BipartiteResponses Setting HiddenState Outcome)
    (localResponses : LocalResponses Setting HiddenState Outcome)
    (setup : NontrivialResponseDomain Setting HiddenState)
    (applicable :
      FactorizationRouteApplicable bipartite localResponses) :
    EstablishedDeterministicLocalResponse
      bipartite localResponses := by
  refine ⟨setup, applicable, ?_⟩
  intro hiddenState
  have generic :=
    factorization_realizes_generic_locality
      bipartite localResponses applicable hiddenState
  have total :
      (responsePossibility bipartite).TotalJointSupportAt hiddenState := by
    intro leftSetting rightSetting
    exact
      ⟨bipartite.left leftSetting rightSetting hiddenState,
        bipartite.right leftSetting rightSetting hiddenState,
        rfl, rfl⟩
  exact
    ⟨generic, total,
      PhysicsLogic.Paradigm.Locality.factorization_and_total_support_imply_no_signalling
        (responsePossibility bipartite) hiddenState generic total⟩

/--
Exact selected setup and local factorization structurally explain the direct
support-level response phenomenon without consuming an established wrapper.
-/
theorem
    factorization_and_domain_realize_structural_deterministic_local_response_explanation
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (bipartite : BipartiteResponses Setting HiddenState Outcome)
    (localResponses : LocalResponses Setting HiddenState Outcome)
    (domain : NontrivialResponseDomain Setting HiddenState)
    (factorizes :
      FactorizationRouteApplicable bipartite localResponses) :
    DirectStructuralDeterministicLocalResponseExplanationAt
      bipartite localResponses := by
  let calculation :=
    deterministicLocalResponseCalculationModelAt bipartite localResponses
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (toStructuralExplanationContext bipartite localResponses)
    calculation calculation.selectedDeterministicLocalResponseConstraint
      calculation.selectedDeterministicLocalResponsePhenomenon ()
  · exact ⟨rfl, rfl, rfl, ⟨rfl, domain⟩, factorizes⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _constraint, _scope, selectedSetup, candidateFactorizes⟩
    rcases selectedSetup.2 with
      ⟨⟨hiddenState⟩, leftSetting, alternativeSetting, distinctSettings⟩
    have generic :=
      factorization_realizes_generic_locality
        bipartite localResponses candidateFactorizes hiddenState
    have total :
        (responsePossibility bipartite).TotalJointSupportAt hiddenState := by
      intro selectedLeftSetting selectedRightSetting
      exact
        ⟨bipartite.left selectedLeftSetting selectedRightSetting hiddenState,
          bipartite.right selectedLeftSetting selectedRightSetting hiddenState,
          rfl, rfl⟩
    have noSignalling :=
      PhysicsLogic.Paradigm.Locality.factorization_and_total_support_imply_no_signalling
        (responsePossibility bipartite) hiddenState generic total
    exact
      ⟨rfl, rfl, rfl, candidateFactorizes, leftSetting, leftSetting,
        alternativeSetting, hiddenState, distinctSettings,
        factorization_realizes_support_screening
          bipartite localResponses candidateFactorizes hiddenState
            leftSetting leftSetting,
        total, noSignalling⟩

/--
A realized typed paper derivation and raw factorization route yield the
source-sensitive explanation without consuming an established endpoint.
-/
theorem
    source_derivation_factorization_and_domain_realize_source_structural_deterministic_local_response_explanation
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (bipartite : BipartiteResponses Setting HiddenState Outcome)
    (localResponses : LocalResponses Setting HiddenState Outcome)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (domain : NontrivialResponseDomain Setting HiddenState)
    (factorizes :
      FactorizationRouteApplicable bipartite localResponses) :
    DirectSourceStructuralDeterministicLocalResponseExplanationAt
      bipartite localResponses sourceDerivation derivationObtains := by
  let calculation :=
    deterministicLocalResponseCalculationModelAt bipartite localResponses
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (toSourceStructuralExplanationContext
      bipartite localResponses sourceDerivation derivationObtains)
    calculation
      (calculation.selectedDeterministicLocalResponseDerivationConstraint
        sourceDerivation derivationObtains)
      calculation.selectedDeterministicLocalResponsePhenomenon ()
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, ⟨rfl, domain⟩, factorizes⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceScope, _sourceRealized,
        _sameCandidate, _ordinaryConstraint, _ordinaryScope, selectedSetup,
          candidateFactorizes⟩
    rcases selectedSetup.2 with
      ⟨⟨hiddenState⟩, leftSetting, alternativeSetting, distinctSettings⟩
    have generic :=
      factorization_realizes_generic_locality
        bipartite localResponses candidateFactorizes hiddenState
    have total :
        (responsePossibility bipartite).TotalJointSupportAt hiddenState := by
      intro selectedLeftSetting selectedRightSetting
      exact
        ⟨bipartite.left selectedLeftSetting selectedRightSetting hiddenState,
          bipartite.right selectedLeftSetting selectedRightSetting hiddenState,
          rfl, rfl⟩
    have noSignalling :=
      PhysicsLogic.Paradigm.Locality.factorization_and_total_support_imply_no_signalling
        (responsePossibility bipartite) hiddenState generic total
    exact
      ⟨rfl, rfl, rfl, candidateFactorizes, leftSetting, leftSetting,
        alternativeSetting, hiddenState, distinctSettings,
        factorization_realizes_support_screening
          bipartite localResponses candidateFactorizes hiddenState
            leftSetting leftSetting,
        total, noSignalling⟩

/-- Source-sensitive response explanation exposes its paper derivation. -/
theorem
    source_structural_deterministic_local_response_explanation_exposes_derivation
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    {bipartite : BipartiteResponses Setting HiddenState Outcome}
    {localResponses : LocalResponses Setting HiddenState Outcome}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      DirectSourceStructuralDeterministicLocalResponseExplanationAt
        bipartite localResponses sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary response explanation. -/
theorem
    source_structural_deterministic_local_response_explanation_entails_ordinary_explanation
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    {bipartite : BipartiteResponses Setting HiddenState Outcome}
    {localResponses : LocalResponses Setting HiddenState Outcome}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      DirectSourceStructuralDeterministicLocalResponseExplanationAt
        bipartite localResponses sourceDerivation derivationObtains) :
    DirectStructuralDeterministicLocalResponseExplanationAt
      bipartite localResponses := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have ordinarySatisfies := satisfies.2.2.2.2
  rcases ordinarySatisfies with
    ⟨_sameCandidate, _ordinaryConstraint, _ordinaryScope, selectedSetup,
      factorizes⟩
  exact
    factorization_and_domain_realize_structural_deterministic_local_response_explanation
      bipartite localResponses selectedSetup.2 factorizes

/-- Structural response explanation entails the direct nonvacuous endpoint. -/
theorem
    structural_deterministic_local_response_explanation_entails_nonvacuous_response
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    {bipartite : BipartiteResponses Setting HiddenState Outcome}
    {localResponses : LocalResponses Setting HiddenState Outcome}
    (explanation :
      DirectStructuralDeterministicLocalResponseExplanationAt
        bipartite localResponses) :
    (deterministicLocalResponseCalculationModelAt
      bipartite localResponses).NonvacuousDeterministicLocalResponseAt := by
  let calculation :=
    deterministicLocalResponseCalculationModelAt bipartite localResponses
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (toStructuralExplanationContext bipartite localResponses)
      calculation calculation.selectedDeterministicLocalResponsePhenomenon
        () explanation
  exact obtains.2.2.2

theorem established_response_iff_nontrivial_domain_and_outputs
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    {bipartite : BipartiteResponses Setting HiddenState Outcome}
    {localResponses : LocalResponses Setting HiddenState Outcome} :
    EstablishedDeterministicLocalResponse bipartite localResponses ↔
      NontrivialResponseDomain Setting HiddenState ∧
        Factorizes bipartite localResponses ∧
          ∀ hiddenState,
            (responsePossibility bipartite).FactorizesAt hiddenState ∧
              (responsePossibility bipartite).TotalJointSupportAt hiddenState ∧
                (responsePossibility bipartite).NoSignallingAt hiddenState := by
  rfl

theorem established_response_reconstructs_complete_route
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    {bipartite : BipartiteResponses Setting HiddenState Outcome}
    {localResponses : LocalResponses Setting HiddenState Outcome}
    (established :
      EstablishedDeterministicLocalResponse bipartite localResponses) :
    FactorizationRouteApplicable bipartite localResponses :=
  established.2.1

theorem established_response_exposes_complete_route
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (bipartite : BipartiteResponses Setting HiddenState Outcome)
    (localResponses : LocalResponses Setting HiddenState Outcome)
    (established :
      EstablishedDeterministicLocalResponse
        bipartite localResponses) :
    FactorizationRouteApplicable bipartite localResponses :=
  established_response_reconstructs_complete_route established

theorem established_response_exposes_local_factorization
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (bipartite : BipartiteResponses Setting HiddenState Outcome)
    (localResponses : LocalResponses Setting HiddenState Outcome)
    (established :
      EstablishedDeterministicLocalResponse
        bipartite localResponses) :
    Factorizes bipartite localResponses :=
  established.2.1

theorem established_response_exposes_generic_factorization
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (bipartite : BipartiteResponses Setting HiddenState Outcome)
    (localResponses : LocalResponses Setting HiddenState Outcome)
    (established :
      EstablishedDeterministicLocalResponse
        bipartite localResponses)
    (hiddenState : HiddenState) :
    (responsePossibility bipartite).FactorizesAt hiddenState :=
  (established.2.2 hiddenState).1

theorem established_response_exposes_common_cause_support_screening
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (bipartite : BipartiteResponses Setting HiddenState Outcome)
    (localResponses : LocalResponses Setting HiddenState Outcome)
    (established :
      EstablishedDeterministicLocalResponse
        bipartite localResponses)
    (hiddenState : HiddenState)
    (leftSetting rightSetting : Setting) :
    (supportScreeningContext bipartite localResponses
      |>.HasSupportScreenedCommonCauseAt
        (leftSetting, rightSetting)) :=
  factorization_realizes_common_cause_support_screening
    bipartite localResponses established.2.1 hiddenState
      leftSetting rightSetting

/-- Total deterministic response functions supply one joint outcome everywhere. -/
theorem deterministic_response_possibility_has_total_joint_support
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (bipartite : BipartiteResponses Setting HiddenState Outcome)
    (hiddenState : HiddenState) :
    (responsePossibility bipartite).TotalJointSupportAt hiddenState := by
  intro leftSetting rightSetting
  exact
    ⟨bipartite.left leftSetting rightSetting hiddenState,
      bipartite.right leftSetting rightSetting hiddenState,
      rfl, rfl⟩

theorem established_response_has_total_joint_support
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (bipartite : BipartiteResponses Setting HiddenState Outcome)
    (localResponses : LocalResponses Setting HiddenState Outcome)
    (established :
      EstablishedDeterministicLocalResponse
        bipartite localResponses)
    (hiddenState : HiddenState) :
    (responsePossibility bipartite).TotalJointSupportAt hiddenState :=
  (established.2.2 hiddenState).2.1

/--
Bell-local deterministic responses are no-signalling at the level of possible
outcomes. This consequence uses both local factorization and the total support
supplied by the deterministic response functions.
-/
theorem established_response_has_no_signalling_support
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (bipartite : BipartiteResponses Setting HiddenState Outcome)
    (localResponses : LocalResponses Setting HiddenState Outcome)
    (established :
      EstablishedDeterministicLocalResponse
        bipartite localResponses)
    (hiddenState : HiddenState) :
    (responsePossibility bipartite).NoSignallingAt hiddenState :=
  (established.2.2 hiddenState).2.2

theorem established_response_exhibits_nonvacuous_local_factorization
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (bipartite : BipartiteResponses Setting HiddenState Outcome)
    (localResponses : LocalResponses Setting HiddenState Outcome)
    (established :
      EstablishedDeterministicLocalResponse
        bipartite localResponses) :
    (deterministicLocalResponseCalculationModelAt
      bipartite localResponses).NonvacuousDeterministicLocalResponseAt := by
  rcases established.1 with
    ⟨⟨hiddenState⟩, leftSetting, alternativeSetting, distinctSettings⟩
  refine
    ⟨established.2.1, leftSetting, leftSetting, alternativeSetting,
      hiddenState, distinctSettings, ?_, ?_, ?_⟩
  · exact
      factorization_realizes_support_screening
        bipartite localResponses established.2.1 hiddenState
          leftSetting leftSetting
  · exact
      (established.2.2 hiddenState).2.1
  · exact
      (established.2.2 hiddenState).2.2

/-- Realize the direct endpoint at paper-selected settings and hidden state. -/
theorem established_response_with_witnesses_exhibits_nonvacuous_local_factorization
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (bipartite : BipartiteResponses Setting HiddenState Outcome)
    (localResponses : LocalResponses Setting HiddenState Outcome)
    (established :
      EstablishedDeterministicLocalResponse bipartite localResponses)
    (leftSetting rightSetting alternativeSetting : Setting)
    (distinctSettings : leftSetting ≠ alternativeSetting)
    (hiddenState : HiddenState) :
    (deterministicLocalResponseCalculationModelAt
      bipartite localResponses).NonvacuousDeterministicLocalResponseAt :=
  ⟨established.2.1, leftSetting, rightSetting, alternativeSetting,
    hiddenState, distinctSettings,
    factorization_realizes_support_screening
      bipartite localResponses established.2.1 hiddenState
        leftSetting rightSetting,
    (established.2.2 hiddenState).2.1,
    (established.2.2 hiddenState).2.2⟩

/--
The direct endpoint contains a genuine alternative apparatus setting. This is
the part absent from both empty and singleton setting spaces.
-/
theorem nonvacuous_response_exposes_alternative_setting
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    {calculation :
      DeterministicLocalResponseCalculationModel
        Setting HiddenState Outcome}
    (nonvacuous :
      calculation.NonvacuousDeterministicLocalResponseAt) :
    ∃ firstSetting secondSetting : Setting,
      firstSetting ≠ secondSetting := by
  rcases nonvacuous.2 with
    ⟨leftSetting, _rightSetting, alternativeSetting, _hiddenState,
      distinctSettings, _screening, _total, _noSignalling⟩
  exact ⟨leftSetting, alternativeSetting, distinctSettings⟩

/--
Every deterministic response relation has singleton support at fixed settings,
so its support is rectangular even when the response functions depend on the
distant setting. Rectangularity is therefore not a diagnostic for Bell-local
factorization in this deterministic setting.
-/
theorem deterministic_response_possibility_is_rectangular
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (bipartite : BipartiteResponses Setting HiddenState Outcome)
    (hiddenState : HiddenState) :
    (responsePossibility bipartite).RectangularAt hiddenState := by
  intro leftSetting rightSetting
    firstLeft firstRight secondLeft secondRight
    firstCorner secondCorner
  exact
    ⟨⟨firstCorner.1, secondCorner.2⟩,
      ⟨secondCorner.1, firstCorner.2⟩⟩

theorem factorization_has_rectangular_joint_support
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (bipartite : BipartiteResponses Setting HiddenState Outcome)
    (localResponses : LocalResponses Setting HiddenState Outcome)
    (_factorizes : Factorizes bipartite localResponses)
    (hiddenState : HiddenState) :
    (responsePossibility bipartite).RectangularAt hiddenState :=
  deterministic_response_possibility_is_rectangular bipartite hiddenState

theorem established_response_has_rectangular_joint_support
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    (bipartite : BipartiteResponses Setting HiddenState Outcome)
    (localResponses : LocalResponses Setting HiddenState Outcome)
    (_established :
      EstablishedDeterministicLocalResponse
        bipartite localResponses)
    (hiddenState : HiddenState) :
    (responsePossibility bipartite).RectangularAt hiddenState :=
  deterministic_response_possibility_is_rectangular bipartite hiddenState

theorem established_response_realizes_every_shared_claim
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    {bipartite : BipartiteResponses Setting HiddenState Outcome}
    {localResponses : LocalResponses Setting HiddenState Outcome}
    (established :
      EstablishedDeterministicLocalResponse
        bipartite localResponses) :
    ∀ claim,
      DeterministicLocalResponseClaimHoldsAt
        (deterministicLocalResponseCalculationModelAt
          bipartite localResponses)
        claim := by
  intro claim
  cases claim with
  | exactLocalFactorization => exact established.2.1
  | genericLocalityFactorization => exact fun hiddenState =>
      (established.2.2 hiddenState).1
  | totalJointSupport =>
      exact
        established_response_has_total_joint_support
          bipartite localResponses established
  | noSignallingSupport =>
      exact
        established_response_has_no_signalling_support
          bipartite localResponses established
  | establishedDeterministicLocalResponse => exact established
  | rectangularJointSupport =>
      exact
        established_response_has_rectangular_joint_support
          bipartite localResponses established

/--
Ground the selected response-function data from paper-local theory use, world
representation, and explicit claim-transfer bridges. Whether the proposed
local functions actually factorize the unrestricted responses remains a
separate technical route premise.
-/
theorem theory_model_inputs_establish_grounding
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      DeterministicLocalResponseInterpretation
        Theory World Setting HiddenState Outcome)
    (theory : Theory)
    (world : World)
    (bipartite : BipartiteResponses Setting HiddenState Outcome)
    (localResponses : LocalResponses Setting HiddenState Outcome)
    (calculation :
      DeterministicLocalResponseCalculationModel
        Setting HiddenState Outcome)
    (setup :
      SelectedDeterministicLocalResponseSetupAt
        bipartite localResponses calculation)
    (theoryUses :
      interpretation.theoryUsesDeterministicLocalResponseModel
        theory calculation)
    (represents :
      interpretation.deterministicLocalResponseModelRepresentsWorld
        calculation world)
    (theoryTransfer :
      ∀ claim,
        DeterministicLocalResponseClaimHoldsAt calculation claim →
          interpretation.theoryClaim theory calculation claim)
    (physicalTransfer :
      ∀ claim,
        DeterministicLocalResponseClaimHoldsAt calculation claim →
          interpretation.physicalClaim world calculation claim) :
    TheoryModelGroundingAt
      interpretation theory world bipartite localResponses := by
  rcases setup with ⟨selected, domain⟩
  change
    calculation =
      deterministicLocalResponseCalculationModelAt
        bipartite localResponses at selected
  subst calculation
  let calculation :=
    deterministicLocalResponseCalculationModelAt bipartite localResponses
  let semantics :=
    toTheoryModelContext interpretation bipartite localResponses
  change
    semantics.ModelConclusionsTransferToTheory calculation
        (deterministicLocalResponseTheoryAt theory calculation) () ∧
      semantics.ModelConclusionsAreWorldSound calculation
        (deterministicLocalResponseWorldAt world calculation) ()
  constructor
  · constructor
    · exact ⟨⟨rfl, domain⟩, rfl, theoryUses⟩
    · intro claim modelClaim
      exact ⟨theoryUses, theoryTransfer claim modelClaim.2⟩
  · constructor
    · exact ⟨⟨rfl, domain⟩, rfl, represents⟩
    · intro claim modelClaim
      exact ⟨represents, physicalTransfer claim modelClaim.2⟩

theorem theory_model_grounding_exposes_selected_response_setup
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      DeterministicLocalResponseInterpretation
        Theory World Setting HiddenState Outcome}
    {theory : Theory}
    {world : World}
    {bipartite : BipartiteResponses Setting HiddenState Outcome}
    {localResponses : LocalResponses Setting HiddenState Outcome}
    (grounding :
      TheoryModelGroundingAt
        interpretation theory world bipartite localResponses) :
    SelectedDeterministicLocalResponseSetupAt
      bipartite localResponses
        (deterministicLocalResponseCalculationModelAt
          bipartite localResponses) :=
  grounding.1.1.1

theorem established_response_and_grounding_establish_grounded_response
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      DeterministicLocalResponseInterpretation
        Theory World Setting HiddenState Outcome)
    {theory : Theory}
    {world : World}
    {bipartite : BipartiteResponses Setting HiddenState Outcome}
    {localResponses : LocalResponses Setting HiddenState Outcome}
    (established :
      EstablishedDeterministicLocalResponse bipartite localResponses)
    (grounding :
      TheoryModelGroundingAt
        interpretation theory world bipartite localResponses) :
    TheoryModelGroundedDeterministicLocalResponseAt
      interpretation theory world bipartite localResponses :=
  ⟨established, grounding⟩

theorem grounded_response_exposes_complete_technical_route
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      DeterministicLocalResponseInterpretation
        Theory World Setting HiddenState Outcome}
    {theory : Theory}
    {world : World}
    {bipartite : BipartiteResponses Setting HiddenState Outcome}
    {localResponses : LocalResponses Setting HiddenState Outcome}
    (grounded :
      TheoryModelGroundedDeterministicLocalResponseAt
        interpretation theory world bipartite localResponses) :
    FactorizationRouteApplicable bipartite localResponses :=
  established_response_reconstructs_complete_route grounded.1

theorem grounded_response_exposes_theory_and_world_bridges
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      DeterministicLocalResponseInterpretation
        Theory World Setting HiddenState Outcome}
    {theory : Theory}
    {world : World}
    {bipartite : BipartiteResponses Setting HiddenState Outcome}
    {localResponses : LocalResponses Setting HiddenState Outcome}
    (grounded :
      TheoryModelGroundedDeterministicLocalResponseAt
        interpretation theory world bipartite localResponses) :
    TheoryModelGroundingAt
      interpretation theory world bipartite localResponses :=
  grounded.2

theorem grounded_response_exposes_generic_factorization
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      DeterministicLocalResponseInterpretation
        Theory World Setting HiddenState Outcome}
    {theory : Theory}
    {world : World}
    {bipartite : BipartiteResponses Setting HiddenState Outcome}
    {localResponses : LocalResponses Setting HiddenState Outcome}
    (grounded :
      TheoryModelGroundedDeterministicLocalResponseAt
        interpretation theory world bipartite localResponses)
    (hiddenState : HiddenState) :
    (responsePossibility bipartite).FactorizesAt hiddenState :=
  (grounded.1.2.2 hiddenState).1

theorem grounded_response_transfers_all_claims
    {Setting : Type uSetting}
    {HiddenState : Type uHiddenState}
    {Outcome : Type uOutcome}
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      DeterministicLocalResponseInterpretation
        Theory World Setting HiddenState Outcome}
    {theory : Theory}
    {world : World}
    {bipartite : BipartiteResponses Setting HiddenState Outcome}
    {localResponses : LocalResponses Setting HiddenState Outcome}
    (grounded :
      TheoryModelGroundedDeterministicLocalResponseAt
        interpretation theory world bipartite localResponses) :
    let calculation :=
      deterministicLocalResponseCalculationModelAt
        bipartite localResponses
    ∀ claim,
      (toTheoryModelContext interpretation bipartite localResponses
        |>.theoryEntails
          (deterministicLocalResponseTheoryAt theory calculation)
          claim ()) ∧
        (toTheoryModelContext interpretation bipartite localResponses
        |>.trueIn
          (deterministicLocalResponseWorldAt world calculation)
          claim ()) := by
  dsimp only
  intro claim
  let calculation :=
    deterministicLocalResponseCalculationModelAt
      bipartite localResponses
  have modelConclusion :
      toTheoryModelContext interpretation bipartite localResponses
        |>.modelEntails calculation claim () := by
    exact
      ⟨rfl,
        established_response_realizes_every_shared_claim grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (toTheoryModelContext interpretation bipartite localResponses)
        calculation
        (deterministicLocalResponseTheoryAt theory calculation)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (toTheoryModelContext interpretation bipartite localResponses)
        calculation
        (deterministicLocalResponseWorldAt world calculation)
        claim () modelConclusion grounded.2.2⟩

namespace Countermodels

def remoteSettingDependent :
    BipartiteResponses Bool Unit Bool where
  left _ rightSetting _ := rightSetting
  right _ _ _ := false

def constantLocalResponses :
    LocalResponses Bool Unit Bool where
  left _ _ := false
  right _ _ := false

theorem a_local_response_pair_need_not_factor_an_arbitrary_response :
    ¬Factorizes remoteSettingDependent constantLocalResponses := by
  intro factorizes
  have leftFactor :=
    (factorizes false true ()).1
  simp [remoteSettingDependent, constantLocalResponses] at leftFactor

theorem deterministic_responses_need_not_admit_local_factorization :
    ¬AdmitsLocalFactorization remoteSettingDependent := by
  rintro ⟨localResponses, factorizes⟩
  have atFalse :=
    (factorizes false false ()).1
  have atTrue :=
    (factorizes false true ()).1
  have falseEqualsTrue : false = true :=
    atFalse.trans atTrue.symm
  exact Bool.false_ne_true falseEqualsTrue

theorem rectangular_deterministic_support_does_not_imply_local_factorization :
    (responsePossibility remoteSettingDependent).RectangularAt () ∧
      ¬AdmitsLocalFactorization remoteSettingDependent :=
  ⟨deterministic_response_possibility_is_rectangular
      remoteSettingDependent (),
    deterministic_responses_need_not_admit_local_factorization⟩

theorem total_deterministic_support_does_not_imply_no_signalling :
    (responsePossibility remoteSettingDependent).TotalJointSupportAt () ∧
      ¬(responsePossibility remoteSettingDependent).NoSignallingAt () := by
  constructor
  · exact
      deterministic_response_possibility_has_total_joint_support
        remoteSettingDependent ()
  · intro noSignalling
    have marginalEquivalence := noSignalling.1 false false true false
    have supportedAtFalse :
        ∃ rightOutcome,
          (responsePossibility remoteSettingDependent).possible
            false false () false rightOutcome :=
      ⟨false, rfl, rfl⟩
    obtain ⟨rightOutcome, supportedAtTrue⟩ :=
      marginalEquivalence.1 supportedAtFalse
    exact Bool.false_ne_true supportedAtTrue.1.symm

theorem deterministic_responses_do_not_automatically_establish_locality :
    ¬∃ localResponses,
      EstablishedDeterministicLocalResponse
        remoteSettingDependent localResponses := by
  rintro ⟨localResponses, established⟩
  exact deterministic_responses_need_not_admit_local_factorization
    ⟨localResponses, established.2.1⟩

def constantBipartiteResponses :
    BipartiteResponses Bool Unit Bool where
  left _ _ _ := false
  right _ _ _ := false

theorem constant_response_result :
    EstablishedDeterministicLocalResponse
      constantBipartiteResponses constantLocalResponses :=
  applicable_route_establishes_deterministic_local_response
    constantBipartiteResponses constantLocalResponses
    ⟨⟨()⟩, false, true, Bool.false_ne_true⟩
    (by
      intro leftSetting rightSetting hiddenState
      exact ⟨rfl, rfl⟩)

theorem
    completed_response_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    EstablishedDeterministicLocalResponse
        constantBipartiteResponses constantLocalResponses ∧
      DirectStructuralDeterministicLocalResponseExplanationAt
        constantBipartiteResponses constantLocalResponses ∧
        ¬DirectSourceStructuralDeterministicLocalResponseExplanationAt
          constantBipartiteResponses constantLocalResponses
            () (fun _ : Unit => False) := by
  have ordinary :=
    factorization_and_domain_realize_structural_deterministic_local_response_explanation
      constantBipartiteResponses constantLocalResponses
      constant_response_result.1 constant_response_result.2.1
  refine ⟨constant_response_result, ordinary, ?_⟩
  intro source
  exact
    source_structural_deterministic_local_response_explanation_exposes_derivation
      source

def emptySettingBipartiteResponses :
    BipartiteResponses Empty Unit Bool where
  left setting := nomatch setting
  right setting := nomatch setting

def emptySettingLocalResponses :
    LocalResponses Empty Unit Bool where
  left setting := nomatch setting
  right setting := nomatch setting

def emptySettingCalculationModel :
    DeterministicLocalResponseCalculationModel Empty Unit Bool :=
  deterministicLocalResponseCalculationModelAt
    emptySettingBipartiteResponses emptySettingLocalResponses

theorem universal_factorization_over_empty_settings_is_vacuous :
    FactorizationRouteApplicable
        emptySettingBipartiteResponses emptySettingLocalResponses ∧
      ¬EstablishedDeterministicLocalResponse
          emptySettingBipartiteResponses emptySettingLocalResponses ∧
      ¬emptySettingCalculationModel.NonvacuousDeterministicLocalResponseAt := by
  refine ⟨?_, ?_, ?_⟩
  · intro leftSetting
    exact nomatch leftSetting
  · intro established
    rcases established.1 with
      ⟨_hiddenState, leftSetting, _alternativeSetting, _distinct⟩
    exact nomatch leftSetting
  · intro nonvacuous
    rcases nonvacuous.2 with
      ⟨leftSetting, _rightSetting, _alternativeSetting, _hiddenState,
        _distinctSettings, _screening, _total, _noSignalling⟩
    exact nomatch leftSetting

def singletonSettingBipartiteResponses :
    BipartiteResponses Unit Unit Bool where
  left _ _ _ := false
  right _ _ _ := false

def singletonSettingLocalResponses :
    LocalResponses Unit Unit Bool where
  left _ _ := false
  right _ _ := false

def singletonSettingCalculationModel :
    DeterministicLocalResponseCalculationModel Unit Unit Bool :=
  deterministicLocalResponseCalculationModelAt
    singletonSettingBipartiteResponses singletonSettingLocalResponses

/--
Inhabitedness alone is not enough: with only one available apparatus setting,
the universal locality law cannot compare an actual setting alternative.
-/
theorem universal_factorization_over_singleton_settings_is_still_vacuous :
    FactorizationRouteApplicable
        singletonSettingBipartiteResponses singletonSettingLocalResponses ∧
      ¬EstablishedDeterministicLocalResponse
          singletonSettingBipartiteResponses singletonSettingLocalResponses ∧
      ¬singletonSettingCalculationModel.NonvacuousDeterministicLocalResponseAt := by
  refine ⟨?_, ?_, ?_⟩
  · intro leftSetting rightSetting hiddenState
    exact ⟨rfl, rfl⟩
  · intro established
    rcases established.1 with
      ⟨_hiddenState, leftSetting, alternativeSetting, distinctSettings⟩
    exact distinctSettings (Subsingleton.elim leftSetting alternativeSetting)
  · intro nonvacuous
    rcases nonvacuous.2 with
      ⟨leftSetting, _rightSetting, alternativeSetting, _hiddenState,
        distinctSettings, _screening, _total, _noSignalling⟩
    exact distinctSettings (Subsingleton.elim leftSetting alternativeSetting)

inductive TestTheory where
  | selected

inductive TestWorld where
  | selected

def theoryRejectsEstablishedResponse :
    DeterministicLocalResponseInterpretation
      TestTheory TestWorld Bool Unit Bool where
  theoryUsesDeterministicLocalResponseModel := fun _ _ => True
  deterministicLocalResponseModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    claim ≠ .establishedDeterministicLocalResponse
  physicalClaim := fun _ _ _ => True

theorem established_response_does_not_supply_theory_model_grounding :
    EstablishedDeterministicLocalResponse
        constantBipartiteResponses constantLocalResponses ∧
      ¬TheoryModelGroundingAt
        theoryRejectsEstablishedResponse
        .selected .selected
        constantBipartiteResponses constantLocalResponses := by
  refine ⟨constant_response_result, ?_⟩
  intro grounding
  have transferred :=
    grounding.1.2
      DeterministicLocalResponseClaim.establishedDeterministicLocalResponse
      ⟨rfl, constant_response_result⟩
  exact transferred.2 rfl

def allResponseClaimsDeclaredTrue :
    DeterministicLocalResponseInterpretation
      TestTheory TestWorld Bool Unit Bool where
  theoryUsesDeterministicLocalResponseModel := fun _ _ => True
  deterministicLocalResponseModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def allSingletonResponseClaimsDeclaredTrue :
    DeterministicLocalResponseInterpretation
      TestTheory TestWorld Unit Unit Bool where
  theoryUsesDeterministicLocalResponseModel := fun _ _ => True
  deterministicLocalResponseModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def declaredGroundingWithoutFactorization :
    TheoryModelGroundingAt
      allResponseClaimsDeclaredTrue .selected .selected
        remoteSettingDependent constantLocalResponses := by
  apply
    theory_model_inputs_establish_grounding
      allResponseClaimsDeclaredTrue .selected .selected
        remoteSettingDependent constantLocalResponses
          (deterministicLocalResponseCalculationModelAt
            remoteSettingDependent constantLocalResponses)
  · exact ⟨rfl, ⟨()⟩, false, true, Bool.false_ne_true⟩
  · trivial
  · trivial
  · intro _claim _modelClaim
    trivial
  · intro _claim _modelClaim
    trivial

theorem theory_model_grounding_does_not_supply_factorization_route :
    TheoryModelGroundingAt
        allResponseClaimsDeclaredTrue .selected .selected
          remoteSettingDependent constantLocalResponses ∧
      ¬FactorizationRouteApplicable
        remoteSettingDependent constantLocalResponses := by
  refine ⟨declaredGroundingWithoutFactorization, ?_⟩
  exact a_local_response_pair_need_not_factor_an_arbitrary_response

theorem theory_and_world_response_claims_do_not_reconstruct_factorization :
    let calculation :=
      deterministicLocalResponseCalculationModelAt
        remoteSettingDependent constantLocalResponses
    let semantic :=
      toTheoryModelContext
        allResponseClaimsDeclaredTrue
        remoteSettingDependent constantLocalResponses
    semantic.theoryEntails
        (deterministicLocalResponseTheoryAt TestTheory.selected calculation)
        .establishedDeterministicLocalResponse () ∧
      semantic.trueIn
          (deterministicLocalResponseWorldAt TestWorld.selected calculation)
          .establishedDeterministicLocalResponse () ∧
        ¬EstablishedDeterministicLocalResponse
          remoteSettingDependent constantLocalResponses := by
  dsimp
  refine ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ?_⟩
  intro established
  exact
    a_local_response_pair_need_not_factor_an_arbitrary_response
      established.2.1

theorem factorization_outputs_without_nontrivial_setup_cannot_ground :
    FactorizationRouteApplicable
        singletonSettingBipartiteResponses singletonSettingLocalResponses ∧
      (∀ hiddenState,
        (responsePossibility singletonSettingBipartiteResponses
            |>.FactorizesAt hiddenState) ∧
          (responsePossibility singletonSettingBipartiteResponses
            |>.TotalJointSupportAt hiddenState) ∧
            (responsePossibility singletonSettingBipartiteResponses
              |>.NoSignallingAt hiddenState)) ∧
        ¬TheoryModelGroundingAt
          allSingletonResponseClaimsDeclaredTrue .selected .selected
            singletonSettingBipartiteResponses singletonSettingLocalResponses := by
  have factorizes :
      FactorizationRouteApplicable
        singletonSettingBipartiteResponses singletonSettingLocalResponses := by
    intro leftSetting rightSetting hiddenState
    exact ⟨rfl, rfl⟩
  refine ⟨factorizes, ?_, ?_⟩
  · intro hiddenState
    have generic :=
      factorization_realizes_generic_locality
        singletonSettingBipartiteResponses singletonSettingLocalResponses
          factorizes hiddenState
    have total :=
      deterministic_response_possibility_has_total_joint_support
        singletonSettingBipartiteResponses hiddenState
    exact
      ⟨generic, total,
        PhysicsLogic.Paradigm.Locality.factorization_and_total_support_imply_no_signalling
          (responsePossibility singletonSettingBipartiteResponses)
            hiddenState generic total⟩
  · intro grounding
    rcases
      theory_model_grounding_exposes_selected_response_setup grounding with
      ⟨_selected, _hiddenState, leftSetting, alternativeSetting,
        distinctSettings⟩
    exact distinctSettings (Subsingleton.elim leftSetting alternativeSetting)

def selectedResponseCalculationModel :
    DeterministicLocalResponseCalculationModel Bool Unit Bool :=
  deterministicLocalResponseCalculationModelAt
    constantBipartiteResponses constantLocalResponses

theorem selected_response_calculation_realizes_nonvacuous_local_factorization :
    selectedResponseCalculationModel.NonvacuousDeterministicLocalResponseAt := by
  simpa [selectedResponseCalculationModel] using
    established_response_exhibits_nonvacuous_local_factorization
      constantBipartiteResponses constantLocalResponses
        constant_response_result

def changedBipartiteResponseModel :
    DeterministicLocalResponseCalculationModel Bool Unit Bool :=
  { selectedResponseCalculationModel with
    bipartite := remoteSettingDependent }

def changedLocalResponses :
    LocalResponses Bool Unit Bool where
  left _ _ := true
  right _ _ := false

def changedLocalResponseModel :
    DeterministicLocalResponseCalculationModel Bool Unit Bool :=
  { selectedResponseCalculationModel with
    localResponses := changedLocalResponses }

inductive DirectDeterministicLocalResponseComponent where
  | bipartiteResponses
  | localResponses

def modelWithChangedDirectDeterministicLocalResponseComponent :
    DirectDeterministicLocalResponseComponent →
      DeterministicLocalResponseCalculationModel Bool Unit Bool
  | .bipartiteResponses => changedBipartiteResponseModel
  | .localResponses => changedLocalResponseModel

theorem both_response_function_components_are_directly_active :
    ∀ component : DirectDeterministicLocalResponseComponent,
      ¬(modelWithChangedDirectDeterministicLocalResponseComponent component).NonvacuousDeterministicLocalResponseAt := by
  intro component
  cases component with
  | bipartiteResponses =>
      intro active
      exact
        a_local_response_pair_need_not_factor_an_arbitrary_response active.1
  | localResponses =>
      intro active
      have changed := active.1 false false ()
      simp [modelWithChangedDirectDeterministicLocalResponseComponent,
        changedLocalResponseModel, selectedResponseCalculationModel,
        deterministicLocalResponseCalculationModelAt,
        constantBipartiteResponses, changedLocalResponses] at changed

theorem selected_bipartite_and_local_responses_are_not_semantically_inert :
    SelectedDeterministicLocalResponseModelAt
        constantBipartiteResponses constantLocalResponses
        selectedResponseCalculationModel ∧
      ¬SelectedDeterministicLocalResponseModelAt
        constantBipartiteResponses constantLocalResponses
        changedBipartiteResponseModel ∧
      ¬SelectedDeterministicLocalResponseModelAt
        constantBipartiteResponses constantLocalResponses
        changedLocalResponseModel := by
  refine ⟨rfl, ?_, ?_⟩
  · intro selected
    have changed :=
      congrArg
        (fun calculation =>
          calculation.bipartite.left false true ())
        selected
    simp [changedBipartiteResponseModel, selectedResponseCalculationModel,
      deterministicLocalResponseCalculationModelAt,
      remoteSettingDependent, constantBipartiteResponses] at changed
  · intro selected
    have changed :=
      congrArg
        (fun calculation =>
          calculation.localResponses.left false ())
        selected
    simp [changedLocalResponseModel, changedLocalResponses,
      selectedResponseCalculationModel,
      deterministicLocalResponseCalculationModelAt,
      constantLocalResponses] at changed

inductive PhysicalLocalResponseSource where
  | bell1964PerfectSinglet
  | chsh1969ImperfectOpticalPair
deriving DecidableEq, Repr

inductive PhysicalLocalApparatus where
  | separatedSpinMagnets
  | opticalPolarizersAndDetectors
  | settingDependentCoincidenceSelection
deriving DecidableEq, Repr

inductive PhysicalLocalSetting where
  | a
  | b
  | c
  | bPrime
  | removedPolarizer
deriving DecidableEq, Repr

inductive PhysicalLocalHiddenState where
  | positive
  | negative
deriving DecidableEq, Repr

inductive PhysicalLocalSourceBridge where
  | bellPerfectSingletAnticorrelation
  | bellLocalityAndEPRPredictionPrecedePredetermination
  | bellNormalizedDistributionIsAdditional
  | bellOriginalThreeSettingInequality
  | bellQuantumSingletViolation
  | bellNonlocalCompletionIsNotExcluded
  | chshImperfectPositiveReferenceCorrelation
  | chshHiddenDistributionIndependentOfSettings
  | chshGeneralizedFourSlotEmergenceInequality
  | chshDetectionProbabilityBridgeIsAdditional
  | chshConstantIncidentFluxBridgeIsAdditional
  | chshFootnoteEightCalibrationDoesNotProveBridge
  | chshEarlierExperimentsDoNotTestLocalBound
  | chshFiniteEfficiencyAndAcceptanceMatter
  | chshDecisiveCountingTestIsConditional
deriving DecidableEq, Repr

inductive PhysicalLocalInterpretiveClaim where
  | selectedLocalResponseIsEstablished
  | normalizationImpliesSettingIndependence
  | bellThreeSettingBoundIsCHSHCountingBound
  | imperfectCHSHReferenceIsPerfect
  | emergenceLocalityImpliesDetectedRateBound
  | detectorCalibrationEstablishesEmissionEnsembleBridge
  | coincidenceViolationAloneImpliesNonlocality
  | priorOpticalAgreementAlreadyExcludesLocality
deriving DecidableEq, Repr

structure PhysicalLocalResponseReadout where
  source : PhysicalLocalResponseSource
  apparatus : PhysicalLocalApparatus
  positiveWeight : Real
  negativeWeight : Real
  alternativePositiveWeight : Real
  settingIndependentDistribution : Bool
  referenceCorrelation : Real
  referenceImperfection : Real
  perfectAnticorrelationUsed : Bool
  threeSettingArgumentUsed : Bool
  fourSettingSlotArgumentUsed : Bool
  localAB : Real
  localAC : Real
  localBC : Real
  localBPrimeB : Real
  localBPrimeC : Real
  quantumAB : Real
  quantumAC : Real
  quantumBC : Real
  noPolarizerRate : Real
  localRateAB : Real
  localRateAC : Real
  localRateBPrimeB : Real
  localRateBPrimeC : Real
  localSingleLeft : Real
  localSingleRight : Real
  quantumRateAB : Real
  quantumRateAC : Real
  quantumRateBPrimeB : Real
  quantumRateBPrimeC : Real
  quantumSingleLeft : Real
  quantumSingleRight : Real
  jointDetectionSettingIndependent : Bool
  incidentFluxSettingIndependent : Bool
  calibrationUsesSameHiddenEnsemble : Bool
  detectorBridgeIndependentlyEstablished : Bool
  polarizerEfficiency : Real
  acceptanceHalfAngle : Real
  allowedAcceptanceHalfAngle : Real
  wuShaknovTestedLocalBound : Bool
  kocherComminsTestedLocalBound : Bool
  earlierExperimentsAgreedWithQuantum : Bool

def physicalBellLeft : PhysicalLocalSetting → PhysicalLocalHiddenState → Int
  | .c, .positive => -1
  | .c, .negative => 1
  | _, .positive => 1
  | _, .negative => -1

def physicalBellRight
    (setting : PhysicalLocalSetting) (hidden : PhysicalLocalHiddenState) : Int :=
  -physicalBellLeft setting hidden

def physicalCHSHLeft : PhysicalLocalSetting → PhysicalLocalHiddenState → Int
  | _, _ => 1

def physicalCHSHRight : PhysicalLocalSetting → PhysicalLocalHiddenState → Int
  | _, .positive => 1
  | _, .negative => -1

def physicalLocalResponses : PhysicalLocalResponseSource →
    LocalResponses PhysicalLocalSetting PhysicalLocalHiddenState Int
  | .bell1964PerfectSinglet => ⟨physicalBellLeft, physicalBellRight⟩
  | .chsh1969ImperfectOpticalPair => ⟨physicalCHSHLeft, physicalCHSHRight⟩

def physicalLocalBipartite
    (source : PhysicalLocalResponseSource) :
    BipartiteResponses PhysicalLocalSetting PhysicalLocalHiddenState Int where
  left setting _ hidden := (physicalLocalResponses source).left setting hidden
  right _ setting hidden := (physicalLocalResponses source).right setting hidden

def physicalLocalModel (source : PhysicalLocalResponseSource) :
    DeterministicLocalResponseCalculationModel
      PhysicalLocalSetting PhysicalLocalHiddenState Int :=
  deterministicLocalResponseCalculationModelAt
    (physicalLocalBipartite source) (physicalLocalResponses source)

noncomputable def physicalBellReadout : PhysicalLocalResponseReadout where
  source := .bell1964PerfectSinglet
  apparatus := .separatedSpinMagnets
  positiveWeight := 1 / 2
  negativeWeight := 1 / 2
  alternativePositiveWeight := 1 / 2
  settingIndependentDistribution := true
  referenceCorrelation := -1
  referenceImperfection := 0
  perfectAnticorrelationUsed := true
  threeSettingArgumentUsed := true
  fourSettingSlotArgumentUsed := false
  localAB := -1
  localAC := 1
  localBC := 1
  localBPrimeB := 0
  localBPrimeC := 0
  quantumAB := -1 / 2
  quantumAC := 1 / 2
  quantumBC := -1 / 2
  noPolarizerRate := 0
  localRateAB := 0
  localRateAC := 0
  localRateBPrimeB := 0
  localRateBPrimeC := 0
  localSingleLeft := 0
  localSingleRight := 0
  quantumRateAB := 0
  quantumRateAC := 0
  quantumRateBPrimeB := 0
  quantumRateBPrimeC := 0
  quantumSingleLeft := 0
  quantumSingleRight := 0
  jointDetectionSettingIndependent := false
  incidentFluxSettingIndependent := false
  calibrationUsesSameHiddenEnsemble := false
  detectorBridgeIndependentlyEstablished := false
  polarizerEfficiency := 0
  acceptanceHalfAngle := 0
  allowedAcceptanceHalfAngle := 0
  wuShaknovTestedLocalBound := false
  kocherComminsTestedLocalBound := false
  earlierExperimentsAgreedWithQuantum := false

noncomputable def physicalCHSHReadout : PhysicalLocalResponseReadout where
  source := .chsh1969ImperfectOpticalPair
  apparatus := .opticalPolarizersAndDetectors
  positiveWeight := 3 / 4
  negativeWeight := 1 / 4
  alternativePositiveWeight := 3 / 4
  settingIndependentDistribution := true
  referenceCorrelation := 1 / 2
  referenceImperfection := 1 / 2
  perfectAnticorrelationUsed := false
  threeSettingArgumentUsed := false
  fourSettingSlotArgumentUsed := true
  localAB := 1 / 2
  localAC := 1 / 2
  localBC := 0
  localBPrimeB := 1 / 2
  localBPrimeC := 1 / 2
  quantumAB := 0
  quantumAC := 0
  quantumBC := 0
  noPolarizerRate := 4
  localRateAB := 2
  localRateAC := 1
  localRateBPrimeB := 1
  localRateBPrimeC := 1
  localSingleLeft := 2
  localSingleRight := 2
  quantumRateAB := 3
  quantumRateAC := 1
  quantumRateBPrimeB := 2
  quantumRateBPrimeC := 2
  quantumSingleLeft := 2
  quantumSingleRight := 2
  jointDetectionSettingIndependent := true
  incidentFluxSettingIndependent := true
  calibrationUsesSameHiddenEnsemble := false
  detectorBridgeIndependentlyEstablished := false
  polarizerEfficiency := 92 / 100
  acceptanceHalfAngle := 1 / 10
  allowedAcceptanceHalfAngle := 2 / 10
  wuShaknovTestedLocalBound := false
  kocherComminsTestedLocalBound := false
  earlierExperimentsAgreedWithQuantum := true

def physicalLocalCorrelation
    (readout : PhysicalLocalResponseReadout)
    (left right : PhysicalLocalSetting) : Real :=
  readout.positiveWeight *
      (((physicalLocalResponses readout.source).left left .positive : Int) : Real) *
      (((physicalLocalResponses readout.source).right right .positive : Int) : Real) +
    readout.negativeWeight *
      (((physicalLocalResponses readout.source).left left .negative : Int) : Real) *
      (((physicalLocalResponses readout.source).right right .negative : Int) : Real)

def PhysicalHiddenSettingIndependenceAt
    (readout : PhysicalLocalResponseReadout) : Prop :=
  0 < readout.positiveWeight ∧ 0 < readout.negativeWeight ∧
    readout.positiveWeight + readout.negativeWeight = 1 ∧
      readout.settingIndependentDistribution = true ∧
        readout.alternativePositiveWeight = readout.positiveWeight

def PhysicalBellOriginalThreeSettingAt
    (readout : PhysicalLocalResponseReadout) : Prop :=
  readout.source = .bell1964PerfectSinglet ∧
    readout.apparatus = .separatedSpinMagnets ∧
      PhysicalHiddenSettingIndependenceAt readout ∧
        readout.perfectAnticorrelationUsed = true ∧
          readout.referenceCorrelation = -1 ∧
            readout.referenceImperfection = 0 ∧
              readout.threeSettingArgumentUsed = true ∧
                readout.fourSettingSlotArgumentUsed = false ∧
                  readout.localAB = physicalLocalCorrelation readout .a .b ∧
                    readout.localAC = physicalLocalCorrelation readout .a .c ∧
                      readout.localBC = physicalLocalCorrelation readout .b .c ∧
                        |readout.localAB - readout.localAC| ≤ 1 + readout.localBC ∧
                          1 + readout.quantumBC <
                            |readout.quantumAB - readout.quantumAC|

def PhysicalCHSHImperfectEmergenceAt
    (readout : PhysicalLocalResponseReadout) : Prop :=
  readout.source = .chsh1969ImperfectOpticalPair ∧
    PhysicalHiddenSettingIndependenceAt readout ∧
      0 < readout.referenceImperfection ∧
        readout.referenceImperfection ≤ 1 ∧
          readout.referenceCorrelation = 1 - readout.referenceImperfection ∧
            readout.referenceCorrelation = readout.localBPrimeB ∧
              readout.perfectAnticorrelationUsed = false ∧
                readout.threeSettingArgumentUsed = false ∧
                  readout.fourSettingSlotArgumentUsed = true ∧
                    readout.localAB = physicalLocalCorrelation readout .a .b ∧
                      readout.localAC = physicalLocalCorrelation readout .a .c ∧
                        readout.localBPrimeB =
                            physicalLocalCorrelation readout .bPrime .b ∧
                          readout.localBPrimeC =
                              physicalLocalCorrelation readout .bPrime .c ∧
                            |readout.localAB - readout.localAC| ≤
                              2 - readout.localBPrimeB - readout.localBPrimeC

def PhysicalCHSHDetectorAndFluxAt
    (readout : PhysicalLocalResponseReadout) : Prop :=
  readout.source = .chsh1969ImperfectOpticalPair ∧
    readout.jointDetectionSettingIndependent = true ∧
      readout.incidentFluxSettingIndependent = true ∧
        0 < readout.noPolarizerRate ∧
          readout.calibrationUsesSameHiddenEnsemble = false ∧
            readout.detectorBridgeIndependentlyEstablished = false

def PhysicalCHSHLocalCountingBoundAt
    (readout : PhysicalLocalResponseReadout) : Prop :=
  PhysicalCHSHImperfectEmergenceAt readout ∧
    PhysicalCHSHDetectorAndFluxAt readout ∧
      |readout.localRateAB - readout.localRateAC| +
        readout.localRateBPrimeB + readout.localRateBPrimeC -
          readout.localSingleLeft - readout.localSingleRight ≤ 0

def PhysicalCHSHQuantumCountingViolationAt
    (readout : PhysicalLocalResponseReadout) : Prop :=
  0 < readout.polarizerEfficiency ∧
    0 < readout.acceptanceHalfAngle ∧
      readout.acceptanceHalfAngle < readout.allowedAcceptanceHalfAngle ∧
        0 < |readout.quantumRateAB - readout.quantumRateAC| +
          readout.quantumRateBPrimeB + readout.quantumRateBPrimeC -
            readout.quantumSingleLeft - readout.quantumSingleRight

def PhysicalCHSHSourceScopeAt
    (readout : PhysicalLocalResponseReadout) : Prop :=
  readout.earlierExperimentsAgreedWithQuantum = true ∧
    readout.wuShaknovTestedLocalBound = false ∧
      readout.kocherComminsTestedLocalBound = false ∧
        readout.detectorBridgeIndependentlyEstablished = false

def PhysicalSourceLocalFactorizationAt
    (source : PhysicalLocalResponseSource)
    (readout : PhysicalLocalResponseReadout) : Prop :=
  readout.source = source ∧
    (physicalLocalModel source).NonvacuousDeterministicLocalResponseAt ∧
      ((source = .bell1964PerfectSinglet ∧
          PhysicalBellOriginalThreeSettingAt readout) ∨
        (source = .chsh1969ImperfectOpticalPair ∧
          PhysicalCHSHLocalCountingBoundAt readout ∧
            PhysicalCHSHQuantumCountingViolationAt readout ∧
              PhysicalCHSHSourceScopeAt readout))

def physicalLocalSourceBridges :
    PhysicalLocalResponseSource → List PhysicalLocalSourceBridge
  | .bell1964PerfectSinglet =>
      [.bellPerfectSingletAnticorrelation,
        .bellLocalityAndEPRPredictionPrecedePredetermination,
        .bellNormalizedDistributionIsAdditional,
        .bellOriginalThreeSettingInequality,
        .bellQuantumSingletViolation,
        .bellNonlocalCompletionIsNotExcluded]
  | .chsh1969ImperfectOpticalPair =>
      [.chshImperfectPositiveReferenceCorrelation,
        .chshHiddenDistributionIndependentOfSettings,
        .chshGeneralizedFourSlotEmergenceInequality,
        .chshDetectionProbabilityBridgeIsAdditional,
        .chshConstantIncidentFluxBridgeIsAdditional,
        .chshFootnoteEightCalibrationDoesNotProveBridge,
        .chshEarlierExperimentsDoNotTestLocalBound,
        .chshFiniteEfficiencyAndAcceptanceMatter,
        .chshDecisiveCountingTestIsConditional]

def physicalLocalSourceBridgeAt
    (source : PhysicalLocalResponseSource)
    (bridge : PhysicalLocalSourceBridge) : Prop :=
  bridge ∈ physicalLocalSourceBridges source

def physicalLocalInterpretationPossibility :
    PossibilityStatusContext
      PhysicalLocalInterpretiveClaim PhysicalLocalResponseSource where
  consideredPossibleAt
    | .normalizationImpliesSettingIndependence, _ => True
    | .bellThreeSettingBoundIsCHSHCountingBound,
        .bell1964PerfectSinglet => True
    | .imperfectCHSHReferenceIsPerfect,
        .chsh1969ImperfectOpticalPair => True
    | .emergenceLocalityImpliesDetectedRateBound,
        .chsh1969ImperfectOpticalPair => True
    | .detectorCalibrationEstablishesEmissionEnsembleBridge,
        .chsh1969ImperfectOpticalPair => True
    | .coincidenceViolationAloneImpliesNonlocality,
        .chsh1969ImperfectOpticalPair => True
    | .priorOpticalAgreementAlreadyExcludesLocality,
        .chsh1969ImperfectOpticalPair => True
    | _, _ => False

def physicalLocalInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalLocalInterpretiveClaim PhysicalLocalResponseSource where
  establishedAt claim _ :=
    claim = .selectedLocalResponseIsEstablished

noncomputable def physicalBellSettingDependentHiddenControl :=
  { physicalBellReadout with
    settingIndependentDistribution := false
    alternativePositiveWeight := 1 / 4 }

noncomputable def physicalCHSHPerfectReferenceControl :=
  { physicalCHSHReadout with referenceImperfection := 0 }

noncomputable def physicalCHSHSettingDependentDetectionControl :=
  { physicalCHSHReadout with
    apparatus := .settingDependentCoincidenceSelection
    jointDetectionSettingIndependent := false }

noncomputable def physicalCHSHNonconstantFluxControl :=
  { physicalCHSHReadout with incidentFluxSettingIndependent := false }

noncomputable def physicalCHSHClaimedCalibrationControl :=
  { physicalCHSHReadout with detectorBridgeIndependentlyEstablished := true }

noncomputable def physicalCHSHWideAcceptanceControl :=
  { physicalCHSHReadout with acceptanceHalfAngle := 3 / 10 }

def physicalBellRemoteSettingDependent :
    BipartiteResponses PhysicalLocalSetting PhysicalLocalHiddenState Int where
  left _ right _ := if right = .b then 1 else -1
  right _ right hidden := physicalBellRight right hidden

theorem physical_local_response_factorization_is_nonvacuous
    (source : PhysicalLocalResponseSource) :
    (physicalLocalModel source).NonvacuousDeterministicLocalResponseAt := by
  have established :=
    applicable_route_establishes_deterministic_local_response
      (physicalLocalBipartite source) (physicalLocalResponses source)
      (show NontrivialResponseDomain PhysicalLocalSetting PhysicalLocalHiddenState
        from ⟨⟨.positive⟩, .a, .b, by decide⟩)
      (by
        intro left right hidden
        exact ⟨rfl, rfl⟩)
  simpa [physicalLocalModel] using
    established_response_exhibits_nonvacuous_local_factorization
      (physicalLocalBipartite source) (physicalLocalResponses source)
        established

theorem physical_bell_three_setting_singlet_violation_is_nonvacuous :
    PhysicalSourceLocalFactorizationAt
        .bell1964PerfectSinglet physicalBellReadout ∧
      PhysicalBellOriginalThreeSettingAt physicalBellReadout := by
  have argument : PhysicalBellOriginalThreeSettingAt physicalBellReadout := by
    norm_num [PhysicalBellOriginalThreeSettingAt,
      PhysicalHiddenSettingIndependenceAt, physicalLocalCorrelation,
      physicalLocalResponses, physicalBellLeft, physicalBellRight,
      physicalBellReadout]
  exact ⟨⟨rfl, physical_local_response_factorization_is_nonvacuous _,
    Or.inl ⟨rfl, argument⟩⟩, argument⟩

theorem physical_chsh_imperfect_optical_counting_test_is_nonvacuous :
    PhysicalSourceLocalFactorizationAt
        .chsh1969ImperfectOpticalPair physicalCHSHReadout ∧
      PhysicalCHSHLocalCountingBoundAt physicalCHSHReadout ∧
        PhysicalCHSHQuantumCountingViolationAt physicalCHSHReadout := by
  have counting : PhysicalCHSHLocalCountingBoundAt physicalCHSHReadout := by
    norm_num [PhysicalCHSHLocalCountingBoundAt,
      PhysicalCHSHImperfectEmergenceAt,
      PhysicalHiddenSettingIndependenceAt,
      PhysicalCHSHDetectorAndFluxAt, physicalLocalCorrelation,
      physicalLocalResponses, physicalCHSHLeft, physicalCHSHRight,
      physicalCHSHReadout]
    constructor
    · exact ⟨rfl, le_of_lt (by norm_num : (0 : Real) < 1)⟩
    · change |(1 : Real)| + 1 + 1 ≤ 4
      norm_num
  have violation :
      PhysicalCHSHQuantumCountingViolationAt physicalCHSHReadout := by
    norm_num [PhysicalCHSHQuantumCountingViolationAt, physicalCHSHReadout]
    change 0 < |(2 : Real)|
    exact abs_pos.mpr (by norm_num)
  have scope : PhysicalCHSHSourceScopeAt physicalCHSHReadout := by
    norm_num [PhysicalCHSHSourceScopeAt, physicalCHSHReadout]
  exact ⟨⟨rfl, physical_local_response_factorization_is_nonvacuous _,
    Or.inr ⟨rfl, counting, violation, scope⟩⟩, counting, violation⟩

theorem bell_perfect_anticorrelation_is_distinct_from_chsh_imperfect_reference :
    PhysicalBellOriginalThreeSettingAt physicalBellReadout ∧
      PhysicalCHSHImperfectEmergenceAt physicalCHSHReadout ∧
        physicalBellReadout.referenceCorrelation = -1 ∧
          physicalCHSHReadout.referenceCorrelation = 1 / 2 ∧
            ¬PhysicalCHSHImperfectEmergenceAt
              physicalCHSHPerfectReferenceControl := by
  obtain ⟨_, bell⟩ :=
    physical_bell_three_setting_singlet_violation_is_nonvacuous
  obtain ⟨_, chsh, _⟩ :=
    physical_chsh_imperfect_optical_counting_test_is_nonvacuous
  refine ⟨bell, chsh.1, ?_⟩
  norm_num [PhysicalCHSHImperfectEmergenceAt,
    physicalBellReadout, physicalCHSHReadout,
    physicalCHSHPerfectReferenceControl]

theorem normalized_hidden_weights_do_not_imply_setting_independence :
    PhysicalHiddenSettingIndependenceAt physicalBellReadout ∧
      physicalBellSettingDependentHiddenControl.positiveWeight +
          physicalBellSettingDependentHiddenControl.negativeWeight = 1 ∧
        ¬PhysicalHiddenSettingIndependenceAt
          physicalBellSettingDependentHiddenControl := by
  norm_num [PhysicalHiddenSettingIndependenceAt,
    physicalBellReadout, physicalBellSettingDependentHiddenControl]

theorem local_emergence_does_not_supply_detector_or_constant_flux_bridge :
    PhysicalCHSHImperfectEmergenceAt physicalCHSHReadout ∧
      PhysicalCHSHQuantumCountingViolationAt
          physicalCHSHSettingDependentDetectionControl ∧
        ¬PhysicalCHSHDetectorAndFluxAt
            physicalCHSHSettingDependentDetectionControl ∧
          ¬PhysicalCHSHDetectorAndFluxAt physicalCHSHNonconstantFluxControl := by
  obtain ⟨_, counting, _⟩ :=
    physical_chsh_imperfect_optical_counting_test_is_nonvacuous
  refine ⟨counting.1, ?_⟩
  norm_num [PhysicalCHSHQuantumCountingViolationAt,
    PhysicalCHSHDetectorAndFluxAt, physicalCHSHReadout,
    physicalCHSHSettingDependentDetectionControl,
    physicalCHSHNonconstantFluxControl]
  change 0 < |(2 : Real)|
  exact abs_pos.mpr (by norm_num)

theorem calibration_and_prior_quantum_agreement_do_not_close_detection_loophole :
    PhysicalCHSHDetectorAndFluxAt physicalCHSHReadout ∧
      PhysicalCHSHSourceScopeAt physicalCHSHReadout ∧
        ¬PhysicalCHSHDetectorAndFluxAt physicalCHSHClaimedCalibrationControl ∧
          ¬PhysicalCHSHQuantumCountingViolationAt
            physicalCHSHWideAcceptanceControl := by
  obtain ⟨_, counting, _⟩ :=
    physical_chsh_imperfect_optical_counting_test_is_nonvacuous
  refine ⟨counting.2.1, ?_, ?_, ?_⟩
  · norm_num [PhysicalCHSHSourceScopeAt, physicalCHSHReadout]
  · norm_num [PhysicalCHSHDetectorAndFluxAt,
      physicalCHSHClaimedCalibrationControl, physicalCHSHReadout]
  · norm_num [PhysicalCHSHQuantumCountingViolationAt,
      physicalCHSHWideAcceptanceControl, physicalCHSHReadout]

theorem remote_setting_dependence_does_not_admit_bell_local_factorization :
    Factorizes (physicalLocalBipartite .bell1964PerfectSinglet)
        (physicalLocalResponses .bell1964PerfectSinglet) ∧
      ¬Factorizes physicalBellRemoteSettingDependent
          (physicalLocalResponses .bell1964PerfectSinglet) := by
  constructor
  · intro left right hidden
    exact ⟨rfl, rfl⟩
  · intro factorization
    have changed := (factorization .a .c .positive).1
    norm_num [physicalBellRemoteSettingDependent, physicalLocalResponses,
      physicalBellLeft] at changed
    cases changed

theorem local_response_source_overclaims_remain_epistemically_open :
    physicalLocalInterpretationPossibility.TentativeAt
        physicalLocalInterpretationEstablishment
          .normalizationImpliesSettingIndependence .bell1964PerfectSinglet ∧
      physicalLocalInterpretationPossibility.TentativeAt
          physicalLocalInterpretationEstablishment
            .bellThreeSettingBoundIsCHSHCountingBound .bell1964PerfectSinglet ∧
        physicalLocalInterpretationPossibility.TentativeAt
            physicalLocalInterpretationEstablishment
              .imperfectCHSHReferenceIsPerfect
                .chsh1969ImperfectOpticalPair ∧
          physicalLocalInterpretationPossibility.TentativeAt
              physicalLocalInterpretationEstablishment
                .detectorCalibrationEstablishesEmissionEnsembleBridge
                  .chsh1969ImperfectOpticalPair ∧
            physicalLocalInterpretationPossibility.TentativeAt
                physicalLocalInterpretationEstablishment
                  .coincidenceViolationAloneImpliesNonlocality
                    .chsh1969ImperfectOpticalPair := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalLocalInterpretationPossibility,
    physicalLocalInterpretationEstablishment]

theorem
    deterministic_local_responses_distinguish_bell_anticorrelation_chsh_imperfection_hidden_independence_and_detector_loopholes :
    PhysicalSourceLocalFactorizationAt .bell1964PerfectSinglet
        physicalBellReadout ∧
      PhysicalSourceLocalFactorizationAt .chsh1969ImperfectOpticalPair
          physicalCHSHReadout ∧
        physicalBellReadout.referenceCorrelation = -1 ∧
          physicalCHSHReadout.referenceCorrelation = 1 / 2 ∧
            PhysicalCHSHImperfectEmergenceAt physicalCHSHReadout ∧
              PhysicalCHSHQuantumCountingViolationAt
                  physicalCHSHSettingDependentDetectionControl ∧
                ¬PhysicalCHSHDetectorAndFluxAt
                    physicalCHSHSettingDependentDetectionControl ∧
                  PhysicalCHSHDetectorAndFluxAt physicalCHSHReadout ∧
                    physicalCHSHReadout.detectorBridgeIndependentlyEstablished =
                        false ∧
                      PhysicalCHSHSourceScopeAt physicalCHSHReadout ∧
                        ¬Factorizes physicalBellRemoteSettingDependent
                          (physicalLocalResponses .bell1964PerfectSinglet) := by
  obtain ⟨bell, _⟩ :=
    physical_bell_three_setting_singlet_violation_is_nonvacuous
  obtain ⟨chsh, counting, _⟩ :=
    physical_chsh_imperfect_optical_counting_test_is_nonvacuous
  obtain ⟨_, _, bellReference, chshReference, _⟩ :=
    bell_perfect_anticorrelation_is_distinct_from_chsh_imperfect_reference
  obtain ⟨emergence, detected, missingBridge, _⟩ :=
    local_emergence_does_not_supply_detector_or_constant_flux_bridge
  obtain ⟨_, scope, _⟩ :=
    calibration_and_prior_quantum_agreement_do_not_close_detection_loophole
  obtain ⟨_, nonlocal⟩ :=
    remote_setting_dependence_does_not_admit_bell_local_factorization
  exact ⟨bell, chsh, bellReference, chshReference, emergence,
    detected, missingBridge, counting.2.1,
    by norm_num [physicalCHSHReadout], scope, nonlocal⟩

end Countermodels

end PhysicsLogic.Framework.DeterministicLocalResponse
