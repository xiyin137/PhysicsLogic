import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.EntropyAndIrreversibility
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Generalized Entropy Balance

Bekenstein 1973 and Hawking 1975 independently use one narrow common
inference. For a selected black-hole process, ordinary entropy outside the
hole and black-hole entropy have separately defined changes. A paper-local
physical calculation establishes that the black-hole entropy change
compensates the negative of the exterior entropy change. Lean then checks
that the sum of the two entropy changes is nonnegative.

This module does not define black holes, horizons, area, temperature,
information, Hawking radiation, matter capture, statistical entropy, or the
coefficient relating entropy to area. Bekenstein's information-loss argument
and Hawking's steady-emission argument remain paper-local calculations.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes

universe uProcess uTheory uWorld uDerivation

/--
Proof-free data identifying one selected entropy-compensation problem.  The
constraint retains the process and both signed entropy changes, but no proof
that compensation or generalized nondecrease holds.
-/
structure GeneralizedEntropyCompensationConstraint
    (Process : Type uProcess) where
  process : Process
  exteriorEntropyChange : Real
  blackHoleEntropyChange : Real

/--
The source-sensitive constraint pairs the common compensation problem with
one typed paper-local derivation.  It does not store a proof that the
derivation obtains or that the shared balance route succeeds.
-/
structure GeneralizedEntropyCompensationDerivationConstraint
    (Process : Type uProcess) (Derivation : Type uDerivation) where
  compensationConstraint : GeneralizedEntropyCompensationConstraint Process
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

/--
The situated phenomenon explained by entropy compensation: at one selected
process, the two signed entropy changes have the displayed combined change.
Whether that change is nonnegative remains a proposition in the explanation
context rather than proof data in this structure.
-/
structure GeneralizedEntropyNondecreasePhenomenon
    (Process : Type uProcess) where
  process : Process
  exteriorEntropyChange : Real
  blackHoleEntropyChange : Real
  generalizedEntropyChange : Real

/--
Proof-free data selected from one generalized-entropy argument.

Besides the selected process, the model retains both entropy-change functions
and all five proposition-valued relation families used by the shared route.
It stores no proof that the process is admissible or that compensation holds.
-/
structure GeneralizedEntropyBalanceModel (Process : Type uProcess) where
  process : Process
  exteriorEntropyChange : Process → Real
  blackHoleEntropyChange : Process → Real
  selectedBlackHoleProcess : Process → Prop
  exteriorEntropyAccountDefined : Process → Prop
  blackHoleEntropyAccountDefined : Process → Prop
  entropyExchangeAcrossHorizon : Process → Prop
  statisticalFluctuationsNegligible : Process → Prop

structure GeneralizedEntropyBalanceTheory
    (Theory : Type uTheory) (Process : Type uProcess) where
  theory : Theory
  model : GeneralizedEntropyBalanceModel Process

structure GeneralizedEntropyBalanceWorld
    (World : Type uWorld) (Process : Type uProcess) where
  world : World
  model : GeneralizedEntropyBalanceModel Process

inductive GeneralizedEntropyBalanceClaim where
  | selectedGeneralizedEntropyBalanceSemantics
  | selectedProcessSetup
  | compensationCalculation
  | compensationInequality
  | routeApplicable
  | generalizedEntropyNondecrease
  | establishedBalance
deriving DecidableEq, Repr

/--
Paper-local theory and world meanings for the selected balance model.
-/
structure GeneralizedEntropyBalanceInterpretation
    (Theory : Type uTheory) (World : Type uWorld)
    (Process : Type uProcess) where
  theoryUsesBalanceModel :
    Theory → GeneralizedEntropyBalanceModel Process → Prop
  balanceModelRepresentsWorld :
    GeneralizedEntropyBalanceModel Process → World → Prop
  theoryClaim :
    Theory →
      GeneralizedEntropyBalanceModel Process →
        GeneralizedEntropyBalanceClaim → Prop
  physicalClaim :
    World →
      GeneralizedEntropyBalanceModel Process →
        GeneralizedEntropyBalanceClaim → Prop

/--
The exact shared semantic boundary. Physical applicability and both entropy
accounts are explicit propositions. The context fixes one selected process
before a model is constructed. Numerical entropy changes remain paper-local
real-valued functions.
-/
structure GeneralizedEntropyBalanceContext (Process : Type uProcess) where
  selectedProcess : Process
  exteriorEntropyChange : Process → Real
  blackHoleEntropyChange : Process → Real
  selectedBlackHoleProcess : Process → Prop
  exteriorEntropyAccountDefined : Process → Prop
  blackHoleEntropyAccountDefined : Process → Prop
  entropyExchangeAcrossHorizon : Process → Prop
  statisticalFluctuationsNegligible : Process → Prop

namespace GeneralizedEntropyBalanceModel

variable {Process : Type uProcess}

/-- The exact compensation constraint selected by this model. -/
def selectedGeneralizedEntropyCompensationConstraint
    (model : GeneralizedEntropyBalanceModel Process) :
    GeneralizedEntropyCompensationConstraint Process where
  process := model.process
  exteriorEntropyChange := model.exteriorEntropyChange model.process
  blackHoleEntropyChange := model.blackHoleEntropyChange model.process

/-- The selected source-sensitive version of the compensation constraint. -/
def selectedGeneralizedEntropyCompensationDerivationConstraint
    (model : GeneralizedEntropyBalanceModel Process)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    GeneralizedEntropyCompensationDerivationConstraint Process Derivation where
  compensationConstraint :=
    model.selectedGeneralizedEntropyCompensationConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

def SelectedProcessSetup
    (model : GeneralizedEntropyBalanceModel Process) : Prop :=
  model.selectedBlackHoleProcess model.process ∧
    model.exteriorEntropyAccountDefined model.process ∧
      model.blackHoleEntropyAccountDefined model.process ∧
        model.entropyExchangeAcrossHorizon model.process ∧
          model.statisticalFluctuationsNegligible model.process

/--
The black-hole contribution compensates any decrease of exterior entropy.
This formulation also permits positive exterior entropy change.
-/
def CompensationInequality
    (model : GeneralizedEntropyBalanceModel Process) : Prop :=
  -model.exteriorEntropyChange model.process ≤
    model.blackHoleEntropyChange model.process

def GeneralizedEntropyChange
    (model : GeneralizedEntropyBalanceModel Process) : Real :=
  model.exteriorEntropyChange model.process +
    model.blackHoleEntropyChange model.process

/-- The exact generalized-entropy phenomenon selected by this model. -/
def selectedGeneralizedEntropyNondecreasePhenomenon
    (model : GeneralizedEntropyBalanceModel Process) :
    GeneralizedEntropyNondecreasePhenomenon Process where
  process := model.process
  exteriorEntropyChange := model.exteriorEntropyChange model.process
  blackHoleEntropyChange := model.blackHoleEntropyChange model.process
  generalizedEntropyChange := model.GeneralizedEntropyChange

/--
The selected generalized-entropy model viewed as a neutral statistical
entropy-change context. Process admissibility retains both the selected
black-hole-process predicate and the actual horizon exchange; account
definition retains both entropy accounts.
-/
def toStatisticalEntropyChangeContext
    (model : GeneralizedEntropyBalanceModel Process) :
    PhysicsLogic.Paradigm.EntropyAndIrreversibility.StatisticalEntropyChangeContext
      Process Real Unit where
  entropyChange := fun process _scope =>
    model.exteriorEntropyChange process +
      model.blackHoleEntropyChange process
  nonnegativeChange := fun change => 0 ≤ change
  admissibleEntropyProcessAt := fun process _scope =>
    model.selectedBlackHoleProcess process ∧
      model.entropyExchangeAcrossHorizon process
  entropyChangeDefinedAt := fun process _scope =>
    model.exteriorEntropyAccountDefined process ∧
      model.blackHoleEntropyAccountDefined process
  statisticalScopeAt := fun process _scope =>
    model.statisticalFluctuationsNegligible process

def GeneralizedEntropyNondecrease
    (model : GeneralizedEntropyBalanceModel Process) : Prop :=
  0 ≤ model.GeneralizedEntropyChange

/--
Direct physical content of one generalized-entropy balance. Unlike the
implication-valued paper calculation, this proposition requires an actual
process setup, the compensation inequality, and the resulting
nondecrease at one model.
-/
def NonvacuousGeneralizedEntropyBalanceAt
    (model : GeneralizedEntropyBalanceModel Process) : Prop :=
  model.SelectedProcessSetup ∧
    model.CompensationInequality ∧
      model.GeneralizedEntropyNondecrease

/--
The output-led generalized balance realizes the foundation's exact pointwise
statistical second-law proposition. This projection uses every physical-scope
clause while adding no mechanism-specific interpretation.
-/
theorem nonvacuous_generalized_entropy_balance_realizes_nonvacuous_statistical_second_law
    (model : GeneralizedEntropyBalanceModel Process)
    (balance : model.NonvacuousGeneralizedEntropyBalanceAt) :
    model.toStatisticalEntropyChangeContext
      |>.NonvacuousStatisticalSecondLawAt model.process () := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨balance.1.1, balance.1.2.2.2.1⟩
  · exact ⟨balance.1.2.1, balance.1.2.2.1⟩
  · exact balance.1.2.2.2.2
  · exact balance.2.2

/--
The paper-local information-theoretic or radiative calculation. Its output is
the exact compensation inequality, not the desired final theorem.
-/
def CompensationCalculation
    (model : GeneralizedEntropyBalanceModel Process) : Prop :=
  model.SelectedProcessSetup →
    model.CompensationInequality

def TechnicalRouteApplicable
    (model : GeneralizedEntropyBalanceModel Process) : Prop :=
  model.SelectedProcessSetup ∧
    model.CompensationCalculation

end GeneralizedEntropyBalanceModel

namespace GeneralizedEntropyBalanceContext

variable
  {Process : Type uProcess}
  (context : GeneralizedEntropyBalanceContext Process)

def modelAt (process : Process) :
    GeneralizedEntropyBalanceModel Process :=
  {
    process := process
    exteriorEntropyChange := context.exteriorEntropyChange
    blackHoleEntropyChange := context.blackHoleEntropyChange
    selectedBlackHoleProcess := context.selectedBlackHoleProcess
    exteriorEntropyAccountDefined := context.exteriorEntropyAccountDefined
    blackHoleEntropyAccountDefined := context.blackHoleEntropyAccountDefined
    entropyExchangeAcrossHorizon := context.entropyExchangeAcrossHorizon
    statisticalFluctuationsNegligible :=
      context.statisticalFluctuationsNegligible
  }

/--
The unique entropy-balance model fixed by the context's selected black-hole
process.
-/
def selectedModel : GeneralizedEntropyBalanceModel Process :=
  context.modelAt context.selectedProcess

/--
The selected model is exactly the context-owned process model, including both
entropy-change functions and all five setup predicates. Selection is not
reconstructed from a candidate model's process field.
-/
def SelectedGeneralizedEntropyBalanceSemanticsAt
    (model : GeneralizedEntropyBalanceModel Process) : Prop :=
  model = context.selectedModel

/--
The inhabited pre-output content of one exactly selected generalized-entropy
model. Compensation, nondecrease, and the paper-local compensation
calculation are deliberately absent.
-/
def SelectedGeneralizedEntropyBalanceSetupAt
    (model : GeneralizedEntropyBalanceModel Process) : Prop :=
  context.SelectedGeneralizedEntropyBalanceSemanticsAt model ∧
    model.SelectedProcessSetup

def SelectedProcessSetupAt
    (_context : GeneralizedEntropyBalanceContext Process)
    (model : GeneralizedEntropyBalanceModel Process) : Prop :=
  model.SelectedProcessSetup

def CompensationInequalityAt
    (_context : GeneralizedEntropyBalanceContext Process)
    (model : GeneralizedEntropyBalanceModel Process) : Prop :=
  model.CompensationInequality

def GeneralizedEntropyChangeAt
    (_context : GeneralizedEntropyBalanceContext Process)
    (model : GeneralizedEntropyBalanceModel Process) : Real :=
  model.GeneralizedEntropyChange

def GeneralizedEntropyNondecreaseAt
    (_context : GeneralizedEntropyBalanceContext Process)
    (model : GeneralizedEntropyBalanceModel Process) : Prop :=
  model.GeneralizedEntropyNondecrease

def CompensationCalculationAt
    (_context : GeneralizedEntropyBalanceContext Process)
    (model : GeneralizedEntropyBalanceModel Process) : Prop :=
  model.CompensationCalculation

def GeneralizedEntropyBalanceRouteApplicableAt
    (model : GeneralizedEntropyBalanceModel Process) : Prop :=
  context.SelectedGeneralizedEntropyBalanceSemanticsAt model ∧
    model.TechnicalRouteApplicable

def EstablishedGeneralizedEntropyBalanceAt
    (model : GeneralizedEntropyBalanceModel Process) : Prop :=
  context.SelectedGeneralizedEntropyBalanceSemanticsAt model ∧
    model.NonvacuousGeneralizedEntropyBalanceAt

/-!
The structural projection stops at the situated generalized-entropy
nondecrease.  Bekenstein's inaccessible-information argument and Hawking's
steady thermal-emission argument remain paper-local realizations of the same
narrow compensation form.
-/
def toStructuralExplanationContext
    (model : GeneralizedEntropyBalanceModel Process) :
    StructuralExplanationContext
      (GeneralizedEntropyBalanceModel Process)
      (GeneralizedEntropyCompensationConstraint Process)
      (GeneralizedEntropyNondecreasePhenomenon Process)
      Process where
  satisfies := fun candidate constraint process =>
    candidate = model ∧
      constraint = model.selectedGeneralizedEntropyCompensationConstraint ∧
        process = model.process ∧
          context.GeneralizedEntropyBalanceRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon process =>
    candidate = model ∧
      phenomenon = model.selectedGeneralizedEntropyNondecreasePhenomenon ∧
        process = model.process ∧
          candidate.SelectedProcessSetup ∧
            candidate.GeneralizedEntropyNondecrease

/-- The complete selected route structurally explains its nondecrease. -/
def DirectStructuralGeneralizedEntropyBalanceExplanationAt
    (model : GeneralizedEntropyBalanceModel Process) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedGeneralizedEntropyNondecreasePhenomenon model.process

/--
The source-sensitive explanation retains the same situated nondecrease while
also requiring one realized paper-local derivation.  Thus a common numerical
balance does not identify body-capture information loss with steady thermal
emission.
-/
def toSourceSensitiveStructuralExplanationContext
    (context : GeneralizedEntropyBalanceContext Process)
    (model : GeneralizedEntropyBalanceModel Process)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (GeneralizedEntropyBalanceModel Process)
      (GeneralizedEntropyCompensationDerivationConstraint Process Derivation)
      (GeneralizedEntropyNondecreasePhenomenon Process)
      Process where
  satisfies := fun candidate constraint process =>
    candidate = model ∧
      constraint =
          model.selectedGeneralizedEntropyCompensationDerivationConstraint
            sourceDerivation derivationObtains ∧
        process = model.process ∧
          derivationObtains sourceDerivation ∧
            context.GeneralizedEntropyBalanceRouteApplicableAt candidate
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

def DirectSourceStructuralGeneralizedEntropyBalanceExplanationAt
    (context : GeneralizedEntropyBalanceContext Process)
    (model : GeneralizedEntropyBalanceModel Process)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains
    model model.selectedGeneralizedEntropyNondecreasePhenomenon model.process

theorem established_balance_iff_selected_nonvacuous_semantics
    (model : GeneralizedEntropyBalanceModel Process) :
    context.EstablishedGeneralizedEntropyBalanceAt model ↔
      context.SelectedGeneralizedEntropyBalanceSemanticsAt model ∧
        model.NonvacuousGeneralizedEntropyBalanceAt :=
  Iff.rfl

def claimHoldsAt
    (model : GeneralizedEntropyBalanceModel Process) :
    GeneralizedEntropyBalanceClaim → Prop
  | .selectedGeneralizedEntropyBalanceSemantics =>
      context.SelectedGeneralizedEntropyBalanceSemanticsAt model
  | .selectedProcessSetup =>
      context.SelectedProcessSetupAt model
  | .compensationCalculation =>
      context.CompensationCalculationAt model
  | .compensationInequality =>
      context.CompensationInequalityAt model
  | .routeApplicable =>
      context.GeneralizedEntropyBalanceRouteApplicableAt model
  | .generalizedEntropyNondecrease =>
      context.GeneralizedEntropyNondecreaseAt model
  | .establishedBalance =>
      context.EstablishedGeneralizedEntropyBalanceAt model

def balanceTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model : GeneralizedEntropyBalanceModel Process) :
    GeneralizedEntropyBalanceTheory Theory Process :=
  ⟨theory, model⟩

def balanceWorldAt
    {World : Type uWorld}
    (world : World)
    (model : GeneralizedEntropyBalanceModel Process) :
    GeneralizedEntropyBalanceWorld World Process :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      GeneralizedEntropyBalanceInterpretation Theory World Process) :
    TheoryModelContext
      (GeneralizedEntropyBalanceWorld World Process)
      (GeneralizedEntropyBalanceTheory Theory Process)
      (GeneralizedEntropyBalanceModel Process)
      GeneralizedEntropyBalanceClaim Unit where
  modelOf model theory :=
    theory.model = model ∧
      context.SelectedGeneralizedEntropyBalanceSetupAt model ∧
        interpretation.theoryUsesBalanceModel theory.theory model
  represents model world _scope :=
    world.model = model ∧
      context.SelectedGeneralizedEntropyBalanceSetupAt model ∧
        interpretation.balanceModelRepresentsWorld model world.world
  modelEntails model claim _scope :=
    context.claimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesBalanceModel theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.balanceModelRepresentsWorld world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      GeneralizedEntropyBalanceInterpretation Theory World Process)
    (theory : Theory) (world : World)
    (model : GeneralizedEntropyBalanceModel Process) : Prop :=
  (context.toTheoryModelContext interpretation
    |>.ModelConclusionsTransferToTheory
      model (balanceTheoryAt theory model) ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound
        model (balanceWorldAt world model) ())

def TheoryModelGroundedGeneralizedEntropyBalanceAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      GeneralizedEntropyBalanceInterpretation Theory World Process)
    (theory : Theory) (world : World)
    (model : GeneralizedEntropyBalanceModel Process) : Prop :=
  context.EstablishedGeneralizedEntropyBalanceAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem inputs_make_generalized_entropy_route_applicable
    {model : GeneralizedEntropyBalanceModel Process}
    (selected :
      context.SelectedGeneralizedEntropyBalanceSemanticsAt model)
    (setup : context.SelectedProcessSetupAt model)
    (calculation : context.CompensationCalculationAt model) :
    context.GeneralizedEntropyBalanceRouteApplicableAt model :=
  ⟨selected, setup, calculation⟩

theorem applicable_route_establishes_generalized_entropy_balance
    {model : GeneralizedEntropyBalanceModel Process}
    (applicable :
      context.GeneralizedEntropyBalanceRouteApplicableAt model) :
    context.EstablishedGeneralizedEntropyBalanceAt model := by
  rcases applicable with ⟨selected, setup, calculation⟩
  have compensation := calculation setup
  have nondecrease : model.GeneralizedEntropyNondecrease := by
    change
      0 ≤ model.exteriorEntropyChange model.process +
        model.blackHoleEntropyChange model.process
    change
      -model.exteriorEntropyChange model.process ≤
        model.blackHoleEntropyChange model.process at compensation
    linarith
  exact
    ⟨selected, setup, compensation, nondecrease⟩

/--
The common compensation route is a satisfied constraint necessitating the
fully situated generalized-entropy nondecrease.
-/
theorem applicable_route_realizes_structural_generalized_entropy_balance_explanation
    {model : GeneralizedEntropyBalanceModel Process}
    (route : context.GeneralizedEntropyBalanceRouteApplicableAt model) :
    context.DirectStructuralGeneralizedEntropyBalanceExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedGeneralizedEntropyCompensationConstraint
        model.selectedGeneralizedEntropyNondecreasePhenomenon model.process
  · exact ⟨rfl, rfl, rfl, route⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedProcess, candidateRoute⟩
    have established :=
      context.applicable_route_establishes_generalized_entropy_balance
        candidateRoute
    exact ⟨rfl, rfl, rfl, established.2.1, established.2.2.2⟩

/-- A realized paper source plus the common route yields source explanation. -/
theorem
    source_derivation_and_applicable_route_realize_source_structural_generalized_entropy_balance_explanation
    {model : GeneralizedEntropyBalanceModel Process}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : context.GeneralizedEntropyBalanceRouteApplicableAt model) :
    context.DirectSourceStructuralGeneralizedEntropyBalanceExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedGeneralizedEntropyCompensationDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedGeneralizedEntropyNondecreasePhenomenon model.process
  · exact ⟨rfl, rfl, rfl, sourceRealized, route⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _constraint, _process, _source, candidateRoute⟩
    rcases candidateRoute with ⟨_selected, setup, calculation⟩
    have compensation := calculation setup
    have nondecrease : candidate.GeneralizedEntropyNondecrease := by
      change
        0 ≤ candidate.exteriorEntropyChange candidate.process +
          candidate.blackHoleEntropyChange candidate.process
      change
        -candidate.exteriorEntropyChange candidate.process ≤
          candidate.blackHoleEntropyChange candidate.process at compensation
      linarith
    exact ⟨rfl, rfl, rfl, setup, nondecrease⟩

theorem source_structural_generalized_entropy_explanation_exposes_derivation
    {model : GeneralizedEntropyBalanceModel Process}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralGeneralizedEntropyBalanceExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

theorem
    source_structural_generalized_entropy_explanation_entails_ordinary_explanation
    {model : GeneralizedEntropyBalanceModel Process}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralGeneralizedEntropyBalanceExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralGeneralizedEntropyBalanceExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact
    context
      |>.applicable_route_realizes_structural_generalized_entropy_balance_explanation
        satisfied.2.2.2.2

/-- Structural explanation exposes setup and the resulting nondecrease. -/
theorem structural_generalized_entropy_explanation_exposes_nondecrease
    {model : GeneralizedEntropyBalanceModel Process}
    (explanation :
      context.DirectStructuralGeneralizedEntropyBalanceExplanationAt model) :
    model.SelectedProcessSetup ∧ model.GeneralizedEntropyNondecrease := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model) model
        model.selectedGeneralizedEntropyNondecreasePhenomenon model.process
          explanation
  exact obtains.2.2.2

theorem established_balance_realizes_structural_generalized_entropy_balance_explanation
    {model : GeneralizedEntropyBalanceModel Process}
    (established : context.EstablishedGeneralizedEntropyBalanceAt model) :
    context.DirectStructuralGeneralizedEntropyBalanceExplanationAt model :=
  context
    |>.applicable_route_realizes_structural_generalized_entropy_balance_explanation
      ⟨established.1, established.2.1, fun _setup => established.2.2.1⟩

/--
An established balance exhibits direct process-local physics. The paper-local
calculation has been applied to an actual setup, so its compensation output
and the checked nondecrease are not merely consequences of a false premise.
-/
theorem established_balance_exhibits_nonvacuous_generalized_entropy_balance
    {model : GeneralizedEntropyBalanceModel Process}
    (established :
      context.EstablishedGeneralizedEntropyBalanceAt model) :
    model.NonvacuousGeneralizedEntropyBalanceAt :=
  established.2

theorem established_balance_exposes_selected_semantics
    {model : GeneralizedEntropyBalanceModel Process}
    (established :
      context.EstablishedGeneralizedEntropyBalanceAt model) :
    context.SelectedGeneralizedEntropyBalanceSemanticsAt model :=
  established.1

theorem established_balance_exposes_setup
    {model : GeneralizedEntropyBalanceModel Process}
    (established :
      context.EstablishedGeneralizedEntropyBalanceAt model) :
    context.SelectedProcessSetupAt model :=
  established.2.1

theorem established_balance_exposes_calculation
    {model : GeneralizedEntropyBalanceModel Process}
    (established :
      context.EstablishedGeneralizedEntropyBalanceAt model) :
    context.CompensationCalculationAt model := by
  intro _setup
  exact established.2.2.1

theorem established_balance_exposes_compensation
    {model : GeneralizedEntropyBalanceModel Process}
    (established :
      context.EstablishedGeneralizedEntropyBalanceAt model) :
    context.CompensationInequalityAt model :=
  established.2.2.1

theorem established_balance_exposes_nondecrease
    {model : GeneralizedEntropyBalanceModel Process}
    (established :
      context.EstablishedGeneralizedEntropyBalanceAt model) :
    context.GeneralizedEntropyNondecreaseAt model :=
  established.2.2.2

theorem established_balance_realizes_nonvacuous_statistical_second_law
    {model : GeneralizedEntropyBalanceModel Process}
    (established :
      context.EstablishedGeneralizedEntropyBalanceAt model) :
    model.toStatisticalEntropyChangeContext
      |>.NonvacuousStatisticalSecondLawAt model.process () :=
  model
    |>.nonvacuous_generalized_entropy_balance_realizes_nonvacuous_statistical_second_law
      established.2

theorem established_balance_exposes_complete_route
    {model : GeneralizedEntropyBalanceModel Process}
    (established :
      context.EstablishedGeneralizedEntropyBalanceAt model) :
    context.GeneralizedEntropyBalanceRouteApplicableAt model :=
  ⟨established.1, established.2.1,
    context.established_balance_exposes_calculation established⟩

theorem established_balance_realizes_every_claim
    {model : GeneralizedEntropyBalanceModel Process}
    (established :
      context.EstablishedGeneralizedEntropyBalanceAt model) :
    ∀ claim, context.claimHoldsAt model claim := by
  have route := context.established_balance_exposes_complete_route established
  intro claim
  cases claim with
  | selectedGeneralizedEntropyBalanceSemantics => exact established.1
  | selectedProcessSetup => exact established.2.1
  | compensationCalculation => exact route.2.2
  | compensationInequality => exact established.2.2.1
  | routeApplicable => exact route
  | generalizedEntropyNondecrease => exact established.2.2.2
  | establishedBalance => exact established

/--
Ground one exactly selected entropy-balance model with an inhabited physical
process setup through explicit theory and world bridges. Claim transfers are
conditional, so no compensation calculation, compensation inequality,
nondecrease, route, or established balance is assumed.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      GeneralizedEntropyBalanceInterpretation Theory World Process)
    {theory : Theory} {world : World}
    {model : GeneralizedEntropyBalanceModel Process}
    (selectedSetup :
      context.SelectedGeneralizedEntropyBalanceSetupAt model)
    (theoryUse : interpretation.theoryUsesBalanceModel theory model)
    (worldRepresentation :
      interpretation.balanceModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.claimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.claimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (balanceTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (balanceWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUse⟩
    · intro claim modelConclusion
      exact ⟨theoryUse, theoryTransfer claim modelConclusion⟩
  · constructor
    · exact ⟨rfl, selectedSetup, worldRepresentation⟩
    · intro claim modelConclusion
      exact ⟨worldRepresentation, physicalTransfer claim modelConclusion⟩

theorem theory_model_grounding_exposes_selected_setup
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      GeneralizedEntropyBalanceInterpretation Theory World Process}
    {theory : Theory} {world : World}
    {model : GeneralizedEntropyBalanceModel Process}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedGeneralizedEntropyBalanceSetupAt model :=
  grounding.1.1.2.1

theorem established_balance_and_grounding_establish_grounded_balance
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      GeneralizedEntropyBalanceInterpretation Theory World Process)
    {theory : Theory} {world : World}
    {model : GeneralizedEntropyBalanceModel Process}
    (established :
      context.EstablishedGeneralizedEntropyBalanceAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedGeneralizedEntropyBalanceAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_balance_exposes_established_balance
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      GeneralizedEntropyBalanceInterpretation Theory World Process)
    {theory : Theory} {world : World}
    {model : GeneralizedEntropyBalanceModel Process}
    (grounded :
      context.TheoryModelGroundedGeneralizedEntropyBalanceAt
        interpretation theory world model) :
    context.EstablishedGeneralizedEntropyBalanceAt model :=
  grounded.1

theorem grounded_balance_exposes_grounding
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      GeneralizedEntropyBalanceInterpretation Theory World Process)
    {theory : Theory} {world : World}
    {model : GeneralizedEntropyBalanceModel Process}
    (grounded :
      context.TheoryModelGroundedGeneralizedEntropyBalanceAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt
      interpretation theory world model :=
  grounded.2

theorem grounded_balance_exposes_complete_technical_route
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      GeneralizedEntropyBalanceInterpretation Theory World Process)
    {theory : Theory} {world : World}
    {model : GeneralizedEntropyBalanceModel Process}
    (grounded :
      context.TheoryModelGroundedGeneralizedEntropyBalanceAt
        interpretation theory world model) :
    context.GeneralizedEntropyBalanceRouteApplicableAt model :=
  context.established_balance_exposes_complete_route grounded.1

theorem grounded_balance_exposes_theory_and_world_bridges
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      GeneralizedEntropyBalanceInterpretation Theory World Process)
    {theory : Theory} {world : World}
    {model : GeneralizedEntropyBalanceModel Process}
    (grounded :
      context.TheoryModelGroundedGeneralizedEntropyBalanceAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt
      interpretation theory world model :=
  grounded.2

theorem grounded_balance_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      GeneralizedEntropyBalanceInterpretation Theory World Process)
    {theory : Theory} {world : World}
    {model : GeneralizedEntropyBalanceModel Process}
    (grounded :
      context.TheoryModelGroundedGeneralizedEntropyBalanceAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (balanceTheoryAt theory model)
          claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (balanceWorldAt world model)
          claim () := by
  intro claim
  have modelClaim :=
    context.established_balance_realizes_every_claim grounded.1 claim
  exact
    ⟨grounded.2.1.2 claim modelClaim,
      grounded.2.2.2 claim modelClaim⟩

namespace Countermodels

theorem setup_does_not_supply_compensation :
    ∃ (context : GeneralizedEntropyBalanceContext Unit)
      (model : GeneralizedEntropyBalanceModel Unit),
      context.SelectedGeneralizedEntropyBalanceSemanticsAt model ∧
        context.SelectedProcessSetupAt model ∧
          ¬context.CompensationInequalityAt model := by
  let context : GeneralizedEntropyBalanceContext Unit :=
    {
      selectedProcess := ()
      exteriorEntropyChange := fun _ => -1
      blackHoleEntropyChange := fun _ => 0
      selectedBlackHoleProcess := fun _ => True
      exteriorEntropyAccountDefined := fun _ => True
      blackHoleEntropyAccountDefined := fun _ => True
      entropyExchangeAcrossHorizon := fun _ => True
      statisticalFluctuationsNegligible := fun _ => True
    }
  let model := context.selectedModel
  refine ⟨context, model, rfl, ?_, ?_⟩
  · exact ⟨trivial, trivial, trivial, trivial, trivial⟩
  · norm_num [
      CompensationInequalityAt,
      GeneralizedEntropyBalanceModel.CompensationInequality,
      model, selectedModel, modelAt, context]

theorem black_hole_entropy_increase_can_be_too_small :
    ∃ (context : GeneralizedEntropyBalanceContext Unit)
      (model : GeneralizedEntropyBalanceModel Unit),
      context.SelectedGeneralizedEntropyBalanceSemanticsAt model ∧
        0 < model.blackHoleEntropyChange model.process ∧
          model.exteriorEntropyChange model.process < 0 ∧
            ¬context.GeneralizedEntropyNondecreaseAt model := by
  let context : GeneralizedEntropyBalanceContext Unit :=
    {
      selectedProcess := ()
      exteriorEntropyChange := fun _ => -2
      blackHoleEntropyChange := fun _ => 1
      selectedBlackHoleProcess := fun _ => True
      exteriorEntropyAccountDefined := fun _ => True
      blackHoleEntropyAccountDefined := fun _ => True
      entropyExchangeAcrossHorizon := fun _ => True
      statisticalFluctuationsNegligible := fun _ => True
    }
  let model := context.selectedModel
  refine ⟨context, model, rfl, ?_, ?_, ?_⟩
  · norm_num [model, selectedModel, modelAt, context]
  · norm_num [model, selectedModel, modelAt, context]
  · norm_num [
      GeneralizedEntropyNondecreaseAt,
      GeneralizedEntropyBalanceModel.GeneralizedEntropyNondecrease,
      GeneralizedEntropyBalanceModel.GeneralizedEntropyChange,
      model, selectedModel, modelAt, context]

theorem generalized_nondecrease_does_not_make_each_term_nondecreasing :
    ∃ (context : GeneralizedEntropyBalanceContext Unit)
      (model : GeneralizedEntropyBalanceModel Unit),
      context.SelectedGeneralizedEntropyBalanceSemanticsAt model ∧
        context.GeneralizedEntropyNondecreaseAt model ∧
          model.exteriorEntropyChange model.process < 0 := by
  let context : GeneralizedEntropyBalanceContext Unit :=
    {
      selectedProcess := ()
      exteriorEntropyChange := fun _ => -1
      blackHoleEntropyChange := fun _ => 2
      selectedBlackHoleProcess := fun _ => True
      exteriorEntropyAccountDefined := fun _ => True
      blackHoleEntropyAccountDefined := fun _ => True
      entropyExchangeAcrossHorizon := fun _ => True
      statisticalFluctuationsNegligible := fun _ => True
    }
  let model := context.selectedModel
  refine ⟨context, model, rfl, ?_, ?_⟩
  · change (0 : Real) ≤ -1 + 2
    norm_num
  · norm_num [model, selectedModel, modelAt, context]

theorem implication_valued_calculation_can_be_vacuous_without_setup :
    ∃ (context : GeneralizedEntropyBalanceContext Unit)
      (model : GeneralizedEntropyBalanceModel Unit),
      context.SelectedGeneralizedEntropyBalanceSemanticsAt model ∧
        context.CompensationCalculationAt model ∧
          ¬context.SelectedProcessSetupAt model := by
  let context : GeneralizedEntropyBalanceContext Unit :=
    {
      selectedProcess := ()
      exteriorEntropyChange := fun _ => -1
      blackHoleEntropyChange := fun _ => 0
      selectedBlackHoleProcess := fun _ => False
      exteriorEntropyAccountDefined := fun _ => True
      blackHoleEntropyAccountDefined := fun _ => True
      entropyExchangeAcrossHorizon := fun _ => True
      statisticalFluctuationsNegligible := fun _ => True
    }
  let model := context.selectedModel
  refine ⟨context, model, rfl, ?_, ?_⟩
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact setup.1

def vacuousCompensationContext :
    GeneralizedEntropyBalanceContext Unit where
  selectedProcess := ()
  exteriorEntropyChange := fun _ => -1
  blackHoleEntropyChange := fun _ => 0
  selectedBlackHoleProcess := fun _ => False
  exteriorEntropyAccountDefined := fun _ => True
  blackHoleEntropyAccountDefined := fun _ => True
  entropyExchangeAcrossHorizon := fun _ => True
  statisticalFluctuationsNegligible := fun _ => True

def vacuousCompensationModel :
    GeneralizedEntropyBalanceModel Unit :=
  vacuousCompensationContext.selectedModel

theorem implication_valued_calculation_without_setup_is_not_directly_nonvacuous :
    vacuousCompensationContext.CompensationCalculationAt
        vacuousCompensationModel ∧
      ¬vacuousCompensationContext.SelectedProcessSetupAt
          vacuousCompensationModel ∧
        ¬vacuousCompensationModel.NonvacuousGeneralizedEntropyBalanceAt := by
  refine ⟨?_, ?_, ?_⟩
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact setup.1
  · intro direct
    exact direct.1.1

theorem completed_balance_does_not_supply_theory_grounding :
    ∃ (context : GeneralizedEntropyBalanceContext Unit)
      (interpretation :
        GeneralizedEntropyBalanceInterpretation Unit Unit Unit)
      (model : GeneralizedEntropyBalanceModel Unit),
      context.EstablishedGeneralizedEntropyBalanceAt model ∧
        ¬context.TheoryModelGroundingAt
          interpretation () () model := by
  let context : GeneralizedEntropyBalanceContext Unit :=
    {
      selectedProcess := ()
      exteriorEntropyChange := fun _ => -1
      blackHoleEntropyChange := fun _ => 1
      selectedBlackHoleProcess := fun _ => True
      exteriorEntropyAccountDefined := fun _ => True
      blackHoleEntropyAccountDefined := fun _ => True
      entropyExchangeAcrossHorizon := fun _ => True
      statisticalFluctuationsNegligible := fun _ => True
    }
  let interpretation :
      GeneralizedEntropyBalanceInterpretation Unit Unit Unit :=
    {
      theoryUsesBalanceModel := fun _ _ => False
      balanceModelRepresentsWorld := fun _ _ => False
      theoryClaim := fun _ _ _ => False
      physicalClaim := fun _ _ _ => False
    }
  let model := context.selectedModel
  have setup : context.SelectedProcessSetupAt model :=
    ⟨trivial, trivial, trivial, trivial, trivial⟩
  have calculation : context.CompensationCalculationAt model := by
    intro _
    norm_num [
      CompensationInequalityAt,
      GeneralizedEntropyBalanceModel.CompensationInequality,
      model, selectedModel, modelAt, context]
  have established :
      context.EstablishedGeneralizedEntropyBalanceAt model :=
    context.applicable_route_establishes_generalized_entropy_balance
      (context.inputs_make_generalized_entropy_route_applicable
        rfl setup calculation)
  refine ⟨context, interpretation, model, established, ?_⟩
  intro grounding
  exact grounding.1.1.2.2

def noEntropyBalanceRoute :
    GeneralizedEntropyBalanceContext Unit where
  selectedProcess := ()
  exteriorEntropyChange := fun _ => -1
  blackHoleEntropyChange := fun _ => 0
  selectedBlackHoleProcess := fun _ => True
  exteriorEntropyAccountDefined := fun _ => True
  blackHoleEntropyAccountDefined := fun _ => True
  entropyExchangeAcrossHorizon := fun _ => True
  statisticalFluctuationsNegligible := fun _ => True

def allEntropyBalanceClaimsDeclaredTrue :
    GeneralizedEntropyBalanceInterpretation Unit Unit Unit where
  theoryUsesBalanceModel := fun _ _ => True
  balanceModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def noEntropyBalanceRouteModel :
    GeneralizedEntropyBalanceModel Unit :=
  noEntropyBalanceRoute.selectedModel

def declaredBalanceClaimsGroundingWithoutTechnicalRoute :
    noEntropyBalanceRoute.TheoryModelGroundingAt
      allEntropyBalanceClaimsDeclaredTrue () ()
        noEntropyBalanceRouteModel := by
  apply
    noEntropyBalanceRoute.theory_model_inputs_establish_grounding
      allEntropyBalanceClaimsDeclaredTrue
  · exact ⟨rfl, trivial, trivial, trivial, trivial, trivial⟩
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_technical_route :
    noEntropyBalanceRoute.TheoryModelGroundingAt
        allEntropyBalanceClaimsDeclaredTrue () ()
          noEntropyBalanceRouteModel ∧
      ¬noEntropyBalanceRoute.GeneralizedEntropyBalanceRouteApplicableAt
        noEntropyBalanceRouteModel := by
  refine ⟨declaredBalanceClaimsGroundingWithoutTechnicalRoute, ?_⟩
  intro applicable
  have compensation := applicable.2.2 applicable.2.1
  norm_num [
    GeneralizedEntropyBalanceModel.CompensationInequality,
    noEntropyBalanceRouteModel, noEntropyBalanceRoute, selectedModel, modelAt]
    at compensation

theorem exact_selection_without_process_setup_cannot_ground_model :
    ¬vacuousCompensationContext.TheoryModelGroundingAt
      allEntropyBalanceClaimsDeclaredTrue () () vacuousCompensationModel := by
  intro grounding
  have selectedSetup :=
    vacuousCompensationContext
      |>.theory_model_grounding_exposes_selected_setup grounding
  exact selectedSetup.2.1

theorem inhabited_process_setup_can_be_grounded_without_balance_outputs :
    noEntropyBalanceRoute.TheoryModelGroundingAt
        allEntropyBalanceClaimsDeclaredTrue () ()
          noEntropyBalanceRouteModel ∧
      noEntropyBalanceRoute.SelectedGeneralizedEntropyBalanceSetupAt
        noEntropyBalanceRouteModel ∧
      ¬noEntropyBalanceRoute.CompensationInequalityAt
        noEntropyBalanceRouteModel ∧
      ¬noEntropyBalanceRoute.EstablishedGeneralizedEntropyBalanceAt
        noEntropyBalanceRouteModel := by
  refine
    ⟨declaredBalanceClaimsGroundingWithoutTechnicalRoute,
      ⟨rfl, trivial, trivial, trivial, trivial, trivial⟩, ?_, ?_⟩
  · norm_num [
      CompensationInequalityAt,
      GeneralizedEntropyBalanceModel.CompensationInequality,
      noEntropyBalanceRouteModel, noEntropyBalanceRoute, selectedModel, modelAt]
  · intro established
    have compensation := established.2.2.1
    norm_num [
      GeneralizedEntropyBalanceModel.CompensationInequality,
      noEntropyBalanceRouteModel, noEntropyBalanceRoute, selectedModel, modelAt]
      at compensation

theorem theory_and_world_balance_claims_do_not_reconstruct_route :
    let model := noEntropyBalanceRoute.selectedModel
    let semantics :=
      noEntropyBalanceRoute.toTheoryModelContext
        allEntropyBalanceClaimsDeclaredTrue
    (∀ claim,
      semantics.theoryEntails
        (balanceTheoryAt () model) claim ()) ∧
      (∀ claim,
        semantics.trueIn
          (balanceWorldAt () model) claim ()) ∧
        ¬noEntropyBalanceRoute.GeneralizedEntropyBalanceRouteApplicableAt
          model := by
  dsimp [
    noEntropyBalanceRoute,
    allEntropyBalanceClaimsDeclaredTrue,
    GeneralizedEntropyBalanceRouteApplicableAt,
    GeneralizedEntropyBalanceModel.TechnicalRouteApplicable,
    GeneralizedEntropyBalanceModel.SelectedProcessSetup,
    SelectedGeneralizedEntropyBalanceSemanticsAt,
    selectedModel,
    modelAt]
  constructor
  · intro claim
    trivial
  · constructor
    · intro claim
      trivial
    · intro route
      have compensation := route.2.2 route.2.1
      norm_num [
        GeneralizedEntropyBalanceModel.CompensationInequality,
        noEntropyBalanceRouteModel, noEntropyBalanceRoute, selectedModel,
        modelAt] at compensation

def selectedSemanticsContext :
    GeneralizedEntropyBalanceContext Bool where
  selectedProcess := false
  exteriorEntropyChange := fun process => if process then 2 else 0
  blackHoleEntropyChange := fun process => if process then 3 else 0
  selectedBlackHoleProcess := fun _ => False
  exteriorEntropyAccountDefined := fun _ => False
  blackHoleEntropyAccountDefined := fun _ => False
  entropyExchangeAcrossHorizon := fun _ => False
  statisticalFluctuationsNegligible := fun _ => False

def selectedSemanticsModel :
    GeneralizedEntropyBalanceModel Bool :=
  selectedSemanticsContext.selectedModel

/--
A zero numerical generalized-entropy change does not realize the foundation
second-law proposition when the process, entropy accounts, exchange, and
statistical scope are all absent.
-/
theorem numerical_nondecrease_without_process_semantics_does_not_realize_statistical_second_law :
    selectedSemanticsContext.SelectedGeneralizedEntropyBalanceSemanticsAt
        selectedSemanticsModel ∧
      selectedSemanticsModel.GeneralizedEntropyNondecrease ∧
        ¬(selectedSemanticsModel.toStatisticalEntropyChangeContext
          |>.NonvacuousStatisticalSecondLawAt
            selectedSemanticsModel.process ()) := by
  refine ⟨rfl, ?_, ?_⟩
  · norm_num [
      GeneralizedEntropyBalanceModel.GeneralizedEntropyNondecrease,
      GeneralizedEntropyBalanceModel.GeneralizedEntropyChange,
      selectedSemanticsModel, selectedSemanticsContext, selectedModel,
      modelAt]
  · intro law
    exact law.1.1

/-!
The direct witness below is separate from the equality-only selected-semantics
audit. Its selected process has a genuine setup, a compensation inequality,
and a zero net generalized-entropy change. Every retained field is chosen so
that mutating it breaks that direct balance route.
-/

def directBalanceContext :
    GeneralizedEntropyBalanceContext Bool where
  selectedProcess := false
  exteriorEntropyChange := fun process => if process then 3 else -1
  blackHoleEntropyChange := fun process => if process then 4 else 1
  selectedBlackHoleProcess := fun process => process = false
  exteriorEntropyAccountDefined := fun process => process = false
  blackHoleEntropyAccountDefined := fun process => process = false
  entropyExchangeAcrossHorizon := fun process => process = false
  statisticalFluctuationsNegligible := fun process => process = false

def directBalanceModel :
    GeneralizedEntropyBalanceModel Bool :=
  directBalanceContext.selectedModel

theorem direct_balance_model_realizes_nonvacuous_generalized_entropy_balance :
    directBalanceModel.NonvacuousGeneralizedEntropyBalanceAt := by
  norm_num [
    GeneralizedEntropyBalanceModel.NonvacuousGeneralizedEntropyBalanceAt,
    GeneralizedEntropyBalanceModel.SelectedProcessSetup,
    GeneralizedEntropyBalanceModel.CompensationInequality,
    GeneralizedEntropyBalanceModel.GeneralizedEntropyNondecrease,
    GeneralizedEntropyBalanceModel.GeneralizedEntropyChange,
    directBalanceModel, directBalanceContext, selectedModel, modelAt]

theorem direct_balance_context_establishes_generalized_entropy_balance :
    directBalanceContext.EstablishedGeneralizedEntropyBalanceAt
      directBalanceModel :=
  ⟨rfl,
    direct_balance_model_realizes_nonvacuous_generalized_entropy_balance⟩

/--
A completed balance and its ordinary structural explanation cannot manufacture
a missing paper-local derivation.  Endpoint equality therefore does not erase
the source distinction represented by the source-sensitive explanation.
-/
theorem
    completed_balance_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    directBalanceContext.EstablishedGeneralizedEntropyBalanceAt
        directBalanceModel ∧
      directBalanceContext.DirectStructuralGeneralizedEntropyBalanceExplanationAt
          directBalanceModel ∧
        ¬directBalanceContext.DirectSourceStructuralGeneralizedEntropyBalanceExplanationAt
          directBalanceModel false
            (fun derivation : Bool => derivation = true) := by
  refine
    ⟨direct_balance_context_establishes_generalized_entropy_balance,
      directBalanceContext
        |>.established_balance_realizes_structural_generalized_entropy_balance_explanation
          direct_balance_context_establishes_generalized_entropy_balance,
      ?_⟩
  intro sourceExplanation
  have sourceRealized :=
    directBalanceContext
      |>.source_structural_generalized_entropy_explanation_exposes_derivation
        sourceExplanation
  exact Bool.noConfusion sourceRealized

inductive DirectGeneralizedEntropyBalanceIndex where
  | process
  | exteriorEntropyChange
  | blackHoleEntropyChange
deriving DecidableEq, Repr

def modelWithChangedDirectGeneralizedEntropyBalanceIndex
    (index : DirectGeneralizedEntropyBalanceIndex) :
    GeneralizedEntropyBalanceModel Bool :=
  match index with
  | .process => { directBalanceModel with process := true }
  | .exteriorEntropyChange =>
      { directBalanceModel with exteriorEntropyChange := fun _ => -2 }
  | .blackHoleEntropyChange =>
      { directBalanceModel with blackHoleEntropyChange := fun _ => 0 }

inductive DirectGeneralizedEntropyBalanceRelation where
  | selectedBlackHoleProcess
  | exteriorEntropyAccountDefined
  | blackHoleEntropyAccountDefined
  | entropyExchangeAcrossHorizon
  | statisticalFluctuationsNegligible
deriving DecidableEq, Repr

def modelWithChangedDirectGeneralizedEntropyBalanceRelation
    (relation : DirectGeneralizedEntropyBalanceRelation) :
    GeneralizedEntropyBalanceModel Bool :=
  match relation with
  | .selectedBlackHoleProcess =>
      { directBalanceModel with selectedBlackHoleProcess := fun _ => False }
  | .exteriorEntropyAccountDefined =>
      { directBalanceModel with
          exteriorEntropyAccountDefined := fun _ => False }
  | .blackHoleEntropyAccountDefined =>
      { directBalanceModel with
          blackHoleEntropyAccountDefined := fun _ => False }
  | .entropyExchangeAcrossHorizon =>
      { directBalanceModel with
          entropyExchangeAcrossHorizon := fun _ => False }
  | .statisticalFluctuationsNegligible =>
      { directBalanceModel with
          statisticalFluctuationsNegligible := fun _ => False }

theorem all_three_generalized_entropy_indices_change_direct_balance_semantics :
    directBalanceModel.NonvacuousGeneralizedEntropyBalanceAt ∧
      ∀ index,
        ¬(modelWithChangedDirectGeneralizedEntropyBalanceIndex index
          |>.NonvacuousGeneralizedEntropyBalanceAt) := by
  constructor
  · exact direct_balance_model_realizes_nonvacuous_generalized_entropy_balance
  · intro index
    cases index <;>
      norm_num [
        modelWithChangedDirectGeneralizedEntropyBalanceIndex,
        GeneralizedEntropyBalanceModel.NonvacuousGeneralizedEntropyBalanceAt,
        GeneralizedEntropyBalanceModel.SelectedProcessSetup,
        GeneralizedEntropyBalanceModel.CompensationInequality,
        GeneralizedEntropyBalanceModel.GeneralizedEntropyNondecrease,
        GeneralizedEntropyBalanceModel.GeneralizedEntropyChange,
        directBalanceModel, directBalanceContext, selectedModel, modelAt]

theorem all_five_generalized_entropy_relations_change_direct_balance_semantics :
    directBalanceModel.NonvacuousGeneralizedEntropyBalanceAt ∧
      ∀ relation,
        ¬(modelWithChangedDirectGeneralizedEntropyBalanceRelation relation
          |>.NonvacuousGeneralizedEntropyBalanceAt) := by
  constructor
  · exact direct_balance_model_realizes_nonvacuous_generalized_entropy_balance
  · intro relation
    cases relation <;>
      norm_num [
        modelWithChangedDirectGeneralizedEntropyBalanceRelation,
        GeneralizedEntropyBalanceModel.NonvacuousGeneralizedEntropyBalanceAt,
        GeneralizedEntropyBalanceModel.SelectedProcessSetup,
        GeneralizedEntropyBalanceModel.CompensationInequality,
        GeneralizedEntropyBalanceModel.GeneralizedEntropyNondecrease,
        GeneralizedEntropyBalanceModel.GeneralizedEntropyChange,
        directBalanceModel, directBalanceContext, selectedModel, modelAt]

def changedProcessModel :
    GeneralizedEntropyBalanceModel Bool :=
  { selectedSemanticsModel with process := true }

def changedExteriorEntropyChangeModel :
    GeneralizedEntropyBalanceModel Bool :=
  { selectedSemanticsModel with exteriorEntropyChange := fun _ => 1 }

def changedBlackHoleEntropyChangeModel :
    GeneralizedEntropyBalanceModel Bool :=
  { selectedSemanticsModel with blackHoleEntropyChange := fun _ => 1 }

def changedSelectedBlackHoleProcessModel :
    GeneralizedEntropyBalanceModel Bool :=
  { selectedSemanticsModel with selectedBlackHoleProcess := fun _ => True }

def changedExteriorEntropyAccountModel :
    GeneralizedEntropyBalanceModel Bool :=
  {
    selectedSemanticsModel with
    exteriorEntropyAccountDefined := fun _ => True
  }

def changedBlackHoleEntropyAccountModel :
    GeneralizedEntropyBalanceModel Bool :=
  {
    selectedSemanticsModel with
    blackHoleEntropyAccountDefined := fun _ => True
  }

def changedEntropyExchangeModel :
    GeneralizedEntropyBalanceModel Bool :=
  {
    selectedSemanticsModel with
    entropyExchangeAcrossHorizon := fun _ => True
  }

def changedStatisticalFluctuationsModel :
    GeneralizedEntropyBalanceModel Bool :=
  {
    selectedSemanticsModel with
    statisticalFluctuationsNegligible := fun _ => True
  }

theorem selected_generalized_entropy_balance_indices_are_distinct :
    selectedSemanticsContext.SelectedGeneralizedEntropyBalanceSemanticsAt
        selectedSemanticsModel ∧
      ¬selectedSemanticsContext.SelectedGeneralizedEntropyBalanceSemanticsAt
        changedProcessModel := by
  refine ⟨rfl, ?_⟩
  intro selected
  have changed := congrArg (fun model => model.process) selected
  simp [
    changedProcessModel, selectedSemanticsModel,
    selectedSemanticsContext, selectedModel, modelAt] at changed

theorem
    selected_generalized_entropy_balance_relations_are_not_semantically_inert :
    (¬(selectedSemanticsContext
        |>.SelectedGeneralizedEntropyBalanceSemanticsAt
          changedExteriorEntropyChangeModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedGeneralizedEntropyBalanceSemanticsAt
          changedBlackHoleEntropyChangeModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedGeneralizedEntropyBalanceSemanticsAt
          changedSelectedBlackHoleProcessModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedGeneralizedEntropyBalanceSemanticsAt
          changedExteriorEntropyAccountModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedGeneralizedEntropyBalanceSemanticsAt
          changedBlackHoleEntropyAccountModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedGeneralizedEntropyBalanceSemanticsAt
          changedEntropyExchangeModel)) ∧
      ¬(selectedSemanticsContext
        |>.SelectedGeneralizedEntropyBalanceSemanticsAt
          changedStatisticalFluctuationsModel) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have atFalse :=
      congrArg (fun model => model.exteriorEntropyChange false) selected
    norm_num [
      changedExteriorEntropyChangeModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg (fun model => model.blackHoleEntropyChange false) selected
    norm_num [
      changedBlackHoleEntropyChangeModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg (fun model => model.selectedBlackHoleProcess false) selected
    simp [
      changedSelectedBlackHoleProcessModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.exteriorEntropyAccountDefined false)
        selected
    simp [
      changedExteriorEntropyAccountModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.blackHoleEntropyAccountDefined false)
        selected
    simp [
      changedBlackHoleEntropyAccountModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.entropyExchangeAcrossHorizon false)
        selected
    simp [
      changedEntropyExchangeModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse
  · intro selected
    have atFalse :=
      congrArg
        (fun model => model.statisticalFluctuationsNegligible false)
        selected
    simp [
      changedStatisticalFluctuationsModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at atFalse

theorem
    selected_generalized_entropy_balance_indices_and_relations_are_not_semantically_inert :
    (selectedSemanticsContext.SelectedGeneralizedEntropyBalanceSemanticsAt
        selectedSemanticsModel ∧
      ¬selectedSemanticsContext.SelectedGeneralizedEntropyBalanceSemanticsAt
        changedProcessModel) ∧
    ((¬(selectedSemanticsContext
        |>.SelectedGeneralizedEntropyBalanceSemanticsAt
          changedExteriorEntropyChangeModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedGeneralizedEntropyBalanceSemanticsAt
          changedBlackHoleEntropyChangeModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedGeneralizedEntropyBalanceSemanticsAt
          changedSelectedBlackHoleProcessModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedGeneralizedEntropyBalanceSemanticsAt
          changedExteriorEntropyAccountModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedGeneralizedEntropyBalanceSemanticsAt
          changedBlackHoleEntropyAccountModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedGeneralizedEntropyBalanceSemanticsAt
          changedEntropyExchangeModel)) ∧
      ¬(selectedSemanticsContext
        |>.SelectedGeneralizedEntropyBalanceSemanticsAt
          changedStatisticalFluctuationsModel)) :=
  ⟨selected_generalized_entropy_balance_indices_are_distinct,
    selected_generalized_entropy_balance_relations_are_not_semantically_inert⟩


noncomputable section

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalGeneralizedEntropySource where
  | bekenstein1973InformationCapture
  | hawking1975ThermalEmission
deriving DecidableEq, Repr

inductive PhysicalGeneralizedEntropyMechanism where
  | finiteRadiusInaccessibleInformation
  | greybodyWeightedSteadyRadiation
deriving DecidableEq, Repr

inductive PhysicalEntropyAreaConvention where
  | bekensteinRationalizedArea
  | hawkingHorizonArea
deriving DecidableEq, Repr

inductive PhysicalGeneralizedEntropyClaim where
  | controlledGeneralizedEntropyBalanceEstablished
  | bekensteinOneBitCoefficientExactlyDerived
  | bekensteinCharacteristicTemperatureRadiates
  | generalizedLawControlsDominantFluctuations
  | hawkingEmissionPreservesHorizonArea
  | heuristicPairPictureDerivesThermalSpectrum
  | semiclassicalTheoryResolvesPlanckEndpoint
  | generalizedBalanceProvesUnitaryEvaporation
  | generalizedBalanceCountsMicroscopicStates
deriving DecidableEq, Repr

def physicalBekensteinCaptureBalanceContext :
    GeneralizedEntropyBalanceContext Unit where
  selectedProcess := ()
  exteriorEntropyChange := fun _ => -Real.log 2
  blackHoleEntropyChange := fun _ => Real.log 2
  selectedBlackHoleProcess := fun _ => True
  exteriorEntropyAccountDefined := fun _ => True
  blackHoleEntropyAccountDefined := fun _ => True
  entropyExchangeAcrossHorizon := fun _ => True
  statisticalFluctuationsNegligible := fun _ => True

def physicalBekensteinCaptureBalanceModel :
    GeneralizedEntropyBalanceModel Unit :=
  physicalBekensteinCaptureBalanceContext.selectedModel

def physicalHawkingEmissionBalanceContext :
    GeneralizedEntropyBalanceContext Unit where
  selectedProcess := ()
  exteriorEntropyChange := fun _ => 2
  blackHoleEntropyChange := fun _ => -1
  selectedBlackHoleProcess := fun _ => True
  exteriorEntropyAccountDefined := fun _ => True
  blackHoleEntropyAccountDefined := fun _ => True
  entropyExchangeAcrossHorizon := fun _ => True
  statisticalFluctuationsNegligible := fun _ => True

def physicalHawkingEmissionBalanceModel :
    GeneralizedEntropyBalanceModel Unit :=
  physicalHawkingEmissionBalanceContext.selectedModel

def physicalBekensteinFluctuationBalanceContext :
    GeneralizedEntropyBalanceContext Unit where
  selectedProcess := ()
  exteriorEntropyChange := fun _ => -2 * Real.log 2
  blackHoleEntropyChange := fun _ => Real.log 2
  selectedBlackHoleProcess := fun _ => True
  exteriorEntropyAccountDefined := fun _ => True
  blackHoleEntropyAccountDefined := fun _ => True
  entropyExchangeAcrossHorizon := fun _ => True
  statisticalFluctuationsNegligible := fun _ => False

def physicalBekensteinFluctuationBalanceModel :
    GeneralizedEntropyBalanceModel Unit :=
  physicalBekensteinFluctuationBalanceContext.selectedModel

structure PhysicalGeneralizedEntropyReadout where
  source : PhysicalGeneralizedEntropySource
  mechanism : PhysicalGeneralizedEntropyMechanism
  areaConvention : PhysicalEntropyAreaConvention
  balanceModel : GeneralizedEntropyBalanceModel Unit
  planckArea : Real
  planckMass : Real
  horizonAreaBefore : Real
  horizonAreaAfter : Real
  rationalizedAreaBefore : Real
  rationalizedAreaAfter : Real
  particleRestMass : Real
  particleProperRadius : Real
  minimumRationalizedAreaIncrease : Real
  areaEntropyCoefficient : Real
  blackHoleEntropyBefore : Real
  blackHoleEntropyAfter : Real
  exteriorEntropyBefore : Real
  exteriorEntropyAfter : Real
  blackHoleEntropyChange : Real
  exteriorEntropyChange : Real
  generalizedEntropyChange : Real
  oneBitEntropy : Real
  surfaceGravity : Real
  radiationTemperature : Real
  characteristicTemperature : Real
  selectedFrequency : Real
  greybodyAbsorptionFraction : Real
  thermalOccupation : Real
  outgoingEnergyFlux : Real
  inwardEnergyFlux : Real
  massBefore : Real
  massAfter : Real
  outsideEntropyAccountDefined : Bool
  horizonEntropyAccountDefined : Bool
  horizonExchangeEstablished : Bool
  statisticalFluctuationsNegligible : Bool
  fluctuationDominated : Bool
  finiteParticleRadiusRetained : Bool
  captureInformationLossEstablished : Bool
  oneBitMatchingUsed : Bool
  oneBitCoefficientApproximate : Bool
  areaCoefficientExactlyEstablished : Bool
  characteristicTemperatureDefined : Bool
  characteristicTemperatureIsPhysicalRadiatingTemperature : Bool
  steadyThermalEmissionEstablished : Bool
  thermalSpectrumCalculated : Bool
  greybodyFactorIncluded : Bool
  negativeHorizonEnergyFluxEstablished : Bool
  horizonAreaDecreases : Bool
  classicalAreaMonotonicityApplied : Bool
  generalizedLawAbsolute : Bool
  semiclassicalRegimeControlled : Bool
  planckEndpointResolved : Bool
  evaporationEndpointExpected : Bool
  evaporationEndpointProved : Bool
  heuristicPairPictureUsedAsDerivation : Bool
  unitaryEvaporationEstablished : Bool
  microscopicStateCountingEstablished : Bool

def physicalBekenstein1973CaptureReadout :
    PhysicalGeneralizedEntropyReadout where
  source := .bekenstein1973InformationCapture
  mechanism := .finiteRadiusInaccessibleInformation
  areaConvention := .bekensteinRationalizedArea
  balanceModel := physicalBekensteinCaptureBalanceModel
  planckArea := 1
  planckMass := 1
  horizonAreaBefore := 8 * Real.pi
  horizonAreaAfter := 16 * Real.pi
  rationalizedAreaBefore := 2
  rationalizedAreaAfter := 4
  particleRestMass := 1
  particleProperRadius := 1
  minimumRationalizedAreaIncrease := 2
  areaEntropyCoefficient := (1 / 2 : Real) * Real.log 2
  blackHoleEntropyBefore := Real.log 2
  blackHoleEntropyAfter := 2 * Real.log 2
  exteriorEntropyBefore := 2 * Real.log 2
  exteriorEntropyAfter := Real.log 2
  blackHoleEntropyChange := Real.log 2
  exteriorEntropyChange := -Real.log 2
  generalizedEntropyChange := 0
  oneBitEntropy := Real.log 2
  surfaceGravity := 0
  radiationTemperature := 0
  characteristicTemperature := 1
  selectedFrequency := 0
  greybodyAbsorptionFraction := 0
  thermalOccupation := 0
  outgoingEnergyFlux := 0
  inwardEnergyFlux := 0
  massBefore := 3
  massAfter := 4
  outsideEntropyAccountDefined := true
  horizonEntropyAccountDefined := true
  horizonExchangeEstablished := true
  statisticalFluctuationsNegligible := true
  fluctuationDominated := false
  finiteParticleRadiusRetained := true
  captureInformationLossEstablished := true
  oneBitMatchingUsed := true
  oneBitCoefficientApproximate := true
  areaCoefficientExactlyEstablished := false
  characteristicTemperatureDefined := true
  characteristicTemperatureIsPhysicalRadiatingTemperature := false
  steadyThermalEmissionEstablished := false
  thermalSpectrumCalculated := false
  greybodyFactorIncluded := false
  negativeHorizonEnergyFluxEstablished := false
  horizonAreaDecreases := false
  classicalAreaMonotonicityApplied := true
  generalizedLawAbsolute := false
  semiclassicalRegimeControlled := true
  planckEndpointResolved := false
  evaporationEndpointExpected := false
  evaporationEndpointProved := false
  heuristicPairPictureUsedAsDerivation := false
  unitaryEvaporationEstablished := false
  microscopicStateCountingEstablished := false

def physicalHawking1975EmissionReadout :
    PhysicalGeneralizedEntropyReadout :=
  { physicalBekenstein1973CaptureReadout with
    source := .hawking1975ThermalEmission
    mechanism := .greybodyWeightedSteadyRadiation
    areaConvention := .hawkingHorizonArea
    balanceModel := physicalHawkingEmissionBalanceModel
    horizonAreaBefore := 8
    horizonAreaAfter := 4
    rationalizedAreaBefore := 0
    rationalizedAreaAfter := 0
    particleRestMass := 0
    particleProperRadius := 0
    minimumRationalizedAreaIncrease := 0
    areaEntropyCoefficient := 1 / 4
    blackHoleEntropyBefore := 2
    blackHoleEntropyAfter := 1
    exteriorEntropyBefore := 1
    exteriorEntropyAfter := 3
    blackHoleEntropyChange := -1
    exteriorEntropyChange := 2
    generalizedEntropyChange := 1
    oneBitEntropy := 0
    surfaceGravity := 2 * Real.pi
    radiationTemperature := 1
    characteristicTemperature := 1
    selectedFrequency := 1
    greybodyAbsorptionFraction := 1 / 2
    thermalOccupation := (1 / 2 : Real) / (Real.exp 1 - 1)
    outgoingEnergyFlux := 1
    inwardEnergyFlux := -1
    massBefore := 4
    massAfter := 3
    finiteParticleRadiusRetained := false
    captureInformationLossEstablished := false
    oneBitMatchingUsed := false
    oneBitCoefficientApproximate := false
    areaCoefficientExactlyEstablished := true
    characteristicTemperatureIsPhysicalRadiatingTemperature := true
    steadyThermalEmissionEstablished := true
    thermalSpectrumCalculated := true
    greybodyFactorIncluded := true
    negativeHorizonEnergyFluxEstablished := true
    horizonAreaDecreases := true
    classicalAreaMonotonicityApplied := false
    evaporationEndpointExpected := true }

def physicalBekenstein1973FluctuationReadout :
    PhysicalGeneralizedEntropyReadout :=
  { physicalBekenstein1973CaptureReadout with
    balanceModel := physicalBekensteinFluctuationBalanceModel
    exteriorEntropyAfter := 0
    exteriorEntropyChange := -2 * Real.log 2
    generalizedEntropyChange := -Real.log 2
    statisticalFluctuationsNegligible := false
    fluctuationDominated := true }

def physicalHawking1975PlanckEndpointReadout :
    PhysicalGeneralizedEntropyReadout :=
  { physicalHawking1975EmissionReadout with
    massBefore := 2
    massAfter := 1
    semiclassicalRegimeControlled := false }

def PhysicalControlledGeneralizedEntropyBalanceAt
    (readout : PhysicalGeneralizedEntropyReadout) : Prop :=
  readout.balanceModel.NonvacuousGeneralizedEntropyBalanceAt ∧
    0 < readout.planckArea ∧
      0 < readout.planckMass ∧
        readout.outsideEntropyAccountDefined = true ∧
          readout.horizonEntropyAccountDefined = true ∧
            readout.horizonExchangeEstablished = true ∧
              readout.statisticalFluctuationsNegligible = true ∧
                readout.fluctuationDominated = false ∧
                  readout.generalizedLawAbsolute = false ∧
                    readout.balanceModel.exteriorEntropyChange () =
                        readout.exteriorEntropyChange ∧
                      readout.balanceModel.blackHoleEntropyChange () =
                          readout.blackHoleEntropyChange ∧
                        readout.exteriorEntropyChange =
                            readout.exteriorEntropyAfter -
                              readout.exteriorEntropyBefore ∧
                          readout.blackHoleEntropyChange =
                              readout.blackHoleEntropyAfter -
                                readout.blackHoleEntropyBefore ∧
                            readout.generalizedEntropyChange =
                                readout.exteriorEntropyChange +
                                  readout.blackHoleEntropyChange ∧
                              0 ≤ readout.generalizedEntropyChange ∧
                                readout.semiclassicalRegimeControlled = true ∧
                                  readout.planckEndpointResolved = false ∧
                                    readout.unitaryEvaporationEstablished =
                                        false ∧
                                      readout.microscopicStateCountingEstablished =
                                        false

def PhysicalBekensteinCaptureBalanceAt
    (readout : PhysicalGeneralizedEntropyReadout) : Prop :=
  PhysicalControlledGeneralizedEntropyBalanceAt readout ∧
    readout.source = .bekenstein1973InformationCapture ∧
      readout.mechanism = .finiteRadiusInaccessibleInformation ∧
        readout.areaConvention = .bekensteinRationalizedArea ∧
          readout.horizonAreaBefore =
              4 * Real.pi * readout.rationalizedAreaBefore ∧
            readout.horizonAreaAfter =
                4 * Real.pi * readout.rationalizedAreaAfter ∧
              0 < readout.particleRestMass ∧
                0 < readout.particleProperRadius ∧
                  readout.minimumRationalizedAreaIncrease =
                      2 * readout.particleRestMass *
                        readout.particleProperRadius ∧
                    readout.rationalizedAreaAfter -
                        readout.rationalizedAreaBefore =
                          readout.minimumRationalizedAreaIncrease ∧
                      readout.areaEntropyCoefficient =
                          (1 / 2 : Real) * Real.log 2 ∧
                        readout.blackHoleEntropyBefore =
                            readout.areaEntropyCoefficient *
                              readout.rationalizedAreaBefore /
                                readout.planckArea ∧
                          readout.blackHoleEntropyAfter =
                              readout.areaEntropyCoefficient *
                                readout.rationalizedAreaAfter /
                                  readout.planckArea ∧
                            readout.oneBitEntropy = Real.log 2 ∧
                              0 < readout.oneBitEntropy ∧
                                readout.blackHoleEntropyChange =
                                    readout.oneBitEntropy ∧
                                  readout.exteriorEntropyChange =
                                      -readout.oneBitEntropy ∧
                                    readout.finiteParticleRadiusRetained =
                                        true ∧
                                      readout.captureInformationLossEstablished =
                                          true ∧
                                        readout.oneBitMatchingUsed = true ∧
                                          readout.oneBitCoefficientApproximate =
                                              true ∧
                                            readout.areaCoefficientExactlyEstablished =
                                                false ∧
                                              readout.characteristicTemperatureDefined =
                                                  true ∧
                                                readout.characteristicTemperatureIsPhysicalRadiatingTemperature =
                                                    false ∧
                                                  readout.steadyThermalEmissionEstablished =
                                                      false

def PhysicalHawkingThermalEmissionBalanceAt
    (readout : PhysicalGeneralizedEntropyReadout) : Prop :=
  PhysicalControlledGeneralizedEntropyBalanceAt readout ∧
    readout.source = .hawking1975ThermalEmission ∧
      readout.mechanism = .greybodyWeightedSteadyRadiation ∧
        readout.areaConvention = .hawkingHorizonArea ∧
          readout.areaEntropyCoefficient = 1 / 4 ∧
            readout.blackHoleEntropyBefore =
                readout.horizonAreaBefore / 4 ∧
              readout.blackHoleEntropyAfter =
                  readout.horizonAreaAfter / 4 ∧
                readout.horizonAreaAfter < readout.horizonAreaBefore ∧
                  readout.blackHoleEntropyChange =
                      (readout.horizonAreaAfter -
                        readout.horizonAreaBefore) / 4 ∧
                    readout.blackHoleEntropyChange < 0 ∧
                      0 < readout.exteriorEntropyChange ∧
                        0 < readout.surfaceGravity ∧
                          readout.radiationTemperature =
                              readout.surfaceGravity / (2 * Real.pi) ∧
                            0 < readout.radiationTemperature ∧
                              0 < readout.selectedFrequency ∧
                                0 < readout.greybodyAbsorptionFraction ∧
                                  readout.greybodyAbsorptionFraction ≤ 1 ∧
                                    readout.thermalOccupation =
                                        readout.greybodyAbsorptionFraction /
                                          (Real.exp
                                              (2 * Real.pi *
                                                readout.selectedFrequency /
                                                  readout.surfaceGravity) -
                                            1) ∧
                                      0 < readout.outgoingEnergyFlux ∧
                                        readout.inwardEnergyFlux =
                                            -readout.outgoingEnergyFlux ∧
                                          readout.massAfter =
                                              readout.massBefore -
                                                readout.outgoingEnergyFlux ∧
                                            readout.planckMass <
                                                readout.massAfter ∧
                                              readout.areaCoefficientExactlyEstablished =
                                                  true ∧
                                                readout.characteristicTemperatureIsPhysicalRadiatingTemperature =
                                                    true ∧
                                                  readout.steadyThermalEmissionEstablished =
                                                      true ∧
                                                    readout.thermalSpectrumCalculated =
                                                        true ∧
                                                      readout.greybodyFactorIncluded =
                                                          true ∧
                                                        readout.negativeHorizonEnergyFluxEstablished =
                                                            true ∧
                                                          readout.horizonAreaDecreases =
                                                              true ∧
                                                            readout.classicalAreaMonotonicityApplied =
                                                                false ∧
                                                              readout.heuristicPairPictureUsedAsDerivation =
                                                                  false

def PhysicalBekensteinFluctuationLimitationAt
    (readout : PhysicalGeneralizedEntropyReadout) : Prop :=
  readout.source = .bekenstein1973InformationCapture ∧
    readout.mechanism = .finiteRadiusInaccessibleInformation ∧
      readout.statisticalFluctuationsNegligible = false ∧
        readout.fluctuationDominated = true ∧
          ¬readout.balanceModel.SelectedProcessSetup ∧
            readout.balanceModel.exteriorEntropyChange () =
                readout.exteriorEntropyChange ∧
              readout.balanceModel.blackHoleEntropyChange () =
                  readout.blackHoleEntropyChange ∧
                readout.generalizedEntropyChange =
                    readout.exteriorEntropyChange +
                      readout.blackHoleEntropyChange ∧
                  readout.generalizedEntropyChange < 0 ∧
                    readout.generalizedLawAbsolute = false

def PhysicalHawkingPlanckEndpointLimitationAt
    (readout : PhysicalGeneralizedEntropyReadout) : Prop :=
  readout.source = .hawking1975ThermalEmission ∧
    readout.mechanism = .greybodyWeightedSteadyRadiation ∧
      0 < readout.planckMass ∧
        readout.massAfter = readout.planckMass ∧
          readout.semiclassicalRegimeControlled = false ∧
            readout.planckEndpointResolved = false ∧
              readout.evaporationEndpointExpected = true ∧
                readout.evaporationEndpointProved = false ∧
                  readout.unitaryEvaporationEstablished = false

def physicalGeneralizedEntropyPossibility :
    PossibilityStatusContext
      PhysicalGeneralizedEntropyClaim PhysicalGeneralizedEntropySource where
  consideredPossibleAt := fun _ _ => True

def physicalGeneralizedEntropyEstablishment :
    EstablishmentStatusContext
      PhysicalGeneralizedEntropyClaim PhysicalGeneralizedEntropySource where
  establishedAt := fun claim _ =>
    claim = .controlledGeneralizedEntropyBalanceEstablished

def physicalExteriorEntropyAccountMissingControl :=
  { physicalBekenstein1973CaptureReadout with
    outsideEntropyAccountDefined := false }
def physicalHorizonEntropyAccountMissingControl :=
  { physicalBekenstein1973CaptureReadout with
    horizonEntropyAccountDefined := false }
def physicalHorizonEntropyExchangeMissingControl :=
  { physicalBekenstein1973CaptureReadout with
    horizonExchangeEstablished := false }
def physicalStatisticalScopeErasedControl :=
  { physicalBekenstein1973CaptureReadout with
    statisticalFluctuationsNegligible := false }
def physicalGeneralizedLawClaimedAbsoluteControl :=
  { physicalBekenstein1973CaptureReadout with
    generalizedLawAbsolute := true }
def physicalBekensteinRadiusErasedControl :=
  { physicalBekenstein1973CaptureReadout with
    particleProperRadius := 0 }
def physicalBekensteinMinimumAreaWrongControl :=
  { physicalBekenstein1973CaptureReadout with
    minimumRationalizedAreaIncrease := 1 }
def physicalBekensteinAreaConventionWrongControl :=
  { physicalBekenstein1973CaptureReadout with
    areaConvention := .hawkingHorizonArea }
def physicalBekensteinAreaCoefficientWrongControl :=
  { physicalBekenstein1973CaptureReadout with
    areaEntropyCoefficient := 1 / 4 }
def physicalBekensteinCoefficientClaimedExactControl :=
  { physicalBekenstein1973CaptureReadout with
    areaCoefficientExactlyEstablished := true }
def physicalBekensteinCharacteristicClaimedRadiatingControl :=
  { physicalBekenstein1973CaptureReadout with
    characteristicTemperatureIsPhysicalRadiatingTemperature := true }
def physicalBekensteinExteriorEntropySignWrongControl :=
  { physicalBekenstein1973CaptureReadout with
    exteriorEntropyChange := Real.log 2 }
def physicalBekensteinOneBitErasedControl :=
  { physicalBekenstein1973CaptureReadout with
    oneBitEntropy := 0 }
def physicalHawkingAreaCoefficientWrongControl :=
  { physicalHawking1975EmissionReadout with
    areaEntropyCoefficient := 1 / 2 }
def physicalHawkingAreaIncreaseClaimedControl :=
  { physicalHawking1975EmissionReadout with
    horizonAreaDecreases := false }
def physicalHawkingTemperatureNormalizationWrongControl :=
  { physicalHawking1975EmissionReadout with
    radiationTemperature := 2 }
def physicalHawkingGreybodyErasedControl :=
  { physicalHawking1975EmissionReadout with
    greybodyAbsorptionFraction := 1 }
def physicalHawkingOccupationWrongControl :=
  { physicalHawking1975EmissionReadout with
    thermalOccupation := 0 }
def physicalHawkingInwardFluxSignWrongControl :=
  { physicalHawking1975EmissionReadout with
    inwardEnergyFlux := 1 }
def physicalHawkingExteriorEntropySignWrongControl :=
  { physicalHawking1975EmissionReadout with
    exteriorEntropyChange := -2 }
def physicalHawkingPairPictureClaimedDerivationControl :=
  { physicalHawking1975EmissionReadout with
    heuristicPairPictureUsedAsDerivation := true }
def physicalHawkingClassicalAreaTheoremMisappliedControl :=
  { physicalHawking1975EmissionReadout with
    classicalAreaMonotonicityApplied := true }
def physicalHawkingPlanckRegimeClaimedControlledControl :=
  { physicalHawking1975PlanckEndpointReadout with
    semiclassicalRegimeControlled := true }
def physicalHawkingPlanckEndpointClaimedResolvedControl :=
  { physicalHawking1975PlanckEndpointReadout with
    planckEndpointResolved := true }
def physicalHawkingEvaporationClaimedProvedControl :=
  { physicalHawking1975PlanckEndpointReadout with
    evaporationEndpointProved := true }
def physicalGeneralizedEntropyUnitarityClaimedControl :=
  { physicalHawking1975EmissionReadout with
    unitaryEvaporationEstablished := true }
def physicalGeneralizedEntropyMicrostatesClaimedControl :=
  { physicalHawking1975EmissionReadout with
    microscopicStateCountingEstablished := true }
def physicalFluctuationClaimedNegligibleControl :=
  { physicalBekenstein1973FluctuationReadout with
    statisticalFluctuationsNegligible := true }
def physicalFluctuationClaimedNonnegativeControl :=
  { physicalBekenstein1973FluctuationReadout with
    generalizedEntropyChange := 0 }

theorem physical_bekenstein_information_capture_balance_is_nonvacuous :
    PhysicalBekensteinCaptureBalanceAt
      physicalBekenstein1973CaptureReadout := by
  have positiveLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num [PhysicalBekensteinCaptureBalanceAt,
    PhysicalControlledGeneralizedEntropyBalanceAt,
    GeneralizedEntropyBalanceModel.NonvacuousGeneralizedEntropyBalanceAt,
    GeneralizedEntropyBalanceModel.SelectedProcessSetup,
    GeneralizedEntropyBalanceModel.CompensationInequality,
    GeneralizedEntropyBalanceModel.GeneralizedEntropyNondecrease,
    GeneralizedEntropyBalanceModel.GeneralizedEntropyChange,
    physicalBekenstein1973CaptureReadout,
    physicalBekensteinCaptureBalanceModel,
    physicalBekensteinCaptureBalanceContext, selectedModel, modelAt,
    Real.pi_ne_zero, positiveLog, Real.pi_pos]
  constructor
  · constructor <;> ring
  · constructor
    · ring
    · constructor
      · ring
      · constructor
        · rfl
        · constructor <;> ring

theorem physical_hawking_steady_emission_balance_is_nonvacuous :
    PhysicalHawkingThermalEmissionBalanceAt
      physicalHawking1975EmissionReadout := by
  norm_num [PhysicalHawkingThermalEmissionBalanceAt,
    PhysicalControlledGeneralizedEntropyBalanceAt,
    GeneralizedEntropyBalanceModel.NonvacuousGeneralizedEntropyBalanceAt,
    GeneralizedEntropyBalanceModel.SelectedProcessSetup,
    GeneralizedEntropyBalanceModel.CompensationInequality,
    GeneralizedEntropyBalanceModel.GeneralizedEntropyNondecrease,
    GeneralizedEntropyBalanceModel.GeneralizedEntropyChange,
    physicalHawking1975EmissionReadout,
    physicalBekenstein1973CaptureReadout,
    physicalHawkingEmissionBalanceModel,
    physicalHawkingEmissionBalanceContext, selectedModel, modelAt,
    Real.pi_ne_zero, Real.pi_pos]
  exact
    ⟨⟨@zero_le_one Real _ _ _ Real.instZeroLEOneClass, rfl, rfl⟩,
      rfl, rfl⟩

theorem physical_bekenstein_fluctuation_limitation_is_nonvacuous :
    PhysicalBekensteinFluctuationLimitationAt
      physicalBekenstein1973FluctuationReadout := by
  have positiveLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  norm_num [PhysicalBekensteinFluctuationLimitationAt,
    GeneralizedEntropyBalanceModel.SelectedProcessSetup,
    physicalBekenstein1973FluctuationReadout,
    physicalBekenstein1973CaptureReadout,
    physicalBekensteinFluctuationBalanceModel,
    physicalBekensteinFluctuationBalanceContext, selectedModel, modelAt,
    positiveLog]
  ring

theorem physical_hawking_planck_endpoint_limitation_is_nonvacuous :
    PhysicalHawkingPlanckEndpointLimitationAt
      physicalHawking1975PlanckEndpointReadout := by
  norm_num [PhysicalHawkingPlanckEndpointLimitationAt,
    physicalHawking1975PlanckEndpointReadout,
    physicalHawking1975EmissionReadout,
    physicalBekenstein1973CaptureReadout]

theorem
    generalized_entropy_requires_defined_accounts_horizon_exchange_and_statistical_scope :
    PhysicalControlledGeneralizedEntropyBalanceAt
        physicalBekenstein1973CaptureReadout ∧
      ¬PhysicalControlledGeneralizedEntropyBalanceAt
          physicalExteriorEntropyAccountMissingControl ∧
        ¬PhysicalControlledGeneralizedEntropyBalanceAt
            physicalHorizonEntropyAccountMissingControl ∧
          ¬PhysicalControlledGeneralizedEntropyBalanceAt
              physicalHorizonEntropyExchangeMissingControl ∧
            ¬PhysicalControlledGeneralizedEntropyBalanceAt
                physicalStatisticalScopeErasedControl := by
  refine ⟨physical_bekenstein_information_capture_balance_is_nonvacuous.1,
    ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalControlledGeneralizedEntropyBalanceAt,
      physicalExteriorEntropyAccountMissingControl,
      physicalHorizonEntropyAccountMissingControl,
      physicalHorizonEntropyExchangeMissingControl,
      physicalStatisticalScopeErasedControl,
      physicalBekenstein1973CaptureReadout]

theorem
    bekenstein_finite_radius_capture_fixes_minimum_rationalized_area_increase :
    PhysicalBekensteinCaptureBalanceAt
        physicalBekenstein1973CaptureReadout ∧
      physicalBekenstein1973CaptureReadout.particleRestMass = 1 ∧
        physicalBekenstein1973CaptureReadout.particleProperRadius = 1 ∧
          physicalBekenstein1973CaptureReadout.minimumRationalizedAreaIncrease =
              2 ∧
            ¬PhysicalBekensteinCaptureBalanceAt
                physicalBekensteinRadiusErasedControl ∧
              ¬PhysicalBekensteinCaptureBalanceAt
                  physicalBekensteinMinimumAreaWrongControl := by
  refine ⟨physical_bekenstein_information_capture_balance_is_nonvacuous,
    rfl, rfl, rfl, ?_, ?_⟩
  all_goals
    norm_num [PhysicalBekensteinCaptureBalanceAt,
      PhysicalControlledGeneralizedEntropyBalanceAt,
      physicalBekensteinRadiusErasedControl,
      physicalBekensteinMinimumAreaWrongControl,
      physicalBekenstein1973CaptureReadout]

theorem
    bekenstein_one_bit_matching_is_proposed_not_exact_quarter_normalization :
    PhysicalBekensteinCaptureBalanceAt
        physicalBekenstein1973CaptureReadout ∧
      physicalBekenstein1973CaptureReadout.areaEntropyCoefficient =
          (1 / 2 : Real) * Real.log 2 ∧
        physicalBekenstein1973CaptureReadout.oneBitEntropy =
            Real.log 2 ∧
          physicalBekenstein1973CaptureReadout.areaCoefficientExactlyEstablished =
              false ∧
            ¬PhysicalBekensteinCaptureBalanceAt
                physicalBekensteinAreaConventionWrongControl ∧
              ¬PhysicalBekensteinCaptureBalanceAt
                  physicalBekensteinCoefficientClaimedExactControl ∧
                ¬PhysicalBekensteinCaptureBalanceAt
                    physicalBekensteinOneBitErasedControl := by
  refine ⟨physical_bekenstein_information_capture_balance_is_nonvacuous,
    rfl, rfl, rfl, ?_, ?_, ?_⟩
  all_goals
    have positiveLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simp [PhysicalBekensteinCaptureBalanceAt,
      PhysicalControlledGeneralizedEntropyBalanceAt,
      physicalBekensteinAreaConventionWrongControl,
      physicalBekensteinCoefficientClaimedExactControl,
      physicalBekensteinOneBitErasedControl,
      physicalBekenstein1973CaptureReadout, positiveLog]

theorem
    bekenstein_characteristic_temperature_is_not_a_radiating_temperature :
    PhysicalBekensteinCaptureBalanceAt
        physicalBekenstein1973CaptureReadout ∧
      physicalBekenstein1973CaptureReadout.characteristicTemperature = 1 ∧
        physicalBekenstein1973CaptureReadout.radiationTemperature = 0 ∧
          physicalBekenstein1973CaptureReadout.steadyThermalEmissionEstablished =
              false ∧
            ¬PhysicalBekensteinCaptureBalanceAt
                physicalBekensteinCharacteristicClaimedRadiatingControl := by
  refine ⟨physical_bekenstein_information_capture_balance_is_nonvacuous,
    rfl, rfl, rfl, ?_⟩
  norm_num [PhysicalBekensteinCaptureBalanceAt,
    physicalBekensteinCharacteristicClaimedRadiatingControl,
    physicalBekenstein1973CaptureReadout]

theorem
    bekenstein_capture_lowers_exterior_entropy_while_horizon_entropy_compensates :
    PhysicalBekensteinCaptureBalanceAt
        physicalBekenstein1973CaptureReadout ∧
      physicalBekenstein1973CaptureReadout.exteriorEntropyChange =
          -Real.log 2 ∧
        physicalBekenstein1973CaptureReadout.blackHoleEntropyChange =
            Real.log 2 ∧
          physicalBekenstein1973CaptureReadout.generalizedEntropyChange = 0 ∧
            ¬PhysicalBekensteinCaptureBalanceAt
                physicalBekensteinExteriorEntropySignWrongControl := by
  refine ⟨physical_bekenstein_information_capture_balance_is_nonvacuous,
    rfl, rfl, rfl, ?_⟩
  have positiveLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  intro invalid
  rcases invalid.1 with
    ⟨_, _, _, _, _, _, _, _, _, exterior, _⟩
  norm_num [
    physicalBekensteinExteriorEntropySignWrongControl,
    physicalBekenstein1973CaptureReadout,
    physicalBekensteinCaptureBalanceModel,
    physicalBekensteinCaptureBalanceContext, selectedModel, modelAt] at exterior
  nlinarith [positiveLog]

theorem
    bekenstein_fluctuation_dominated_process_is_outside_statistical_generalized_law :
    PhysicalBekensteinFluctuationLimitationAt
        physicalBekenstein1973FluctuationReadout ∧
      physicalBekenstein1973FluctuationReadout.generalizedEntropyChange =
          -Real.log 2 ∧
        ¬PhysicalBekensteinFluctuationLimitationAt
            physicalFluctuationClaimedNegligibleControl ∧
          ¬PhysicalBekensteinFluctuationLimitationAt
              physicalFluctuationClaimedNonnegativeControl ∧
            ¬PhysicalControlledGeneralizedEntropyBalanceAt
                physicalGeneralizedLawClaimedAbsoluteControl := by
  refine ⟨physical_bekenstein_fluctuation_limitation_is_nonvacuous,
    rfl, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalBekensteinFluctuationLimitationAt,
      PhysicalControlledGeneralizedEntropyBalanceAt,
      physicalFluctuationClaimedNegligibleControl,
      physicalFluctuationClaimedNonnegativeControl,
      physicalGeneralizedLawClaimedAbsoluteControl,
      physicalBekenstein1973FluctuationReadout,
      physicalBekenstein1973CaptureReadout]

theorem hawking_surface_gravity_fixes_physical_radiation_temperature :
    PhysicalHawkingThermalEmissionBalanceAt
        physicalHawking1975EmissionReadout ∧
      physicalHawking1975EmissionReadout.surfaceGravity = 2 * Real.pi ∧
        physicalHawking1975EmissionReadout.radiationTemperature = 1 ∧
          ¬PhysicalHawkingThermalEmissionBalanceAt
              physicalHawkingTemperatureNormalizationWrongControl := by
  refine ⟨physical_hawking_steady_emission_balance_is_nonvacuous,
    rfl, rfl, ?_⟩
  norm_num [PhysicalHawkingThermalEmissionBalanceAt,
    physicalHawkingTemperatureNormalizationWrongControl,
    physicalHawking1975EmissionReadout,
    physicalBekenstein1973CaptureReadout, Real.pi_ne_zero]

theorem hawking_greybody_factor_modifies_bosonic_thermal_occupation :
    PhysicalHawkingThermalEmissionBalanceAt
        physicalHawking1975EmissionReadout ∧
      physicalHawking1975EmissionReadout.greybodyAbsorptionFraction =
          1 / 2 ∧
        physicalHawking1975EmissionReadout.thermalOccupation =
            (1 / 2 : Real) / (Real.exp 1 - 1) ∧
          ¬PhysicalHawkingThermalEmissionBalanceAt
              physicalHawkingGreybodyErasedControl ∧
            ¬PhysicalHawkingThermalEmissionBalanceAt
                physicalHawkingOccupationWrongControl := by
  refine ⟨physical_hawking_steady_emission_balance_is_nonvacuous,
    rfl, rfl, ?_, ?_⟩
  · have exponentialAboveOne : 1 < Real.exp (1 : Real) :=
      (Real.one_lt_exp_iff).2 (by norm_num)
    have denominatorPositive : 0 < Real.exp (1 : Real) - 1 := by
      linarith
    have inversePositive : 0 < (Real.exp (1 : Real) - 1)⁻¹ :=
      inv_pos.mpr denominatorPositive
    intro invalid
    rcases invalid with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, occupation, _⟩
    norm_num [physicalHawkingGreybodyErasedControl,
      physicalHawking1975EmissionReadout,
      physicalBekenstein1973CaptureReadout,
      Real.pi_ne_zero, div_eq_mul_inv] at occupation
    nlinarith [inversePositive]
  · have exponentialAboveOne : 1 < Real.exp (1 : Real) :=
      (Real.one_lt_exp_iff).2 (by norm_num)
    have denominatorPositive : 0 < Real.exp (1 : Real) - 1 := by
      linarith
    have occupationPositive :
        0 < (1 / 2 : Real) / (Real.exp 1 - 1) := by
      positivity
    intro invalid
    rcases invalid with
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, occupation, _⟩
    norm_num [
      physicalHawkingOccupationWrongControl,
      physicalHawking1975EmissionReadout,
      physicalBekenstein1973CaptureReadout,
      Real.pi_ne_zero] at occupation
    linarith

theorem hawking_quarter_area_entropy_decreases_under_negative_horizon_flux :
    PhysicalHawkingThermalEmissionBalanceAt
        physicalHawking1975EmissionReadout ∧
      physicalHawking1975EmissionReadout.horizonAreaBefore = 8 ∧
        physicalHawking1975EmissionReadout.horizonAreaAfter = 4 ∧
          physicalHawking1975EmissionReadout.blackHoleEntropyChange = -1 ∧
            physicalHawking1975EmissionReadout.inwardEnergyFlux = -1 ∧
              ¬PhysicalHawkingThermalEmissionBalanceAt
                  physicalHawkingAreaCoefficientWrongControl ∧
                ¬PhysicalHawkingThermalEmissionBalanceAt
                    physicalHawkingAreaIncreaseClaimedControl ∧
                  ¬PhysicalHawkingThermalEmissionBalanceAt
                      physicalHawkingInwardFluxSignWrongControl ∧
                    ¬PhysicalHawkingThermalEmissionBalanceAt
                        physicalHawkingClassicalAreaTheoremMisappliedControl := by
  refine ⟨physical_hawking_steady_emission_balance_is_nonvacuous,
    rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalHawkingThermalEmissionBalanceAt,
      PhysicalControlledGeneralizedEntropyBalanceAt,
      physicalHawkingAreaCoefficientWrongControl,
      physicalHawkingAreaIncreaseClaimedControl,
      physicalHawkingInwardFluxSignWrongControl,
      physicalHawkingClassicalAreaTheoremMisappliedControl,
      physicalHawking1975EmissionReadout,
      physicalBekenstein1973CaptureReadout]

theorem hawking_exterior_radiation_entropy_compensates_shrinking_horizon :
    PhysicalHawkingThermalEmissionBalanceAt
        physicalHawking1975EmissionReadout ∧
      physicalHawking1975EmissionReadout.exteriorEntropyChange = 2 ∧
        physicalHawking1975EmissionReadout.blackHoleEntropyChange = -1 ∧
          physicalHawking1975EmissionReadout.generalizedEntropyChange = 1 ∧
            ¬PhysicalHawkingThermalEmissionBalanceAt
                physicalHawkingExteriorEntropySignWrongControl := by
  refine ⟨physical_hawking_steady_emission_balance_is_nonvacuous,
    rfl, rfl, rfl, ?_⟩
  norm_num [PhysicalHawkingThermalEmissionBalanceAt,
    PhysicalControlledGeneralizedEntropyBalanceAt,
    physicalHawkingExteriorEntropySignWrongControl,
    physicalHawking1975EmissionReadout,
    physicalBekenstein1973CaptureReadout,
    physicalHawkingEmissionBalanceModel,
    physicalHawkingEmissionBalanceContext, selectedModel, modelAt]

theorem hawking_semiclassical_endpoint_breakdown_does_not_resolve_evaporation :
    PhysicalHawkingPlanckEndpointLimitationAt
        physicalHawking1975PlanckEndpointReadout ∧
      physicalHawking1975PlanckEndpointReadout.massAfter = 1 ∧
        physicalHawking1975PlanckEndpointReadout.planckEndpointResolved =
            false ∧
          physicalHawking1975PlanckEndpointReadout.evaporationEndpointExpected =
              true ∧
            ¬PhysicalHawkingPlanckEndpointLimitationAt
                physicalHawkingPlanckRegimeClaimedControlledControl ∧
              ¬PhysicalHawkingPlanckEndpointLimitationAt
                  physicalHawkingPlanckEndpointClaimedResolvedControl ∧
                ¬PhysicalHawkingPlanckEndpointLimitationAt
                    physicalHawkingEvaporationClaimedProvedControl := by
  refine ⟨physical_hawking_planck_endpoint_limitation_is_nonvacuous,
    rfl, rfl, rfl, ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalHawkingPlanckEndpointLimitationAt,
      physicalHawkingPlanckRegimeClaimedControlledControl,
      physicalHawkingPlanckEndpointClaimedResolvedControl,
      physicalHawkingEvaporationClaimedProvedControl,
      physicalHawking1975PlanckEndpointReadout,
      physicalHawking1975EmissionReadout,
      physicalBekenstein1973CaptureReadout]

theorem horizon_pair_picture_and_unitary_endpoint_do_not_follow_from_thermal_balance :
    PhysicalHawkingThermalEmissionBalanceAt
        physicalHawking1975EmissionReadout ∧
      ¬PhysicalHawkingThermalEmissionBalanceAt
          physicalHawkingPairPictureClaimedDerivationControl ∧
        ¬PhysicalControlledGeneralizedEntropyBalanceAt
            physicalGeneralizedEntropyUnitarityClaimedControl ∧
          ¬PhysicalControlledGeneralizedEntropyBalanceAt
              physicalGeneralizedEntropyMicrostatesClaimedControl := by
  refine ⟨physical_hawking_steady_emission_balance_is_nonvacuous,
    ?_, ?_, ?_⟩
  all_goals
    norm_num [PhysicalHawkingThermalEmissionBalanceAt,
      PhysicalControlledGeneralizedEntropyBalanceAt,
      physicalHawkingPairPictureClaimedDerivationControl,
      physicalGeneralizedEntropyUnitarityClaimedControl,
      physicalGeneralizedEntropyMicrostatesClaimedControl,
      physicalHawking1975EmissionReadout,
      physicalBekenstein1973CaptureReadout]

theorem
    capture_information_and_steady_thermal_emission_are_distinct_balance_mechanisms :
    PhysicalBekensteinCaptureBalanceAt
        physicalBekenstein1973CaptureReadout ∧
      PhysicalHawkingThermalEmissionBalanceAt
          physicalHawking1975EmissionReadout ∧
        physicalBekenstein1973CaptureReadout.mechanism ≠
            physicalHawking1975EmissionReadout.mechanism ∧
          physicalBekenstein1973CaptureReadout.areaConvention ≠
              physicalHawking1975EmissionReadout.areaConvention ∧
            physicalBekenstein1973CaptureReadout.exteriorEntropyChange < 0 ∧
              0 < physicalHawking1975EmissionReadout.exteriorEntropyChange := by
  refine ⟨physical_bekenstein_information_capture_balance_is_nonvacuous,
    physical_hawking_steady_emission_balance_is_nonvacuous,
    by decide, by decide, ?_, by norm_num [physicalHawking1975EmissionReadout]⟩
  have positiveLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  change -Real.log 2 < 0
  linarith [positiveLog]

theorem generalized_entropy_source_overclaims_remain_epistemically_open :
    physicalGeneralizedEntropyPossibility.TentativeAt
        physicalGeneralizedEntropyEstablishment
          .bekensteinOneBitCoefficientExactlyDerived
            .bekenstein1973InformationCapture ∧
      physicalGeneralizedEntropyPossibility.TentativeAt
          physicalGeneralizedEntropyEstablishment
            .bekensteinCharacteristicTemperatureRadiates
              .bekenstein1973InformationCapture ∧
        physicalGeneralizedEntropyPossibility.TentativeAt
            physicalGeneralizedEntropyEstablishment
              .generalizedLawControlsDominantFluctuations
                .bekenstein1973InformationCapture ∧
          physicalGeneralizedEntropyPossibility.TentativeAt
              physicalGeneralizedEntropyEstablishment
                .hawkingEmissionPreservesHorizonArea
                  .hawking1975ThermalEmission ∧
            physicalGeneralizedEntropyPossibility.TentativeAt
                physicalGeneralizedEntropyEstablishment
                  .heuristicPairPictureDerivesThermalSpectrum
                    .hawking1975ThermalEmission ∧
              physicalGeneralizedEntropyPossibility.TentativeAt
                  physicalGeneralizedEntropyEstablishment
                    .semiclassicalTheoryResolvesPlanckEndpoint
                      .hawking1975ThermalEmission ∧
                physicalGeneralizedEntropyPossibility.TentativeAt
                    physicalGeneralizedEntropyEstablishment
                      .generalizedBalanceProvesUnitaryEvaporation
                        .hawking1975ThermalEmission ∧
                  physicalGeneralizedEntropyPossibility.TentativeAt
                      physicalGeneralizedEntropyEstablishment
                        .generalizedBalanceCountsMicroscopicStates
                          .hawking1975ThermalEmission := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalGeneralizedEntropyPossibility,
    physicalGeneralizedEntropyEstablishment]

theorem
    generalized_entropy_distinguishes_information_capture_thermal_radiation_fluctuations_and_planck_scope :
    PhysicalBekensteinCaptureBalanceAt
        physicalBekenstein1973CaptureReadout ∧
      PhysicalHawkingThermalEmissionBalanceAt
          physicalHawking1975EmissionReadout ∧
        PhysicalBekensteinFluctuationLimitationAt
            physicalBekenstein1973FluctuationReadout ∧
          PhysicalHawkingPlanckEndpointLimitationAt
              physicalHawking1975PlanckEndpointReadout ∧
            physicalBekenstein1973CaptureReadout.exteriorEntropyChange =
                -Real.log 2 ∧
              physicalHawking1975EmissionReadout.blackHoleEntropyChange =
                  -1 ∧
                physicalHawking1975EmissionReadout.greybodyAbsorptionFraction =
                    1 / 2 ∧
                  physicalHawking1975PlanckEndpointReadout.evaporationEndpointProved =
                      false := by
  exact ⟨physical_bekenstein_information_capture_balance_is_nonvacuous,
    physical_hawking_steady_emission_balance_is_nonvacuous,
    physical_bekenstein_fluctuation_limitation_is_nonvacuous,
    physical_hawking_planck_endpoint_limitation_is_nonvacuous,
    rfl, rfl, rfl, rfl⟩

end

end Countermodels

end GeneralizedEntropyBalanceContext

end PhysicsLogic.Framework
