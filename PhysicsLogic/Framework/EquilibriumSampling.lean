import PhysicsLogic.Philosophy.Explanation
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.Dynamics
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Equilibrium Sampling Semantics

Metropolis et al. 1953 and Creutz 1980 independently use the same narrow
inference. An update rule is valid in a declared regime, targets a selected
equilibrium ensemble, satisfies detailed balance for that target, and can
access the target configuration space. A separate calculation establishes
convergence under repeated updates. A further bridge interprets that
convergence as production of the selected equilibrium ensemble.

The abstract route does not define a Markov kernel, proposal law, heat-bath
construction, mixing time, or numerical observable. Source-qualified physical
readouts below independently retain the distinct Metropolis acceptance and
Creutz compact-group heat-bath mechanisms without promoting either paper's
finite-run evidence into an exact convergence claim.

The context owns one selected description, regime, update, and ensemble.
Exact semantics and theory/model/world grounding use that fixed model rather
than reconstructing a new selection from a candidate's own indices.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.Explanation
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe uDescription uRegime uUpdate uEnsemble uTheory uWorld uDerivation

/--
The four selected indices constrained by one complete equilibrium-sampling
route. This type contains no validity, balance, accessibility, convergence,
or equilibrium-production proof.
-/
structure EquilibriumSamplingStructuralConstraint
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Update : Type uUpdate)
    (Ensemble : Type uEnsemble) where
  description : Description
  regime : Regime
  update : Update
  ensemble : Ensemble

/-!
The source-sensitive constraint retains the ordinary selected sampling
constraint together with one typed paper-local derivation and an independent
proposition saying whether that derivation obtains. It stores no balance,
accessibility, convergence, or equilibrium-production proof.
-/
structure EquilibriumSamplingDerivationConstraint
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Update : Type uUpdate)
    (Ensemble : Type uEnsemble)
    (Derivation : Type uDerivation) where
  samplingConstraint :
    EquilibriumSamplingStructuralConstraint
      Description Regime Update Ensemble
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The selected asymptotic algorithmic-sampling phenomenon. Its type is distinct
from the structural constraint so a declared output cannot explain itself.
-/
structure AsymptoticEquilibriumSamplingPhenomenon
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Update : Type uUpdate)
    (Ensemble : Type uEnsemble) where
  description : Description
  regime : Regime
  update : Update
  ensemble : Ensemble

/--
Proof-free data and relation families selected by one equilibrium-sampling
route.

No field supplies a proof of validity, target selection, balance,
accessibility, equilibration, or equilibrium production. The selected
finite-run predicate remains outside this model because neither shared route
establishes it.
-/
structure EquilibriumSamplingModel
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Update : Type uUpdate)
    (Ensemble : Type uEnsemble) where
  description : Description
  regime : Regime
  update : Update
  ensemble : Ensemble
  validAt : Description → Regime → Prop
  equilibriumTarget : Description → Ensemble → Prop
  detailedBalance : Update → Ensemble → Prop
  targetSpaceAccessibleBy : Update → Ensemble → Prop
  repeatedUpdatesConvergeTo : Update → Ensemble → Prop
  updateProducesEquilibriumEnsemble :
    Description → Regime → Update → Ensemble → Prop

/-- A paper-local theory object paired with the selected sampling model. -/
structure EquilibriumSamplingTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Update : Type uUpdate)
    (Ensemble : Type uEnsemble) where
  theory : Theory
  model : EquilibriumSamplingModel Description Regime Update Ensemble

/-- A paper-local physical sampling process paired with the selected model. -/
structure EquilibriumSamplingWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Update : Type uUpdate)
    (Ensemble : Type uEnsemble) where
  world : World
  model : EquilibriumSamplingModel Description Regime Update Ensemble

/--
The shared semantic claims carried by the equilibrium-sampling route.

These claims deliberately stop short of certifying a selected finite run.
Metropolis et al. and Creutz both use an asymptotic convergence route, while
finite-run convergence remains an independent paper-local obligation.
-/
inductive EquilibriumSamplingClaim where
  | selectedEquilibriumSamplingSemantics
  | regimeValidity
  | equilibriumTarget
  | detailedBalance
  | targetSpaceAccessibility
  | samplingSetup
  | equilibrationCalculation
  | repeatedUpdatesConverge
  | equilibriumInterpretationBridge
  | samplingRouteApplicable
  | selectedEquilibriumEnsemble
  | establishedEquilibriumSampling
deriving DecidableEq, Repr

/--
Paper-local interpretation of an asymptotic equilibrium-sampling model.

The shared convergence route does not determine which physical theory uses
the update, which sampling process it represents, or what equilibrium
production means in that theory and world.
-/
structure EquilibriumSamplingInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Update : Type uUpdate)
    (Ensemble : Type uEnsemble) where
  theoryUsesEquilibriumSamplingModel :
    Theory →
      EquilibriumSamplingModel Description Regime Update Ensemble → Prop
  equilibriumSamplingModelRepresentsWorld :
    EquilibriumSamplingModel Description Regime Update Ensemble →
      World → Prop
  theoryClaim :
    Theory →
      EquilibriumSamplingModel Description Regime Update Ensemble →
        EquilibriumSamplingClaim → Prop
  physicalClaim :
    World →
      EquilibriumSamplingModel Description Regime Update Ensemble →
        EquilibriumSamplingClaim → Prop

def equilibriumSamplingTheoryAt
    {Theory : Type uTheory}
    {Description : Type uDescription}
    {Regime : Type uRegime}
    {Update : Type uUpdate}
    {Ensemble : Type uEnsemble}
    (theory : Theory)
    (model : EquilibriumSamplingModel Description Regime Update Ensemble) :
    EquilibriumSamplingTheory Theory Description Regime Update Ensemble :=
  ⟨theory, model⟩

def equilibriumSamplingWorldAt
    {World : Type uWorld}
    {Description : Type uDescription}
    {Regime : Type uRegime}
    {Update : Type uUpdate}
    {Ensemble : Type uEnsemble}
    (world : World)
    (model : EquilibriumSamplingModel Description Regime Update Ensemble) :
    EquilibriumSamplingWorld World Description Regime Update Ensemble :=
  ⟨world, model⟩

structure EquilibriumSamplingContext
    (Description : Type uDescription)
    (Regime : Type uRegime)
    (Update : Type uUpdate)
    (Ensemble : Type uEnsemble) where
  selectedDescription : Description
  selectedRegime : Regime
  selectedUpdate : Update
  selectedEnsemble : Ensemble
  validity : ValidityContext Description Regime
  equilibriumTarget : Description → Ensemble → Prop
  detailedBalance : Update → Ensemble → Prop
  targetSpaceAccessibleBy : Update → Ensemble → Prop
  repeatedUpdatesConvergeTo : Update → Ensemble → Prop
  updateProducesEquilibriumEnsemble :
    Description → Regime → Update → Ensemble → Prop
  selectedFiniteRunConverged : Update → Ensemble → Prop

namespace EquilibriumSamplingModel

variable
  {Description : Type uDescription}
  {Regime : Type uRegime}
  {Update : Type uUpdate}
  {Ensemble : Type uEnsemble}
  (model : EquilibriumSamplingModel Description Regime Update Ensemble)

/-- The complete typed constraint selected by one sampling model. -/
def selectedEquilibriumSamplingStructuralConstraint :
    EquilibriumSamplingStructuralConstraint
      Description Regime Update Ensemble where
  description := model.description
  regime := model.regime
  update := model.update
  ensemble := model.ensemble

/-- The selected sampling constraint with one paper-local derivation. -/
def selectedEquilibriumSamplingDerivationConstraint
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    EquilibriumSamplingDerivationConstraint
      Description Regime Update Ensemble Derivation where
  samplingConstraint := model.selectedEquilibriumSamplingStructuralConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The exact asymptotic ensemble-sampling phenomenon selected by the model. -/
def selectedAsymptoticEquilibriumSamplingPhenomenon :
    AsymptoticEquilibriumSamplingPhenomenon
      Description Regime Update Ensemble where
  description := model.description
  regime := model.regime
  update := model.update
  ensemble := model.ensemble

def Setup : Prop :=
  model.validAt model.description model.regime ∧
    model.equilibriumTarget model.description model.ensemble ∧
      model.detailedBalance model.update model.ensemble ∧
        model.targetSpaceAccessibleBy model.update model.ensemble

/--
The paper-local convergence calculation. Detailed balance and target-space
accessibility are inputs to this calculation, not replacements for it.
-/
def EquilibrationCalculation : Prop :=
  model.Setup →
    model.repeatedUpdatesConvergeTo model.update model.ensemble

/--
The physical interpretation that the limiting update process produces the
selected equilibrium ensemble.
-/
def EquilibriumInterpretationBridge : Prop :=
  model.Setup →
    model.repeatedUpdatesConvergeTo model.update model.ensemble →
      model.updateProducesEquilibriumEnsemble
        model.description model.regime model.update model.ensemble

def TechnicalRouteApplicable : Prop :=
  model.Setup ∧
    model.EquilibrationCalculation ∧
      model.EquilibriumInterpretationBridge

def RepeatedUpdatesConverge : Prop :=
  model.repeatedUpdatesConvergeTo model.update model.ensemble

def SelectedEquilibriumEnsemble : Prop :=
  model.updateProducesEquilibriumEnsemble
    model.description model.regime model.update model.ensemble

/-- Direct terminal outputs of the selected asymptotic sampling route. -/
def SelectedAsymptoticEquilibriumSamplingAt : Prop :=
  model.RepeatedUpdatesConverge /\
    model.SelectedEquilibriumEnsemble

/--
The complete inhabited asymptotic equilibrium-sampling route, stated directly
at one model. Every setup relation, repeated-update convergence claim, and
equilibrium-production interpretation holds at the same selected description,
regime, update, and ensemble.

This proposition remains asymptotic: it does not assert that any selected
finite run has already converged.
-/
def NonvacuousEquilibriumSamplingAt : Prop :=
  model.validAt model.description model.regime ∧
    model.equilibriumTarget model.description model.ensemble ∧
      model.detailedBalance model.update model.ensemble ∧
        model.targetSpaceAccessibleBy model.update model.ensemble ∧
          model.repeatedUpdatesConvergeTo model.update model.ensemble ∧
            model.updateProducesEquilibriumEnsemble
              model.description model.regime model.update model.ensemble

/--
The selected update produces only its selected equilibrium target, after the
actual validity, target, balance, accessibility, and asymptotic-convergence
conditions hold. No finite-run convergence or physical-time evolution follows.
-/
def toAsymptoticSamplingSolutionContext :
    MechanismSolutionContext
      (EquilibriumSamplingModel Description Regime Update Ensemble)
      Unit Ensemble Update where
  admissible := fun candidate _ =>
    candidate = model ∧ model.validAt model.description model.regime
  mechanismApplies := fun update candidate _ =>
    candidate = model ∧ update = model.update ∧
      model.equilibriumTarget model.description model.ensemble ∧
        model.detailedBalance model.update model.ensemble ∧
          model.targetSpaceAccessibleBy model.update model.ensemble
  mechanismProduces := fun update candidate _ ensemble =>
    candidate = model ∧ update = model.update ∧ ensemble = model.ensemble ∧
      model.repeatedUpdatesConvergeTo update ensemble ∧
        model.updateProducesEquilibriumEnsemble
          model.description model.regime update ensemble

/-- Completed asymptotic sampling realizes nonvacuous scoped mechanism success. -/
theorem nonvacuous_equilibrium_sampling_realizes_scoped_mechanistic_success
    (result : model.NonvacuousEquilibriumSamplingAt) :
    model.toAsymptoticSamplingSolutionContext.SolvesAt
      model.update model () (fun ensemble => ensemble = model.ensemble) := by
  rcases result with
    ⟨valid, target, balance, accessible, converges, produces⟩
  refine
    ⟨⟨rfl, valid⟩, ⟨rfl, rfl, target, balance, accessible⟩,
      ⟨model.ensemble, rfl⟩, ?_⟩
  intro ensemble selected
  subst ensemble
  exact ⟨rfl, rfl, rfl, converges, produces⟩

end EquilibriumSamplingModel

namespace EquilibriumSamplingContext

variable
  {Description : Type uDescription}
  {Regime : Type uRegime}
  {Update : Type uUpdate}
  {Ensemble : Type uEnsemble}
  (context :
    EquilibriumSamplingContext Description Regime Update Ensemble)

/-- The exact proof-free sampling model induced by this context. -/
def modelAt
    (description : Description)
    (regime : Regime)
    (update : Update)
    (ensemble : Ensemble) :
    EquilibriumSamplingModel Description Regime Update Ensemble :=
  {
    description := description
    regime := regime
    update := update
    ensemble := ensemble
    validAt := context.validity.validAt
    equilibriumTarget := context.equilibriumTarget
    detailedBalance := context.detailedBalance
    targetSpaceAccessibleBy := context.targetSpaceAccessibleBy
    repeatedUpdatesConvergeTo := context.repeatedUpdatesConvergeTo
    updateProducesEquilibriumEnsemble :=
      context.updateProducesEquilibriumEnsemble
  }

/-- The unique four-index equilibrium-sampling model selected by the context. -/
def selectedModel :
    EquilibriumSamplingModel Description Regime Update Ensemble :=
  context.modelAt context.selectedDescription context.selectedRegime
    context.selectedUpdate context.selectedEnsemble

/--
The selected model is exactly context-induced at its four physical indices.
This equality retains every route-used relation family while excluding the
paper-local finite-run predicate.
-/
def SelectedEquilibriumSamplingSemanticsAt
    (model : EquilibriumSamplingModel Description Regime Update Ensemble) :
    Prop :=
  model = context.selectedModel

def EquilibriumSamplingSetupAt
    (_context :
      EquilibriumSamplingContext Description Regime Update Ensemble)
    (model : EquilibriumSamplingModel Description Regime Update Ensemble) :
    Prop :=
  model.Setup

/--
The exact pre-convergence sampling setup used for theory/model/world
grounding. It fixes the context-selected model and requires validity,
equilibrium targeting, detailed balance, and target-space accessibility, but
assumes neither convergence nor equilibrium production.
-/
def SelectedEquilibriumSamplingSetupAt
    (model : EquilibriumSamplingModel Description Regime Update Ensemble) :
    Prop :=
  context.SelectedEquilibriumSamplingSemanticsAt model ∧
    context.EquilibriumSamplingSetupAt model

def EquilibrationCalculationAt
    (_context :
      EquilibriumSamplingContext Description Regime Update Ensemble)
    (model : EquilibriumSamplingModel Description Regime Update Ensemble) :
    Prop :=
  model.EquilibrationCalculation

def EquilibriumInterpretationBridgeAt
    (_context :
      EquilibriumSamplingContext Description Regime Update Ensemble)
    (model : EquilibriumSamplingModel Description Regime Update Ensemble) :
    Prop :=
  model.EquilibriumInterpretationBridge

def EquilibriumSamplingRouteApplicableAt
    (model : EquilibriumSamplingModel Description Regime Update Ensemble) :
    Prop :=
  context.SelectedEquilibriumSamplingSemanticsAt model ∧
    model.TechnicalRouteApplicable

/-!
The structural projection is route-bounded. Satisfaction requires the exact
context-selected model, the inhabited equilibrium target with balance and
accessibility, the paper-local asymptotic convergence calculation, and the
separate equilibrium interpretation bridge. The phenomenon is only that the
selected update converges asymptotically and produces the selected ensemble.
It is not physical-time evolution, a mixing-rate estimate, or certification
that one selected finite run has converged.
-/
def toStructuralExplanationContext
    (model : EquilibriumSamplingModel Description Regime Update Ensemble) :
    StructuralExplanationContext
      (EquilibriumSamplingModel Description Regime Update Ensemble)
      (EquilibriumSamplingStructuralConstraint
        Description Regime Update Ensemble)
      (AsymptoticEquilibriumSamplingPhenomenon
        Description Regime Update Ensemble)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedEquilibriumSamplingStructuralConstraint ∧
        regime = model.regime ∧
          context.EquilibriumSamplingRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedAsymptoticEquilibriumSamplingPhenomenon ∧
        regime = model.regime ∧
          candidate.SelectedAsymptoticEquilibriumSamplingAt

/--
The complete selected algorithmic route structurally explains its asymptotic
equilibrium-sampling phenomenon in the declared regime.
-/
def RouteStructuralEquilibriumSamplingExplanationAt
    (model : EquilibriumSamplingModel Description Regime Update Ensemble) :
    Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains model
    model.selectedAsymptoticEquilibriumSamplingPhenomenon model.regime

/-!
Source-sensitive structural semantics. The selected model, ordinary sampling
constraint, complete technical route, and asymptotic phenomenon agree with
the neutral projection. Constraint satisfaction additionally requires one
independently realized paper-local derivation, so a common equilibrium target
does not identify accept/reject sampling with heat-bath resampling.
-/
def toSourceSensitiveStructuralExplanationContext
    (model : EquilibriumSamplingModel Description Regime Update Ensemble)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (EquilibriumSamplingModel Description Regime Update Ensemble)
      (EquilibriumSamplingDerivationConstraint
        Description Regime Update Ensemble Derivation)
      (AsymptoticEquilibriumSamplingPhenomenon
        Description Regime Update Ensemble)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedEquilibriumSamplingDerivationConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            context.EquilibriumSamplingRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedAsymptoticEquilibriumSamplingPhenomenon ∧
        regime = model.regime ∧
          candidate.SelectedAsymptoticEquilibriumSamplingAt

/-- A source-sensitive explanation of the selected sampling phenomenon. -/
def RouteSourceStructuralEquilibriumSamplingExplanationAt
    (model : EquilibriumSamplingModel Description Regime Update Ensemble)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains model
    model.selectedAsymptoticEquilibriumSamplingPhenomenon model.regime

def EstablishedEquilibriumSamplingAt
    (model : EquilibriumSamplingModel Description Regime Update Ensemble) :
    Prop :=
  context.SelectedEquilibriumSamplingSemanticsAt model ∧
    model.NonvacuousEquilibriumSamplingAt

theorem established_sampling_iff_selected_and_nonvacuous
    {model : EquilibriumSamplingModel Description Regime Update Ensemble} :
    context.EstablishedEquilibriumSamplingAt model ↔
      context.SelectedEquilibriumSamplingSemanticsAt model ∧
        model.NonvacuousEquilibriumSamplingAt :=
  Iff.rfl

/--
Paper-independent semantics of every claim retained by the shared route.
The model supplies the selected physical indices and exact relation families.
-/
def claimHoldsAt
    (model : EquilibriumSamplingModel Description Regime Update Ensemble) :
    EquilibriumSamplingClaim → Prop
  | .selectedEquilibriumSamplingSemantics =>
      context.SelectedEquilibriumSamplingSemanticsAt model
  | .regimeValidity =>
      model.validAt model.description model.regime
  | .equilibriumTarget =>
      model.equilibriumTarget model.description model.ensemble
  | .detailedBalance =>
      model.detailedBalance model.update model.ensemble
  | .targetSpaceAccessibility =>
      model.targetSpaceAccessibleBy model.update model.ensemble
  | .samplingSetup =>
      context.EquilibriumSamplingSetupAt model
  | .equilibrationCalculation =>
      context.EquilibrationCalculationAt model
  | .repeatedUpdatesConverge =>
      model.RepeatedUpdatesConverge
  | .equilibriumInterpretationBridge =>
      context.EquilibriumInterpretationBridgeAt model
  | .samplingRouteApplicable =>
      context.EquilibriumSamplingRouteApplicableAt model
  | .selectedEquilibriumEnsemble =>
      model.SelectedEquilibriumEnsemble
  | .establishedEquilibriumSampling =>
      context.EstablishedEquilibriumSamplingAt model

/--
Identify the selected update model with a theory and represented process
without presupposing convergence or equilibrium production. Those remain
model conclusions transferred by the grounding bridges.
-/
def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      EquilibriumSamplingInterpretation
        Theory World Description Regime Update Ensemble) :
    TheoryModelContext
      (EquilibriumSamplingWorld World Description Regime Update Ensemble)
      (EquilibriumSamplingTheory Theory Description Regime Update Ensemble)
      (EquilibriumSamplingModel Description Regime Update Ensemble)
      EquilibriumSamplingClaim
      Unit where
  modelOf model theory :=
    theory.model = model ∧
      context.SelectedEquilibriumSamplingSetupAt model ∧
        interpretation.theoryUsesEquilibriumSamplingModel
          theory.theory model
  represents model world _ :=
    world.model = model ∧
      context.SelectedEquilibriumSamplingSetupAt model ∧
        interpretation.equilibriumSamplingModelRepresentsWorld
          model world.world
  modelEntails model claim _ :=
    context.SelectedEquilibriumSamplingSemanticsAt model ∧
      context.claimHoldsAt model claim
  theoryEntails theory claim _ :=
    interpretation.theoryUsesEquilibriumSamplingModel
        theory.theory theory.model ∧
      interpretation.theoryClaim
        theory.theory theory.model claim
  trueIn world claim _ :=
    interpretation.equilibriumSamplingModelRepresentsWorld
        world.model world.world ∧
      interpretation.physicalClaim
        world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      EquilibriumSamplingInterpretation
        Theory World Description Regime Update Ensemble)
    (theory : Theory)
    (world : World)
    (model :
      EquilibriumSamplingModel Description Regime Update Ensemble) : Prop :=
  (context.toTheoryModelContext interpretation
    |>.ModelConclusionsTransferToTheory
      model (equilibriumSamplingTheoryAt theory model) ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound
        model (equilibriumSamplingWorldAt world model) ())

def TheoryModelGroundedEquilibriumSamplingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      EquilibriumSamplingInterpretation
        Theory World Description Regime Update Ensemble)
    (theory : Theory)
    (world : World)
    (model :
      EquilibriumSamplingModel Description Regime Update Ensemble) : Prop :=
  context.EstablishedEquilibriumSamplingAt model ∧
    context.TheoryModelGroundingAt
      interpretation theory world model

theorem setup_calculation_and_bridge_make_route_applicable
    {model :
      EquilibriumSamplingModel Description Regime Update Ensemble}
    (selected :
      context.SelectedEquilibriumSamplingSemanticsAt model)
    (setup : context.EquilibriumSamplingSetupAt model)
    (calculation : context.EquilibrationCalculationAt model)
    (bridge : context.EquilibriumInterpretationBridgeAt model) :
    context.EquilibriumSamplingRouteApplicableAt model :=
  ⟨selected, setup, calculation, bridge⟩

/--
Applying the convergence calculation and interpretation bridge to the
inhabited setup yields the direct asymptotic sampling phenomenon. This theorem
does not consume the output-led established endpoint.
-/
theorem applicable_route_establishes_selected_asymptotic_sampling_phenomenon
    {model :
      EquilibriumSamplingModel Description Regime Update Ensemble}
    (applicable :
      context.EquilibriumSamplingRouteApplicableAt model) :
    model.SelectedAsymptoticEquilibriumSamplingAt := by
  have convergence := applicable.2.2.1 applicable.2.1
  exact ⟨convergence, applicable.2.2.2 applicable.2.1 convergence⟩

/--
The exact sampling setup, convergence calculation, and interpretation bridge
form a satisfied constraint that necessitates the selected asymptotic
equilibrium-sampling phenomenon.
-/
theorem applicable_route_realizes_structural_equilibrium_sampling_explanation
    {model :
      EquilibriumSamplingModel Description Regime Update Ensemble}
    (applicable :
      context.EquilibriumSamplingRouteApplicableAt model) :
    context.RouteStructuralEquilibriumSamplingExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedEquilibriumSamplingStructuralConstraint
        model.selectedAsymptoticEquilibriumSamplingPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfied
    rcases satisfied with
      ⟨rfl, _selectedConstraint, _selectedRegime, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_establishes_selected_asymptotic_sampling_phenomenon
            candidateRoute⟩

/-!
A realized paper-local derivation and the complete applicable route yield the
source-sensitive structural explanation directly, without consuming an
established shared sampling endpoint or the ordinary explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_equilibrium_sampling_explanation
    {model :
      EquilibriumSamplingModel Description Regime Update Ensemble}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable : context.EquilibriumSamplingRouteApplicableAt model) :
    context.RouteSourceStructuralEquilibriumSamplingExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedEquilibriumSamplingDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedAsymptoticEquilibriumSamplingPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, sourceRealized, applicable⟩
  · intro candidate satisfied
    rcases satisfied with
      ⟨rfl, _selectedConstraint, _selectedRegime, _source, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_establishes_selected_asymptotic_sampling_phenomenon
            candidateRoute⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_equilibrium_sampling_explanation_exposes_derivation
    {model :
      EquilibriumSamplingModel Description Regime Update Ensemble}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.RouteSourceStructuralEquilibriumSamplingExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary asymptotic
equilibrium-sampling explanation.
-/
theorem
    source_structural_equilibrium_sampling_explanation_entails_ordinary_explanation
    {model :
      EquilibriumSamplingModel Description Regime Update Ensemble}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.RouteSourceStructuralEquilibriumSamplingExplanationAt
        model sourceDerivation derivationObtains) :
    context.RouteStructuralEquilibriumSamplingExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact
    context.applicable_route_realizes_structural_equilibrium_sampling_explanation
      satisfied.2.2.2.2

/-- Structural explanation entails the exact selected sampling outputs. -/
theorem structural_equilibrium_sampling_explanation_entails_phenomenon
    {model :
      EquilibriumSamplingModel Description Regime Update Ensemble}
    (explanation :
      context.RouteStructuralEquilibriumSamplingExplanationAt model) :
    model.SelectedAsymptoticEquilibriumSamplingAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model) model
        model.selectedAsymptoticEquilibriumSamplingPhenomenon model.regime
          explanation
  exact obtains.2.2.2

theorem technical_route_establishes_equilibrium_sampling_outputs
    {model :
      EquilibriumSamplingModel Description Regime Update Ensemble}
    (applicable :
      context.EquilibriumSamplingRouteApplicableAt model) :
    model.RepeatedUpdatesConverge ∧
      model.SelectedEquilibriumEnsemble := by
  rcases applicable with ⟨_selected, setup, calculation, bridge⟩
  have convergence := calculation setup
  exact ⟨convergence, bridge setup convergence⟩

theorem applicable_route_establishes_equilibrium_sampling
    {model :
      EquilibriumSamplingModel Description Regime Update Ensemble}
    (applicable :
      context.EquilibriumSamplingRouteApplicableAt model) :
    context.EstablishedEquilibriumSamplingAt model := by
  have outputs :=
    context.technical_route_establishes_equilibrium_sampling_outputs
      applicable
  exact
    ⟨applicable.1, applicable.2.1.1, applicable.2.1.2.1,
      applicable.2.1.2.2.1, applicable.2.1.2.2.2,
      outputs.1, outputs.2⟩

/--
An established shared result exposes one direct inhabited asymptotic sampling
model. Unlike the implication-valued calculation and interpretation contracts,
all route premises and outputs hold together at the selected update.
-/
theorem established_sampling_exhibits_nonvacuous_equilibrium_sampling
    {model :
      EquilibriumSamplingModel Description Regime Update Ensemble}
    (established :
      context.EstablishedEquilibriumSamplingAt model) :
    model.NonvacuousEquilibriumSamplingAt :=
  established.2

theorem established_sampling_and_grounding_establish_theory_model_grounded_equilibrium_sampling
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      EquilibriumSamplingInterpretation
        Theory World Description Regime Update Ensemble)
    {theory : Theory}
    {world : World}
    {model :
      EquilibriumSamplingModel Description Regime Update Ensemble}
    (established :
      context.EstablishedEquilibriumSamplingAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedEquilibriumSamplingAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem established_route_exposes_selected_semantics
    {model :
      EquilibriumSamplingModel Description Regime Update Ensemble}
    (established :
      context.EstablishedEquilibriumSamplingAt model) :
    context.SelectedEquilibriumSamplingSemanticsAt model :=
  established.1

theorem established_route_exposes_complete_setup
    {model :
      EquilibriumSamplingModel Description Regime Update Ensemble}
    (established :
      context.EstablishedEquilibriumSamplingAt model) :
    context.EquilibriumSamplingSetupAt model :=
  ⟨established.2.1, established.2.2.1,
    established.2.2.2.1, established.2.2.2.2.1⟩

theorem established_route_exposes_regime_validity
    {model :
      EquilibriumSamplingModel Description Regime Update Ensemble}
    (established :
      context.EstablishedEquilibriumSamplingAt model) :
    model.validAt model.description model.regime :=
  established.2.1

theorem established_route_exposes_equilibrium_target
    {model :
      EquilibriumSamplingModel Description Regime Update Ensemble}
    (established :
      context.EstablishedEquilibriumSamplingAt model) :
    model.equilibriumTarget model.description model.ensemble :=
  established.2.2.1

theorem established_route_exposes_detailed_balance
    {model :
      EquilibriumSamplingModel Description Regime Update Ensemble}
    (established :
      context.EstablishedEquilibriumSamplingAt model) :
    model.detailedBalance model.update model.ensemble :=
  established.2.2.2.1

theorem established_route_exposes_target_space_accessibility
    {model :
      EquilibriumSamplingModel Description Regime Update Ensemble}
    (established :
      context.EstablishedEquilibriumSamplingAt model) :
    model.targetSpaceAccessibleBy model.update model.ensemble :=
  established.2.2.2.2.1

theorem established_route_exposes_equilibration_calculation
    {model :
      EquilibriumSamplingModel Description Regime Update Ensemble}
    (established :
      context.EstablishedEquilibriumSamplingAt model) :
    context.EquilibrationCalculationAt model :=
  fun _setup => established.2.2.2.2.2.1

theorem established_route_exposes_convergence
    {model :
      EquilibriumSamplingModel Description Regime Update Ensemble}
    (established :
      context.EstablishedEquilibriumSamplingAt model) :
    model.RepeatedUpdatesConverge :=
  established.2.2.2.2.2.1

theorem established_route_exposes_interpretation_bridge
    {model :
      EquilibriumSamplingModel Description Regime Update Ensemble}
    (established :
      context.EstablishedEquilibriumSamplingAt model) :
    context.EquilibriumInterpretationBridgeAt model :=
  fun _setup _convergence => established.2.2.2.2.2.2

theorem established_route_exposes_selected_equilibrium_ensemble
    {model :
      EquilibriumSamplingModel Description Regime Update Ensemble}
    (established :
      context.EstablishedEquilibriumSamplingAt model) :
    model.SelectedEquilibriumEnsemble :=
  established.2.2.2.2.2.2

theorem established_route_exposes_calculation_and_interpretation
    {model :
      EquilibriumSamplingModel Description Regime Update Ensemble}
    (established :
      context.EstablishedEquilibriumSamplingAt model) :
    context.EquilibrationCalculationAt model ∧
      context.EquilibriumInterpretationBridgeAt model :=
  ⟨context.established_route_exposes_equilibration_calculation established,
    context.established_route_exposes_interpretation_bridge established⟩

theorem established_route_exposes_balance_and_convergence
    {model :
      EquilibriumSamplingModel Description Regime Update Ensemble}
    (established :
      context.EstablishedEquilibriumSamplingAt model) :
    model.detailedBalance model.update model.ensemble ∧
      model.RepeatedUpdatesConverge :=
  ⟨established.2.2.2.1, established.2.2.2.2.2.1⟩

theorem established_route_is_regime_scoped_equilibrium_sampling
    {model :
      EquilibriumSamplingModel Description Regime Update Ensemble}
    (established :
      context.EstablishedEquilibriumSamplingAt model) :
    model.validAt model.description model.regime ∧
      model.SelectedEquilibriumEnsemble :=
  ⟨established.2.1, established.2.2.2.2.2.2⟩

theorem established_route_exposes_complete_route
    {model :
      EquilibriumSamplingModel Description Regime Update Ensemble}
    (established :
      context.EstablishedEquilibriumSamplingAt model) :
    context.EquilibriumSamplingRouteApplicableAt model :=
  ⟨established.1,
    context.established_route_exposes_complete_setup established,
    context.established_route_exposes_equilibration_calculation established,
    context.established_route_exposes_interpretation_bridge established⟩

/-- An established endpoint reconstructs the route and hence its explanation. -/
theorem established_sampling_realizes_structural_equilibrium_sampling_explanation
    {model :
      EquilibriumSamplingModel Description Regime Update Ensemble}
    (established :
      context.EstablishedEquilibriumSamplingAt model) :
    context.RouteStructuralEquilibriumSamplingExplanationAt model :=
  context
    |>.applicable_route_realizes_structural_equilibrium_sampling_explanation
      (context.established_route_exposes_complete_route established)

/--
An established route realizes the complete shared semantic vocabulary, not
only its final equilibrium-production conclusion.
-/
theorem established_sampling_realizes_every_shared_claim
    {model :
      EquilibriumSamplingModel Description Regime Update Ensemble}
    (established :
      context.EstablishedEquilibriumSamplingAt model) :
    ∀ claim, context.claimHoldsAt model claim := by
  intro claim
  cases claim with
  | selectedEquilibriumSamplingSemantics =>
      exact established.1
  | regimeValidity =>
      exact established.2.1
  | equilibriumTarget =>
      exact established.2.2.1
  | detailedBalance =>
      exact established.2.2.2.1
  | targetSpaceAccessibility =>
      exact established.2.2.2.2.1
  | samplingSetup =>
      exact context.established_route_exposes_complete_setup established
  | equilibrationCalculation =>
      exact
        context.established_route_exposes_equilibration_calculation established
  | repeatedUpdatesConverge =>
      exact established.2.2.2.2.2.1
  | equilibriumInterpretationBridge =>
      exact context.established_route_exposes_interpretation_bridge established
  | samplingRouteApplicable =>
      exact context.established_route_exposes_complete_route established
  | selectedEquilibriumEnsemble =>
      exact established.2.2.2.2.2.2
  | establishedEquilibriumSampling =>
      exact established

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      EquilibriumSamplingInterpretation
        Theory World Description Regime Update Ensemble)
    (theory : Theory)
    (world : World)
    (model : EquilibriumSamplingModel Description Regime Update Ensemble)
    (selectedSetup :
      context.SelectedEquilibriumSamplingSetupAt model)
    (theoryUses :
      interpretation.theoryUsesEquilibriumSamplingModel theory model)
    (represents :
      interpretation.equilibriumSamplingModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.claimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.claimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selectedSetup, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion.2⟩

theorem theory_model_grounding_exposes_selected_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      EquilibriumSamplingInterpretation
        Theory World Description Regime Update Ensemble}
    {theory : Theory}
    {world : World}
    {model :
      EquilibriumSamplingModel Description Regime Update Ensemble}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedEquilibriumSamplingSetupAt model :=
  grounding.1.1.2.1

theorem grounded_sampling_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      EquilibriumSamplingInterpretation
        Theory World Description Regime Update Ensemble}
    {theory : Theory}
    {world : World}
    {model :
      EquilibriumSamplingModel Description Regime Update Ensemble}
    (grounded :
      context.TheoryModelGroundedEquilibriumSamplingAt
        interpretation theory world model) :
    context.EquilibriumSamplingRouteApplicableAt model :=
  context.established_route_exposes_complete_route grounded.1

theorem grounded_sampling_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      EquilibriumSamplingInterpretation
        Theory World Description Regime Update Ensemble}
    {theory : Theory}
    {world : World}
    {model :
      EquilibriumSamplingModel Description Regime Update Ensemble}
    (grounded :
      context.TheoryModelGroundedEquilibriumSamplingAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt
      interpretation theory world model :=
  grounded.2

/--
Every shared claim realized by the established route transfers separately to
the interpreted theory and represented physical sampling process.
-/
theorem grounded_sampling_transfers_every_shared_claim
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      EquilibriumSamplingInterpretation
        Theory World Description Regime Update Ensemble}
    {theory : Theory}
    {world : World}
    {model :
      EquilibriumSamplingModel Description Regime Update Ensemble}
    (grounded :
      context.TheoryModelGroundedEquilibriumSamplingAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (equilibriumSamplingTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (equilibriumSamplingWorldAt world model) claim () := by
  intro claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨grounded.1.1,
      context.established_sampling_realizes_every_shared_claim
        grounded.1 claim⟩
  exact ⟨grounded.2.1.2 claim modelConclusion,
    grounded.2.2.2 claim modelConclusion⟩

theorem grounded_sampling_produces_equilibrium_in_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      EquilibriumSamplingInterpretation
        Theory World Description Regime Update Ensemble}
    {theory : Theory}
    {world : World}
    {model :
      EquilibriumSamplingModel Description Regime Update Ensemble}
    (grounded :
      context.TheoryModelGroundedEquilibriumSamplingAt
        interpretation theory world model) :
    (context.toTheoryModelContext interpretation).theoryEntails
        (equilibriumSamplingTheoryAt theory model)
        .selectedEquilibriumEnsemble () ∧
      (context.toTheoryModelContext interpretation).trueIn
        (equilibriumSamplingWorldAt world model)
        .selectedEquilibriumEnsemble () := by
  exact
    context.grounded_sampling_transfers_every_shared_claim
      grounded .selectedEquilibriumEnsemble

namespace Countermodels

inductive TestDescription where
  | finiteModel
deriving DecidableEq

inductive TestRegime where
  | asymptotic
deriving DecidableEq

inductive TestTheory where
  | selected

inductive TestWorld where
  | selected

def declaredEquilibriumSamplingInterpretation :
    EquilibriumSamplingInterpretation
      TestTheory TestWorld TestDescription TestRegime Unit Unit where
  theoryUsesEquilibriumSamplingModel := fun _ _ => True
  equilibriumSamplingModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def rejectedEquilibriumSamplingInterpretation :
    EquilibriumSamplingInterpretation
      TestTheory TestWorld TestDescription TestRegime Unit Unit where
  theoryUsesEquilibriumSamplingModel := fun _ _ => True
  equilibriumSamplingModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => False
  physicalClaim := fun _ _ _ => True

def balanceWithoutAccessibility :
    EquilibriumSamplingContext
      TestDescription TestRegime Unit Unit where
  selectedDescription := .finiteModel
  selectedRegime := .asymptotic
  selectedUpdate := ()
  selectedEnsemble := ()
  validity := { validAt := fun _ _ => True }
  equilibriumTarget := fun _ _ => True
  detailedBalance := fun _ _ => True
  targetSpaceAccessibleBy := fun _ _ => False
  repeatedUpdatesConvergeTo := fun _ _ => True
  updateProducesEquilibriumEnsemble := fun _ _ _ _ => True
  selectedFiniteRunConverged := fun _ _ => False

def balanceWithoutAccessibilityModel :
    EquilibriumSamplingModel TestDescription TestRegime Unit Unit :=
  balanceWithoutAccessibility.selectedModel

theorem detailed_balance_does_not_supply_target_space_accessibility :
    balanceWithoutAccessibility.SelectedEquilibriumSamplingSemanticsAt
        balanceWithoutAccessibilityModel ∧
      balanceWithoutAccessibilityModel.validAt
          balanceWithoutAccessibilityModel.description
          balanceWithoutAccessibilityModel.regime ∧
        balanceWithoutAccessibilityModel.equilibriumTarget
            balanceWithoutAccessibilityModel.description
            balanceWithoutAccessibilityModel.ensemble ∧
          balanceWithoutAccessibilityModel.detailedBalance
              balanceWithoutAccessibilityModel.update
              balanceWithoutAccessibilityModel.ensemble ∧
            ¬balanceWithoutAccessibilityModel.targetSpaceAccessibleBy
                balanceWithoutAccessibilityModel.update
                balanceWithoutAccessibilityModel.ensemble ∧
              ¬balanceWithoutAccessibility.EquilibriumSamplingSetupAt
                  balanceWithoutAccessibilityModel ∧
                ¬balanceWithoutAccessibility.EquilibriumSamplingRouteApplicableAt
                    balanceWithoutAccessibilityModel ∧
                  ¬balanceWithoutAccessibility.EstablishedEquilibriumSamplingAt
                    balanceWithoutAccessibilityModel := by
  simp [balanceWithoutAccessibility, balanceWithoutAccessibilityModel,
    SelectedEquilibriumSamplingSemanticsAt, EquilibriumSamplingSetupAt,
    EquilibriumSamplingRouteApplicableAt, EstablishedEquilibriumSamplingAt,
    EquilibriumSamplingModel.Setup,
    EquilibriumSamplingModel.NonvacuousEquilibriumSamplingAt,
    EquilibriumSamplingModel.TechnicalRouteApplicable, selectedModel, modelAt]

def accessibilityWithoutBalance :
    EquilibriumSamplingContext
      TestDescription TestRegime Unit Unit where
  selectedDescription := .finiteModel
  selectedRegime := .asymptotic
  selectedUpdate := ()
  selectedEnsemble := ()
  validity := { validAt := fun _ _ => True }
  equilibriumTarget := fun _ _ => True
  detailedBalance := fun _ _ => False
  targetSpaceAccessibleBy := fun _ _ => True
  repeatedUpdatesConvergeTo := fun _ _ => True
  updateProducesEquilibriumEnsemble := fun _ _ _ _ => True
  selectedFiniteRunConverged := fun _ _ => False

def accessibilityWithoutBalanceModel :
    EquilibriumSamplingModel TestDescription TestRegime Unit Unit :=
  accessibilityWithoutBalance.selectedModel

theorem target_space_accessibility_does_not_supply_detailed_balance :
    accessibilityWithoutBalance.SelectedEquilibriumSamplingSemanticsAt
        accessibilityWithoutBalanceModel ∧
      accessibilityWithoutBalanceModel.targetSpaceAccessibleBy
          accessibilityWithoutBalanceModel.update
          accessibilityWithoutBalanceModel.ensemble ∧
        ¬accessibilityWithoutBalanceModel.detailedBalance
            accessibilityWithoutBalanceModel.update
            accessibilityWithoutBalanceModel.ensemble ∧
          ¬accessibilityWithoutBalance.EquilibriumSamplingSetupAt
              accessibilityWithoutBalanceModel ∧
            ¬accessibilityWithoutBalance.EquilibriumSamplingRouteApplicableAt
                accessibilityWithoutBalanceModel ∧
              ¬accessibilityWithoutBalance.EstablishedEquilibriumSamplingAt
                accessibilityWithoutBalanceModel := by
  simp [accessibilityWithoutBalance, accessibilityWithoutBalanceModel,
    SelectedEquilibriumSamplingSemanticsAt, EquilibriumSamplingSetupAt,
    EquilibriumSamplingRouteApplicableAt, EstablishedEquilibriumSamplingAt,
    EquilibriumSamplingModel.Setup,
    EquilibriumSamplingModel.NonvacuousEquilibriumSamplingAt,
    EquilibriumSamplingModel.TechnicalRouteApplicable, selectedModel, modelAt]

def balanceWithoutConvergence :
    EquilibriumSamplingContext
      TestDescription TestRegime Unit Unit where
  selectedDescription := .finiteModel
  selectedRegime := .asymptotic
  selectedUpdate := ()
  selectedEnsemble := ()
  validity := { validAt := fun _ _ => True }
  equilibriumTarget := fun _ _ => True
  detailedBalance := fun _ _ => True
  targetSpaceAccessibleBy := fun _ _ => True
  repeatedUpdatesConvergeTo := fun _ _ => False
  updateProducesEquilibriumEnsemble := fun _ _ _ _ => False
  selectedFiniteRunConverged := fun _ _ => False

def balanceWithoutConvergenceModel :
    EquilibriumSamplingModel TestDescription TestRegime Unit Unit :=
  balanceWithoutConvergence.selectedModel

theorem detailed_balance_does_not_supply_convergence :
    balanceWithoutConvergence.SelectedEquilibriumSamplingSemanticsAt
        balanceWithoutConvergenceModel ∧
      balanceWithoutConvergence.EquilibriumSamplingSetupAt
          balanceWithoutConvergenceModel ∧
        ¬balanceWithoutConvergence.EquilibrationCalculationAt
            balanceWithoutConvergenceModel ∧
          ¬balanceWithoutConvergenceModel.RepeatedUpdatesConverge ∧
            ¬balanceWithoutConvergence.EquilibriumSamplingRouteApplicableAt
                balanceWithoutConvergenceModel ∧
              ¬balanceWithoutConvergence.EstablishedEquilibriumSamplingAt
                balanceWithoutConvergenceModel := by
  simp [balanceWithoutConvergence, balanceWithoutConvergenceModel,
    SelectedEquilibriumSamplingSemanticsAt, EquilibriumSamplingSetupAt,
    EquilibrationCalculationAt, EquilibriumSamplingRouteApplicableAt,
    EstablishedEquilibriumSamplingAt, EquilibriumSamplingModel.Setup,
    EquilibriumSamplingModel.NonvacuousEquilibriumSamplingAt,
    EquilibriumSamplingModel.EquilibrationCalculation,
    EquilibriumSamplingModel.TechnicalRouteApplicable,
    EquilibriumSamplingModel.RepeatedUpdatesConverge, selectedModel, modelAt]

theorem balance_and_accessibility_do_not_supply_equilibration_calculation :
    balanceWithoutConvergence.EquilibriumSamplingSetupAt
        balanceWithoutConvergenceModel ∧
      ¬balanceWithoutConvergence.EquilibrationCalculationAt
        balanceWithoutConvergenceModel :=
  ⟨detailed_balance_does_not_supply_convergence.2.1,
    detailed_balance_does_not_supply_convergence.2.2.1⟩

def convergenceWithoutEquilibriumTarget :
    EquilibriumSamplingContext
      TestDescription TestRegime Unit Unit where
  selectedDescription := .finiteModel
  selectedRegime := .asymptotic
  selectedUpdate := ()
  selectedEnsemble := ()
  validity := { validAt := fun _ _ => True }
  equilibriumTarget := fun _ _ => False
  detailedBalance := fun _ _ => True
  targetSpaceAccessibleBy := fun _ _ => True
  repeatedUpdatesConvergeTo := fun _ _ => True
  updateProducesEquilibriumEnsemble := fun _ _ _ _ => False
  selectedFiniteRunConverged := fun _ _ => False

def convergenceWithoutEquilibriumTargetModel :
    EquilibriumSamplingModel TestDescription TestRegime Unit Unit :=
  convergenceWithoutEquilibriumTarget.selectedModel

theorem convergence_to_a_label_does_not_identify_an_equilibrium_target :
    convergenceWithoutEquilibriumTarget.SelectedEquilibriumSamplingSemanticsAt
        convergenceWithoutEquilibriumTargetModel ∧
      convergenceWithoutEquilibriumTargetModel.RepeatedUpdatesConverge ∧
        ¬convergenceWithoutEquilibriumTargetModel.equilibriumTarget
            convergenceWithoutEquilibriumTargetModel.description
            convergenceWithoutEquilibriumTargetModel.ensemble ∧
          ¬convergenceWithoutEquilibriumTarget.EquilibriumSamplingSetupAt
              convergenceWithoutEquilibriumTargetModel ∧
            ¬convergenceWithoutEquilibriumTarget.EquilibriumSamplingRouteApplicableAt
                convergenceWithoutEquilibriumTargetModel ∧
              ¬convergenceWithoutEquilibriumTarget.EstablishedEquilibriumSamplingAt
                convergenceWithoutEquilibriumTargetModel := by
  simp [convergenceWithoutEquilibriumTarget,
    convergenceWithoutEquilibriumTargetModel,
    SelectedEquilibriumSamplingSemanticsAt, EquilibriumSamplingSetupAt,
    EquilibriumSamplingRouteApplicableAt, EstablishedEquilibriumSamplingAt,
    EquilibriumSamplingModel.Setup,
    EquilibriumSamplingModel.NonvacuousEquilibriumSamplingAt,
    EquilibriumSamplingModel.TechnicalRouteApplicable,
    EquilibriumSamplingModel.RepeatedUpdatesConverge, selectedModel, modelAt]

def convergenceWithoutInterpretation :
    EquilibriumSamplingContext
      TestDescription TestRegime Unit Unit where
  selectedDescription := .finiteModel
  selectedRegime := .asymptotic
  selectedUpdate := ()
  selectedEnsemble := ()
  validity := { validAt := fun _ _ => True }
  equilibriumTarget := fun _ _ => True
  detailedBalance := fun _ _ => True
  targetSpaceAccessibleBy := fun _ _ => True
  repeatedUpdatesConvergeTo := fun _ _ => True
  updateProducesEquilibriumEnsemble := fun _ _ _ _ => False
  selectedFiniteRunConverged := fun _ _ => False

def convergenceWithoutInterpretationModel :
    EquilibriumSamplingModel TestDescription TestRegime Unit Unit :=
  convergenceWithoutInterpretation.selectedModel

theorem convergence_does_not_supply_the_equilibrium_interpretation_bridge :
    convergenceWithoutInterpretation.SelectedEquilibriumSamplingSemanticsAt
        convergenceWithoutInterpretationModel ∧
      convergenceWithoutInterpretation.EquilibriumSamplingSetupAt
          convergenceWithoutInterpretationModel ∧
        convergenceWithoutInterpretation.EquilibrationCalculationAt
            convergenceWithoutInterpretationModel ∧
          convergenceWithoutInterpretationModel.RepeatedUpdatesConverge ∧
            ¬convergenceWithoutInterpretation.EquilibriumInterpretationBridgeAt
                convergenceWithoutInterpretationModel ∧
              ¬convergenceWithoutInterpretationModel.SelectedEquilibriumEnsemble ∧
                ¬convergenceWithoutInterpretation.EquilibriumSamplingRouteApplicableAt
                    convergenceWithoutInterpretationModel ∧
                  ¬convergenceWithoutInterpretation.EstablishedEquilibriumSamplingAt
                    convergenceWithoutInterpretationModel := by
  simp [convergenceWithoutInterpretation, convergenceWithoutInterpretationModel,
    SelectedEquilibriumSamplingSemanticsAt, EquilibriumSamplingSetupAt,
    EquilibrationCalculationAt, EquilibriumInterpretationBridgeAt,
    EquilibriumSamplingRouteApplicableAt, EstablishedEquilibriumSamplingAt,
    EquilibriumSamplingModel.Setup,
    EquilibriumSamplingModel.NonvacuousEquilibriumSamplingAt,
    EquilibriumSamplingModel.EquilibrationCalculation,
    EquilibriumSamplingModel.EquilibriumInterpretationBridge,
    EquilibriumSamplingModel.TechnicalRouteApplicable,
    EquilibriumSamplingModel.RepeatedUpdatesConverge,
    EquilibriumSamplingModel.SelectedEquilibriumEnsemble, selectedModel,
    modelAt]

def asymptoticWithoutSelectedFiniteRun :
    EquilibriumSamplingContext
      TestDescription TestRegime Unit Unit where
  selectedDescription := .finiteModel
  selectedRegime := .asymptotic
  selectedUpdate := ()
  selectedEnsemble := ()
  validity := { validAt := fun _ _ => True }
  equilibriumTarget := fun _ _ => True
  detailedBalance := fun _ _ => True
  targetSpaceAccessibleBy := fun _ _ => True
  repeatedUpdatesConvergeTo := fun _ _ => True
  updateProducesEquilibriumEnsemble := fun _ _ _ _ => True
  selectedFiniteRunConverged := fun _ _ => False

def asymptoticWithoutSelectedFiniteRunModel :
    EquilibriumSamplingModel TestDescription TestRegime Unit Unit :=
  asymptoticWithoutSelectedFiniteRun.selectedModel

theorem established_equilibrium_sampling_does_not_certify_a_finite_run :
    asymptoticWithoutSelectedFiniteRun.EstablishedEquilibriumSamplingAt
        asymptoticWithoutSelectedFiniteRunModel ∧
      ¬asymptoticWithoutSelectedFiniteRun.selectedFiniteRunConverged
        () () := by
  exact
    ⟨⟨rfl, ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩⟩, id⟩

/--
The complete structural explanation remains asymptotic and does not certify
the paper-local predicate that one selected finite run has converged.
-/
theorem structural_equilibrium_sampling_does_not_certify_a_finite_run :
    (asymptoticWithoutSelectedFiniteRun
      |>.RouteStructuralEquilibriumSamplingExplanationAt
        asymptoticWithoutSelectedFiniteRunModel) ∧
      ¬asymptoticWithoutSelectedFiniteRun.selectedFiniteRunConverged
        () () := by
  have applicable :
      asymptoticWithoutSelectedFiniteRun
        |>.EquilibriumSamplingRouteApplicableAt
          asymptoticWithoutSelectedFiniteRunModel := by
    simp [EquilibriumSamplingRouteApplicableAt,
      SelectedEquilibriumSamplingSemanticsAt,
      EquilibriumSamplingModel.TechnicalRouteApplicable,
      EquilibriumSamplingModel.Setup,
      EquilibriumSamplingModel.EquilibrationCalculation,
      EquilibriumSamplingModel.EquilibriumInterpretationBridge,
      asymptoticWithoutSelectedFiniteRun,
      asymptoticWithoutSelectedFiniteRunModel, selectedModel, modelAt]
  exact
    ⟨asymptoticWithoutSelectedFiniteRun
      |>.applicable_route_realizes_structural_equilibrium_sampling_explanation
        applicable,
      id⟩

/-!
The common route, established equilibrium-sampling endpoint, and ordinary
structural explanation do not determine whether the Metropolis accept/reject
derivation or Creutz heat-bath derivation obtained.
-/
theorem
    completed_sampling_route_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    asymptoticWithoutSelectedFiniteRun.EquilibriumSamplingRouteApplicableAt
        asymptoticWithoutSelectedFiniteRunModel ∧
      asymptoticWithoutSelectedFiniteRun.EstablishedEquilibriumSamplingAt
          asymptoticWithoutSelectedFiniteRunModel ∧
        asymptoticWithoutSelectedFiniteRun.RouteStructuralEquilibriumSamplingExplanationAt
            asymptoticWithoutSelectedFiniteRunModel ∧
          ¬asymptoticWithoutSelectedFiniteRun.RouteSourceStructuralEquilibriumSamplingExplanationAt
            asymptoticWithoutSelectedFiniteRunModel ()
              (fun _ : Unit => False) := by
  have applicable :
      asymptoticWithoutSelectedFiniteRun
        |>.EquilibriumSamplingRouteApplicableAt
          asymptoticWithoutSelectedFiniteRunModel :=
    ⟨rfl, ⟨trivial, trivial, trivial, trivial⟩,
      (fun _setup => trivial),
      (fun _setup _convergence => trivial)⟩
  have established :=
    asymptoticWithoutSelectedFiniteRun
      |>.applicable_route_establishes_equilibrium_sampling applicable
  have ordinary :=
    asymptoticWithoutSelectedFiniteRun
      |>.applicable_route_realizes_structural_equilibrium_sampling_explanation
        applicable
  refine ⟨applicable, established, ordinary, ?_⟩
  intro sourced
  exact
    asymptoticWithoutSelectedFiniteRun
      |>.source_structural_equilibrium_sampling_explanation_exposes_derivation
        sourced

theorem theory_model_grounded_equilibrium_sampling_does_not_certify_a_finite_run :
    (asymptoticWithoutSelectedFiniteRun
        |>.TheoryModelGroundedEquilibriumSamplingAt
          declaredEquilibriumSamplingInterpretation
          .selected .selected
          asymptoticWithoutSelectedFiniteRunModel) ∧
      ¬asymptoticWithoutSelectedFiniteRun.selectedFiniteRunConverged
        () () := by
  have established :=
    (established_equilibrium_sampling_does_not_certify_a_finite_run).1
  have grounding :
      asymptoticWithoutSelectedFiniteRun.TheoryModelGroundingAt
        declaredEquilibriumSamplingInterpretation
        .selected .selected
        asymptoticWithoutSelectedFiniteRunModel := by
    apply
      asymptoticWithoutSelectedFiniteRun
        |>.theory_model_inputs_establish_grounding
    · exact ⟨rfl, ⟨trivial, trivial, trivial, trivial⟩⟩
    · trivial
    · trivial
    · intro _claim _modelConclusion
      trivial
    · intro _claim _modelConclusion
      trivial
  exact
    ⟨⟨established, grounding⟩,
      id⟩

def outputsWithoutSetupContext :
    EquilibriumSamplingContext
      TestDescription TestRegime Unit Unit :=
  { asymptoticWithoutSelectedFiniteRun with
      validity := { validAt := fun _ _ => False } }

def outputsWithoutSetupModel :
    EquilibriumSamplingModel TestDescription TestRegime Unit Unit :=
  outputsWithoutSetupContext.selectedModel

theorem completed_sampling_outputs_without_setup_do_not_reconstruct_route :
    outputsWithoutSetupContext.SelectedEquilibriumSamplingSemanticsAt
        outputsWithoutSetupModel ∧
      ¬outputsWithoutSetupModel.validAt
          outputsWithoutSetupModel.description outputsWithoutSetupModel.regime ∧
        outputsWithoutSetupModel.equilibriumTarget
            outputsWithoutSetupModel.description outputsWithoutSetupModel.ensemble ∧
          outputsWithoutSetupModel.detailedBalance
              outputsWithoutSetupModel.update outputsWithoutSetupModel.ensemble ∧
            outputsWithoutSetupModel.targetSpaceAccessibleBy
                outputsWithoutSetupModel.update outputsWithoutSetupModel.ensemble ∧
              ¬outputsWithoutSetupContext.EquilibriumSamplingSetupAt
                  outputsWithoutSetupModel ∧
                outputsWithoutSetupContext.EquilibrationCalculationAt
                    outputsWithoutSetupModel ∧
                  outputsWithoutSetupModel.RepeatedUpdatesConverge ∧
                    outputsWithoutSetupContext.EquilibriumInterpretationBridgeAt
                        outputsWithoutSetupModel ∧
                      outputsWithoutSetupModel.SelectedEquilibriumEnsemble ∧
                        ¬outputsWithoutSetupContext.EquilibriumSamplingRouteApplicableAt
                            outputsWithoutSetupModel ∧
                          ¬outputsWithoutSetupContext.EstablishedEquilibriumSamplingAt
                            outputsWithoutSetupModel := by
  simp [outputsWithoutSetupContext, outputsWithoutSetupModel,
    asymptoticWithoutSelectedFiniteRun,
    SelectedEquilibriumSamplingSemanticsAt, EquilibriumSamplingSetupAt,
    EquilibrationCalculationAt, EquilibriumInterpretationBridgeAt,
    EquilibriumSamplingRouteApplicableAt, EstablishedEquilibriumSamplingAt,
    EquilibriumSamplingModel.Setup,
    EquilibriumSamplingModel.NonvacuousEquilibriumSamplingAt,
    EquilibriumSamplingModel.EquilibrationCalculation,
    EquilibriumSamplingModel.EquilibriumInterpretationBridge,
    EquilibriumSamplingModel.TechnicalRouteApplicable,
    EquilibriumSamplingModel.RepeatedUpdatesConverge,
    EquilibriumSamplingModel.SelectedEquilibriumEnsemble, selectedModel,
    modelAt]

/--
Convergence and equilibrium-production outputs can obtain while invalid model
validity blocks both the complete route and its structural explanation.
-/
theorem completed_sampling_phenomenon_without_setup_does_not_explain_itself :
    (outputsWithoutSetupContext.toStructuralExplanationContext
      outputsWithoutSetupModel).phenomenonObtains
        outputsWithoutSetupModel
          (outputsWithoutSetupModel
            |>.selectedAsymptoticEquilibriumSamplingPhenomenon)
        outputsWithoutSetupModel.regime ∧
      ¬(outputsWithoutSetupContext
        |>.EquilibriumSamplingRouteApplicableAt outputsWithoutSetupModel) ∧
        ¬(outputsWithoutSetupContext
          |>.RouteStructuralEquilibriumSamplingExplanationAt
            outputsWithoutSetupModel) := by
  have phenomenon :
      (outputsWithoutSetupContext.toStructuralExplanationContext
        outputsWithoutSetupModel).phenomenonObtains
          outputsWithoutSetupModel
            (outputsWithoutSetupModel
              |>.selectedAsymptoticEquilibriumSamplingPhenomenon)
          outputsWithoutSetupModel.regime := by
    simp [toStructuralExplanationContext,
      EquilibriumSamplingModel.SelectedAsymptoticEquilibriumSamplingAt,
      EquilibriumSamplingModel.RepeatedUpdatesConverge,
      EquilibriumSamplingModel.SelectedEquilibriumEnsemble,
      outputsWithoutSetupContext, outputsWithoutSetupModel,
      asymptoticWithoutSelectedFiniteRun, selectedModel, modelAt]
  have noRoute :
      ¬(outputsWithoutSetupContext
        |>.EquilibriumSamplingRouteApplicableAt outputsWithoutSetupModel) := by
    intro route
    exact route.2.1.1
  have noExplanation :
      ¬(outputsWithoutSetupContext
        |>.RouteStructuralEquilibriumSamplingExplanationAt
          outputsWithoutSetupModel) := by
    intro explanation
    rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
    exact noRoute satisfied.2.2.2
  exact ⟨phenomenon, noRoute, noExplanation⟩

/--
Asymptotic convergence without the equilibrium interpretation supplies
neither the selected sampling phenomenon nor its structural explanation.
-/
theorem convergence_without_interpretation_does_not_realize_sampling_explanation :
    convergenceWithoutInterpretationModel.RepeatedUpdatesConverge ∧
      ¬(convergenceWithoutInterpretation.toStructuralExplanationContext
        convergenceWithoutInterpretationModel).phenomenonObtains
          convergenceWithoutInterpretationModel
            (convergenceWithoutInterpretationModel
              |>.selectedAsymptoticEquilibriumSamplingPhenomenon)
          convergenceWithoutInterpretationModel.regime ∧
        ¬(convergenceWithoutInterpretation
          |>.RouteStructuralEquilibriumSamplingExplanationAt
            convergenceWithoutInterpretationModel) := by
  have convergence :
      convergenceWithoutInterpretationModel.RepeatedUpdatesConverge := by
    trivial
  have noPhenomenon :
      ¬(convergenceWithoutInterpretation.toStructuralExplanationContext
        convergenceWithoutInterpretationModel).phenomenonObtains
          convergenceWithoutInterpretationModel
            (convergenceWithoutInterpretationModel
              |>.selectedAsymptoticEquilibriumSamplingPhenomenon)
          convergenceWithoutInterpretationModel.regime := by
    intro obtains
    exact obtains.2.2.2.2
  have noExplanation :
      ¬(convergenceWithoutInterpretation
        |>.RouteStructuralEquilibriumSamplingExplanationAt
          convergenceWithoutInterpretationModel) := by
    intro explanation
    exact noPhenomenon
      (structural_explanation_entails_explained_phenomenon
        (convergenceWithoutInterpretation.toStructuralExplanationContext
          convergenceWithoutInterpretationModel)
        convergenceWithoutInterpretationModel
        (convergenceWithoutInterpretationModel
          |>.selectedAsymptoticEquilibriumSamplingPhenomenon)
        convergenceWithoutInterpretationModel.regime explanation)
  exact ⟨convergence, noPhenomenon, noExplanation⟩

def vacuousCalculationAndBridgeWithoutSetup :
    EquilibriumSamplingContext
      TestDescription TestRegime Unit Unit where
  selectedDescription := .finiteModel
  selectedRegime := .asymptotic
  selectedUpdate := ()
  selectedEnsemble := ()
  validity := { validAt := fun _ _ => False }
  equilibriumTarget := fun _ _ => False
  detailedBalance := fun _ _ => False
  targetSpaceAccessibleBy := fun _ _ => False
  repeatedUpdatesConvergeTo := fun _ _ => False
  updateProducesEquilibriumEnsemble := fun _ _ _ _ => False
  selectedFiniteRunConverged := fun _ _ => False

def vacuousCalculationAndBridgeWithoutSetupModel :
    EquilibriumSamplingModel TestDescription TestRegime Unit Unit :=
  vacuousCalculationAndBridgeWithoutSetup.selectedModel

theorem implication_valued_calculation_and_bridge_without_setup_are_not_applicable :
    vacuousCalculationAndBridgeWithoutSetup.EquilibrationCalculationAt
        vacuousCalculationAndBridgeWithoutSetupModel ∧
      (vacuousCalculationAndBridgeWithoutSetup
        |>.EquilibriumInterpretationBridgeAt
          vacuousCalculationAndBridgeWithoutSetupModel) ∧
      ¬vacuousCalculationAndBridgeWithoutSetup.EquilibriumSamplingSetupAt
        vacuousCalculationAndBridgeWithoutSetupModel ∧
      ¬(vacuousCalculationAndBridgeWithoutSetup
        |>.EquilibriumSamplingRouteApplicableAt
          vacuousCalculationAndBridgeWithoutSetupModel) ∧
      ¬(vacuousCalculationAndBridgeWithoutSetup
        |>.EstablishedEquilibriumSamplingAt
          vacuousCalculationAndBridgeWithoutSetupModel) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact setup.1
  · intro applicable
    exact applicable.2.1.1
  · intro established
    exact established.2.1

/--
The implication-valued calculation and interpretation bridge can both hold
when every direct sampling relation is false. They therefore do not by
themselves exhibit an inhabited equilibrium-sampling route.
-/
theorem
    implication_valued_calculation_and_bridge_without_setup_do_not_exhibit_nonvacuous_sampling :
    vacuousCalculationAndBridgeWithoutSetup.EquilibrationCalculationAt
        vacuousCalculationAndBridgeWithoutSetupModel ∧
      (vacuousCalculationAndBridgeWithoutSetup
        |>.EquilibriumInterpretationBridgeAt
          vacuousCalculationAndBridgeWithoutSetupModel) ∧
      ¬(vacuousCalculationAndBridgeWithoutSetupModel
        |>.NonvacuousEquilibriumSamplingAt) := by
  refine
    ⟨implication_valued_calculation_and_bridge_without_setup_are_not_applicable.1,
      implication_valued_calculation_and_bridge_without_setup_are_not_applicable.2.1,
      ?_⟩
  simp [EquilibriumSamplingModel.NonvacuousEquilibriumSamplingAt,
    vacuousCalculationAndBridgeWithoutSetupModel,
    vacuousCalculationAndBridgeWithoutSetup, selectedModel, modelAt]

theorem absent_equilibrium_sampling_setup_cannot_supply_theory_model_grounding :
    ¬vacuousCalculationAndBridgeWithoutSetup.TheoryModelGroundingAt
      declaredEquilibriumSamplingInterpretation
      TestTheory.selected TestWorld.selected
      vacuousCalculationAndBridgeWithoutSetupModel := by
  intro grounding
  have selectedSetup :=
    vacuousCalculationAndBridgeWithoutSetup
      |>.theory_model_grounding_exposes_selected_setup grounding
  exact selectedSetup.2.1

theorem completed_equilibrium_sampling_does_not_supply_theory_model_grounding :
    asymptoticWithoutSelectedFiniteRun.EstablishedEquilibriumSamplingAt
        asymptoticWithoutSelectedFiniteRunModel ∧
      ¬asymptoticWithoutSelectedFiniteRun.TheoryModelGroundingAt
        rejectedEquilibriumSamplingInterpretation
        .selected .selected
        asymptoticWithoutSelectedFiniteRunModel := by
  constructor
  · exact
      established_equilibrium_sampling_does_not_certify_a_finite_run.1
  · intro grounding
    have established :=
      established_equilibrium_sampling_does_not_certify_a_finite_run.1
    have modelConclusion :
        (asymptoticWithoutSelectedFiniteRun.toTheoryModelContext
          rejectedEquilibriumSamplingInterpretation).modelEntails
            asymptoticWithoutSelectedFiniteRunModel
            .selectedEquilibriumEnsemble () :=
      ⟨established.1,
        asymptoticWithoutSelectedFiniteRun
          |>.established_sampling_realizes_every_shared_claim
            established .selectedEquilibriumEnsemble⟩
    exact
      (grounding.1.2 .selectedEquilibriumEnsemble modelConclusion).2

def declaredClaimsGroundingWithoutSamplingRoute :
    balanceWithoutConvergence.TheoryModelGroundingAt
      declaredEquilibriumSamplingInterpretation
      TestTheory.selected TestWorld.selected
      balanceWithoutConvergenceModel := by
  apply
    balanceWithoutConvergence
      |>.theory_model_inputs_establish_grounding
  · exact ⟨rfl, ⟨trivial, trivial, trivial, trivial⟩⟩
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_sampling_route :
    balanceWithoutConvergence.TheoryModelGroundingAt
        declaredEquilibriumSamplingInterpretation
        TestTheory.selected TestWorld.selected
        balanceWithoutConvergenceModel ∧
      ¬balanceWithoutConvergence.EquilibriumSamplingRouteApplicableAt
        balanceWithoutConvergenceModel := by
  refine ⟨declaredClaimsGroundingWithoutSamplingRoute, ?_⟩
  intro route
  exact route.2.2.1 route.2.1

theorem theory_and_world_equilibrium_claims_do_not_reconstruct_sampling_route :
    (∀ claim,
      (balanceWithoutConvergence.toTheoryModelContext
        declaredEquilibriumSamplingInterpretation
          |>.theoryEntails
            (equilibriumSamplingTheoryAt
              .selected balanceWithoutConvergenceModel)
            claim ())) ∧
      (∀ claim,
        (balanceWithoutConvergence.toTheoryModelContext
          declaredEquilibriumSamplingInterpretation
            |>.trueIn
            (equilibriumSamplingWorldAt
              .selected balanceWithoutConvergenceModel)
            claim ())) ∧
      ¬balanceWithoutConvergence.EquilibriumSamplingRouteApplicableAt
        balanceWithoutConvergenceModel := by
  refine
    ⟨(fun _ => ⟨trivial, trivial⟩),
      (fun _ => ⟨trivial, trivial⟩),
      theory_model_grounding_does_not_supply_sampling_route.2⟩

/--
A finite witness of the Metropolis--Creutz shared route.  Every retained
sampling relation holds exactly on the selected description, regime, update,
and ensemble, while the paper-local selected finite run remains unestablished.
-/
def selectedSemanticsContext :
    EquilibriumSamplingContext Bool Bool Bool Bool where
  selectedDescription := false
  selectedRegime := false
  selectedUpdate := false
  selectedEnsemble := false
  validity :=
    { validAt := fun description regime =>
        description = false ∧ regime = false }
  equilibriumTarget := fun description ensemble =>
    description = false ∧ ensemble = false
  detailedBalance := fun update ensemble =>
    update = false ∧ ensemble = false
  targetSpaceAccessibleBy := fun update ensemble =>
    update = false ∧ ensemble = false
  repeatedUpdatesConvergeTo := fun update ensemble =>
    update = false ∧ ensemble = false
  updateProducesEquilibriumEnsemble :=
    fun description regime update ensemble =>
      description = false ∧ regime = false ∧
        update = false ∧ ensemble = false
  selectedFiniteRunConverged := fun _ _ => False

def selectedSemanticsModel :
    EquilibriumSamplingModel Bool Bool Bool Bool :=
  selectedSemanticsContext.selectedModel

def changedDescriptionModel :
    EquilibriumSamplingModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with description := true }

def changedRegimeModel :
    EquilibriumSamplingModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with regime := true }

def changedUpdateModel :
    EquilibriumSamplingModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with update := true }

def changedEnsembleModel :
    EquilibriumSamplingModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with ensemble := true }

def changedValidityRelationModel :
    EquilibriumSamplingModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with validAt := fun _ _ => False }

def changedEquilibriumTargetRelationModel :
    EquilibriumSamplingModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with equilibriumTarget := fun _ _ => False }

def changedDetailedBalanceRelationModel :
    EquilibriumSamplingModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with detailedBalance := fun _ _ => False }

def changedTargetSpaceAccessibilityRelationModel :
    EquilibriumSamplingModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      targetSpaceAccessibleBy := fun _ _ => False }

def changedConvergenceRelationModel :
    EquilibriumSamplingModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      repeatedUpdatesConvergeTo := fun _ _ => False }

def changedEquilibriumProductionRelationModel :
    EquilibriumSamplingModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      updateProducesEquilibriumEnsemble := fun _ _ _ _ => False }

inductive SelectedEquilibriumSamplingIndex where
  | description
  | regime
  | update
  | ensemble
deriving DecidableEq, Repr

def mutateSelectedEquilibriumSamplingIndex :
    SelectedEquilibriumSamplingIndex →
      EquilibriumSamplingModel Bool Bool Bool Bool
  | .description => changedDescriptionModel
  | .regime => changedRegimeModel
  | .update => changedUpdateModel
  | .ensemble => changedEnsembleModel

inductive EquilibriumSamplingRetainedFamily where
  | validity
  | equilibriumTarget
  | detailedBalance
  | targetSpaceAccessibility
  | convergence
  | equilibriumProduction
deriving DecidableEq, Repr

def mutateEquilibriumSamplingRetainedFamily :
    EquilibriumSamplingRetainedFamily →
      EquilibriumSamplingModel Bool Bool Bool Bool
  | .validity => changedValidityRelationModel
  | .equilibriumTarget => changedEquilibriumTargetRelationModel
  | .detailedBalance => changedDetailedBalanceRelationModel
  | .targetSpaceAccessibility =>
      changedTargetSpaceAccessibilityRelationModel
  | .convergence => changedConvergenceRelationModel
  | .equilibriumProduction => changedEquilibriumProductionRelationModel

theorem direct_model_realizes_nonvacuous_equilibrium_sampling :
    selectedSemanticsModel.NonvacuousEquilibriumSamplingAt := by
  simp [EquilibriumSamplingModel.NonvacuousEquilibriumSamplingAt,
    selectedSemanticsModel, selectedSemanticsContext, selectedModel, modelAt]

theorem all_four_equilibrium_sampling_indices_change_direct_semantics
    (index : SelectedEquilibriumSamplingIndex) :
    selectedSemanticsModel.NonvacuousEquilibriumSamplingAt ∧
      ¬((mutateSelectedEquilibriumSamplingIndex index)
        |>.NonvacuousEquilibriumSamplingAt) := by
  refine ⟨direct_model_realizes_nonvacuous_equilibrium_sampling, ?_⟩
  cases index <;>
    simp [mutateSelectedEquilibriumSamplingIndex, changedDescriptionModel,
      changedRegimeModel, changedUpdateModel, changedEnsembleModel,
      EquilibriumSamplingModel.NonvacuousEquilibriumSamplingAt,
      selectedSemanticsModel, selectedSemanticsContext, selectedModel, modelAt]

theorem all_six_equilibrium_sampling_relation_families_change_direct_semantics
    (family : EquilibriumSamplingRetainedFamily) :
    selectedSemanticsModel.NonvacuousEquilibriumSamplingAt ∧
      ¬((mutateEquilibriumSamplingRetainedFamily family)
        |>.NonvacuousEquilibriumSamplingAt) := by
  refine ⟨direct_model_realizes_nonvacuous_equilibrium_sampling, ?_⟩
  cases family <;>
    simp [mutateEquilibriumSamplingRetainedFamily,
      changedValidityRelationModel, changedEquilibriumTargetRelationModel,
      changedDetailedBalanceRelationModel,
      changedTargetSpaceAccessibilityRelationModel,
      changedConvergenceRelationModel,
      changedEquilibriumProductionRelationModel,
      EquilibriumSamplingModel.NonvacuousEquilibriumSamplingAt,
      selectedSemanticsModel, selectedSemanticsContext, selectedModel, modelAt]

theorem selected_semantics_model_has_nonvacuous_equilibrium_sampling_route :
    selectedSemanticsContext.EstablishedEquilibriumSamplingAt
        selectedSemanticsModel ∧
      ¬selectedSemanticsContext.selectedFiniteRunConverged
        selectedSemanticsModel.update selectedSemanticsModel.ensemble := by
  simp [EquilibriumSamplingContext.EstablishedEquilibriumSamplingAt,
    EquilibriumSamplingModel.NonvacuousEquilibriumSamplingAt,
    EquilibriumSamplingContext.SelectedEquilibriumSamplingSemanticsAt,
    selectedSemanticsModel, selectedSemanticsContext, selectedModel, modelAt]

theorem all_four_selected_equilibrium_sampling_indices_are_semantically_active :
    selectedSemanticsContext.EquilibriumSamplingRouteApplicableAt
        selectedSemanticsModel ∧
      (¬changedDescriptionModel.Setup) ∧
      (¬changedRegimeModel.Setup) ∧
      (¬changedUpdateModel.Setup) ∧
      ¬changedEnsembleModel.Setup := by
  simp [EquilibriumSamplingContext.EquilibriumSamplingRouteApplicableAt,
    EquilibriumSamplingContext.SelectedEquilibriumSamplingSemanticsAt,
    EquilibriumSamplingModel.TechnicalRouteApplicable,
    EquilibriumSamplingModel.Setup,
    EquilibriumSamplingModel.EquilibrationCalculation,
    EquilibriumSamplingModel.EquilibriumInterpretationBridge,
    changedDescriptionModel, changedRegimeModel, changedUpdateModel,
    changedEnsembleModel, selectedSemanticsModel, selectedSemanticsContext,
    selectedModel, modelAt]

theorem all_six_equilibrium_sampling_relations_change_route_used_semantics :
    selectedSemanticsContext.EquilibriumSamplingRouteApplicableAt
        selectedSemanticsModel ∧
      (¬changedValidityRelationModel.Setup) ∧
      (¬changedEquilibriumTargetRelationModel.Setup) ∧
      (¬changedDetailedBalanceRelationModel.Setup) ∧
      (¬changedTargetSpaceAccessibilityRelationModel.Setup) ∧
      (¬changedConvergenceRelationModel.EquilibrationCalculation) ∧
      ¬changedEquilibriumProductionRelationModel.EquilibriumInterpretationBridge := by
  simp [EquilibriumSamplingContext.EquilibriumSamplingRouteApplicableAt,
    EquilibriumSamplingContext.SelectedEquilibriumSamplingSemanticsAt,
    EquilibriumSamplingModel.TechnicalRouteApplicable,
    EquilibriumSamplingModel.Setup,
    EquilibriumSamplingModel.EquilibrationCalculation,
    EquilibriumSamplingModel.EquilibriumInterpretationBridge,
    changedValidityRelationModel, changedEquilibriumTargetRelationModel,
    changedDetailedBalanceRelationModel,
    changedTargetSpaceAccessibilityRelationModel,
    changedConvergenceRelationModel,
    changedEquilibriumProductionRelationModel, selectedSemanticsModel,
    selectedSemanticsContext, selectedModel, modelAt]

theorem selected_equilibrium_sampling_indices_are_distinct :
    selectedSemanticsContext.SelectedEquilibriumSamplingSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedEquilibriumSamplingSemanticsAt
        changedDescriptionModel) ∧
      (¬selectedSemanticsContext.SelectedEquilibriumSamplingSemanticsAt
        changedRegimeModel) ∧
      (¬selectedSemanticsContext.SelectedEquilibriumSamplingSemanticsAt
        changedUpdateModel) ∧
      ¬selectedSemanticsContext.SelectedEquilibriumSamplingSemanticsAt
        changedEnsembleModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg (fun model => model.description) selected
    simp [
      changedDescriptionModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.regime) selected
    simp [
      changedRegimeModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.update) selected
    simp [
      changedUpdateModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.ensemble) selected
    simp [
      changedEnsembleModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed

theorem selected_equilibrium_sampling_relations_are_not_semantically_inert :
    (¬selectedSemanticsContext.SelectedEquilibriumSamplingSemanticsAt
        changedValidityRelationModel) ∧
      (¬selectedSemanticsContext.SelectedEquilibriumSamplingSemanticsAt
        changedEquilibriumTargetRelationModel) ∧
      (¬selectedSemanticsContext.SelectedEquilibriumSamplingSemanticsAt
        changedDetailedBalanceRelationModel) ∧
        (¬selectedSemanticsContext.SelectedEquilibriumSamplingSemanticsAt
          changedTargetSpaceAccessibilityRelationModel) ∧
          (¬selectedSemanticsContext.SelectedEquilibriumSamplingSemanticsAt
            changedConvergenceRelationModel) ∧
            ¬selectedSemanticsContext.SelectedEquilibriumSamplingSemanticsAt
              changedEquilibriumProductionRelationModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed :=
      congrArg (fun model => model.validAt false false) selected
    simp [
      changedValidityRelationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.equilibriumTarget false false) selected
    simp [
      changedEquilibriumTargetRelationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.detailedBalance false false) selected
    simp [
      changedDetailedBalanceRelationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.targetSpaceAccessibleBy false false)
        selected
    simp [
      changedTargetSpaceAccessibilityRelationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.repeatedUpdatesConvergeTo false false)
        selected
    simp [
      changedConvergenceRelationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model =>
          model.updateProducesEquilibriumEnsemble
            false false false false)
        selected
    simp [
      changedEquilibriumProductionRelationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed

theorem
    selected_equilibrium_sampling_indices_and_relations_are_not_semantically_inert :
    (selectedSemanticsContext.SelectedEquilibriumSamplingSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedEquilibriumSamplingSemanticsAt
        changedDescriptionModel) ∧
      (¬selectedSemanticsContext.SelectedEquilibriumSamplingSemanticsAt
        changedRegimeModel) ∧
      (¬selectedSemanticsContext.SelectedEquilibriumSamplingSemanticsAt
        changedUpdateModel) ∧
      ¬selectedSemanticsContext.SelectedEquilibriumSamplingSemanticsAt
        changedEnsembleModel) ∧
    ((¬selectedSemanticsContext.SelectedEquilibriumSamplingSemanticsAt
        changedValidityRelationModel) ∧
      (¬selectedSemanticsContext.SelectedEquilibriumSamplingSemanticsAt
        changedEquilibriumTargetRelationModel) ∧
      (¬selectedSemanticsContext.SelectedEquilibriumSamplingSemanticsAt
        changedDetailedBalanceRelationModel) ∧
        (¬selectedSemanticsContext.SelectedEquilibriumSamplingSemanticsAt
          changedTargetSpaceAccessibilityRelationModel) ∧
          (¬selectedSemanticsContext.SelectedEquilibriumSamplingSemanticsAt
            changedConvergenceRelationModel) ∧
            ¬selectedSemanticsContext.SelectedEquilibriumSamplingSemanticsAt
              changedEquilibriumProductionRelationModel) :=
  ⟨selected_equilibrium_sampling_indices_are_distinct,
    selected_equilibrium_sampling_relations_are_not_semantically_inert⟩

inductive PhysicalSamplingDescription where
  | molecularSuspension
  | latticeGaugeTheory
deriving DecidableEq, Repr

inductive PhysicalSamplingRegime where
  | molecularCanonical
  | gaugeCanonical
deriving DecidableEq, Repr

inductive PhysicalSamplingUpdate where
  | metropolisProposal
  | trappedProposal
  | gaugeHeatBath
deriving DecidableEq, Repr

inductive PhysicalSamplingEnsemble where
  | molecularBoltzmann
  | gaugeBoltzmann
  | inaccessibleSector
deriving DecidableEq, Repr

def physicalMetropolisSamplingContext :
    EquilibriumSamplingContext
      PhysicalSamplingDescription PhysicalSamplingRegime
        PhysicalSamplingUpdate PhysicalSamplingEnsemble where
  selectedDescription := .molecularSuspension
  selectedRegime := .molecularCanonical
  selectedUpdate := .metropolisProposal
  selectedEnsemble := .molecularBoltzmann
  validity.validAt
    | .molecularSuspension, .molecularCanonical => True
    | .latticeGaugeTheory, .gaugeCanonical => True
    | _, _ => False
  equilibriumTarget
    | .molecularSuspension, .molecularBoltzmann => True
    | .latticeGaugeTheory, .gaugeBoltzmann => True
    | _, _ => False
  detailedBalance
    | .metropolisProposal, .molecularBoltzmann => True
    | .trappedProposal, .molecularBoltzmann => True
    | .gaugeHeatBath, .gaugeBoltzmann => True
    | _, _ => False
  targetSpaceAccessibleBy
    | .metropolisProposal, .molecularBoltzmann => True
    | .gaugeHeatBath, .gaugeBoltzmann => True
    | _, _ => False
  repeatedUpdatesConvergeTo
    | .metropolisProposal, .molecularBoltzmann => True
    | .gaugeHeatBath, .gaugeBoltzmann => True
    | _, _ => False
  updateProducesEquilibriumEnsemble
    | .molecularSuspension, .molecularCanonical,
        .metropolisProposal, .molecularBoltzmann => True
    | .latticeGaugeTheory, .gaugeCanonical,
        .gaugeHeatBath, .gaugeBoltzmann => True
    | _, _, _, _ => False
  selectedFiniteRunConverged := fun _ _ => False

def physicalMetropolisSamplingModel :=
  physicalMetropolisSamplingContext.selectedModel

def physicalBalancedButTrappedSamplingContext :
    EquilibriumSamplingContext
      PhysicalSamplingDescription PhysicalSamplingRegime
        PhysicalSamplingUpdate PhysicalSamplingEnsemble :=
  { physicalMetropolisSamplingContext with
      selectedUpdate := .trappedProposal }

def physicalBalancedButTrappedSamplingModel :=
  physicalBalancedButTrappedSamplingContext.selectedModel

def physicalAccessibleWithoutConvergenceContext :
    EquilibriumSamplingContext
      PhysicalSamplingDescription PhysicalSamplingRegime
        PhysicalSamplingUpdate PhysicalSamplingEnsemble :=
  { physicalMetropolisSamplingContext with
      repeatedUpdatesConvergeTo
        | .gaugeHeatBath, .gaugeBoltzmann => True
        | _, _ => False }

def physicalAccessibleWithoutConvergenceModel :=
  physicalAccessibleWithoutConvergenceContext.selectedModel

def gaugeHeatBathSamplingControlContext :
    EquilibriumSamplingContext
      PhysicalSamplingDescription PhysicalSamplingRegime
        PhysicalSamplingUpdate PhysicalSamplingEnsemble :=
  { physicalMetropolisSamplingContext with
      selectedDescription := .latticeGaugeTheory
      selectedRegime := .gaugeCanonical
      selectedUpdate := .gaugeHeatBath
      selectedEnsemble := .gaugeBoltzmann }

def gaugeHeatBathSamplingControlModel :=
  gaugeHeatBathSamplingControlContext.selectedModel

theorem
    equilibrium_sampling_distinguishes_updates_targets_accessibility_convergence_and_controls :
    physicalMetropolisSamplingModel.update ≠
        gaugeHeatBathSamplingControlModel.update ∧
      physicalMetropolisSamplingModel.ensemble ≠
          gaugeHeatBathSamplingControlModel.ensemble ∧
        physicalBalancedButTrappedSamplingModel.detailedBalance
            .trappedProposal .molecularBoltzmann ∧
          ¬physicalBalancedButTrappedSamplingModel.targetSpaceAccessibleBy
              .trappedProposal .molecularBoltzmann ∧
            ¬physicalBalancedButTrappedSamplingModel.Setup ∧
              physicalAccessibleWithoutConvergenceModel.Setup ∧
                ¬physicalAccessibleWithoutConvergenceModel.repeatedUpdatesConvergeTo
                    .metropolisProposal .molecularBoltzmann ∧
                  ¬physicalMetropolisSamplingContext.selectedFiniteRunConverged
                      .metropolisProposal .molecularBoltzmann ∧
                    physicalMetropolisSamplingContext.EstablishedEquilibriumSamplingAt
                        physicalMetropolisSamplingModel ∧
                      gaugeHeatBathSamplingControlContext.EstablishedEquilibriumSamplingAt
                          gaugeHeatBathSamplingControlModel := by
  simp [physicalMetropolisSamplingContext, physicalMetropolisSamplingModel,
    physicalBalancedButTrappedSamplingContext,
    physicalBalancedButTrappedSamplingModel,
    physicalAccessibleWithoutConvergenceContext,
    physicalAccessibleWithoutConvergenceModel,
    gaugeHeatBathSamplingControlContext, gaugeHeatBathSamplingControlModel,
    EquilibriumSamplingModel.Setup,
    EquilibriumSamplingModel.NonvacuousEquilibriumSamplingAt,
    EstablishedEquilibriumSamplingAt, SelectedEquilibriumSamplingSemanticsAt,
    selectedModel, modelAt]

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalSamplingSource where
  | metropolisEtAl1953RigidDisk
  | creutz1980PureSU2
deriving DecidableEq, Repr

inductive PhysicalSamplingMechanism where
  | symmetricSingleParticleAcceptReject
  | fullGroupSingleLinkHeatBath
deriving DecidableEq, Repr

inductive PhysicalSamplingConfiguration where
  | oldParticleConfiguration
  | lowerEnergyParticleConfiguration
  | higherEnergyParticleConfiguration
  | rejectedOverlapParticleConfiguration
  | orderedGaugeConfiguration
  | randomizedGaugeConfiguration
  | thermalizedGaugeConfiguration
deriving DecidableEq, Repr

inductive PhysicalSamplingScopeClaim where
  | finiteCanonicalConfigurationSampling
  | finiteSU2HeatBathEquilibration
  | exactFiniteRunEquilibrium
  | universalFiniteMixingTime
  | thermodynamicLimitEquationOfState
  | zeroMonteCarloStatisticalError
  | phaseInterfacesHaveNoFiniteSizeEffect
  | gaugeFixingRequiredForHeatBath
  | heatBathIsMetropolisAcceptReject
  | pureSU2SimulationIncludesDynamicalQuarks
  | finiteLatticeProvesContinuumConfinement
deriving DecidableEq, Repr

structure PhysicalSourceEquilibriumSamplingReadout where
  source : PhysicalSamplingSource
  mechanism : PhysicalSamplingMechanism
  model :
    EquilibriumSamplingModel
      PhysicalSamplingDescription PhysicalSamplingRegime
        PhysicalSamplingUpdate PhysicalSamplingEnsemble
  oldConfiguration : PhysicalSamplingConfiguration
  downhillConfiguration : PhysicalSamplingConfiguration
  uphillConfiguration : PhysicalSamplingConfiguration
  rejectedConfiguration : PhysicalSamplingConfiguration
  actualPostRejectionConfiguration : PhysicalSamplingConfiguration
  orderedGaugeConfiguration : PhysicalSamplingConfiguration
  randomizedGaugeConfiguration : PhysicalSamplingConfiguration
  thermalizedGaugeConfiguration : PhysicalSamplingConfiguration
  finiteParticleCount : Nat
  physicalSpatialDimension : Nat
  periodicDirectionCount : Nat
  interactionEnergyOld : Real
  interactionEnergyDownhill : Real
  interactionEnergyUphill : Real
  uphillThermalEnergy : Real
  forwardProposalProbability : Real
  reverseProposalProbability : Real
  downhillAcceptanceProbability : Real
  uphillAcceptanceProbability : Real
  oldBoltzmannWeight : Real
  uphillBoltzmannWeight : Real
  canonicalMeasurementWeight : Real
  rejectedConfigurationCountContribution : Nat
  oldConfigurationRepeatedCountContribution : Nat
  candidateProposalCount : Nat
  acceptedProposalCount : Nat
  excludedOverlapProposalCount : Nat
  discardedThermalizationCycles : Nat
  productionCyclesLowerBound : Nat
  productionCyclesUpperBound : Nat
  measurementCycleSpacing : Nat
  gaugeMatrixDimension : Nat
  gaugeGeneratorCount : Nat
  latticeSpacetimeDimension : Nat
  latticeLinearSize : Nat
  comparisonLatticeLinearSize : Nat
  gaugeCouplingBeta : Real
  displayedIterationCount : Nat
  empiricalThermalizationSweepCount : Nat
  postEquilibrationFluctuationIterationCount : Nat
  groupConditionalBoltzmannWeight : Real
  compactInvariantMeasureWeight : Real
  heatBathConditionalNormalization : Real
  heatBathConditionalProbabilityDensity : Real
  sampledLoopSideLength : Nat
  finiteObservableStatisticalUncertainty : Real
  periodicConfigurationWrapRetained : Bool
  minimumImagePairDistanceRetained : Bool
  proposalSymmetryRetained : Bool
  localProposalAccessibilityRetained : Bool
  metropolisAcceptRejectRetained : Bool
  rejectedProposalRepeatsOldState : Bool
  uphillMoveUsesBoltzmannFactor : Bool
  downhillMoveAcceptedWithProbabilityOne : Bool
  hardDiskOverlapForbidden : Bool
  finiteStateSpaceConnectivityRetained : Bool
  asymptoticRepeatedUpdateConvergence : Bool
  selectedFiniteRunExactlyConverged : Bool
  phaseInterfaceFiniteSizeEffectsAbsent : Bool
  thermodynamicLimitExactlyEstablished : Bool
  pureSU2GaugeFieldsRetained : Bool
  fullCompactGroupDrawRetained : Bool
  conditionalSingleLinkBoltzmannDrawRetained : Bool
  groupInvariantHaarMeasureRetained : Bool
  gaugeFixingRequired : Bool
  orderedAndRandomStartsCompared : Bool
  independentStartsDiagnoseEquilibration : Bool
  finiteSamplingUncertaintyRetained : Bool
  exactContinuumConfinementProved : Bool
  dynamicalQuarksIncluded : Bool

noncomputable section

def physicalMetropolis1953SamplingReadout :
    PhysicalSourceEquilibriumSamplingReadout where
  source := .metropolisEtAl1953RigidDisk
  mechanism := .symmetricSingleParticleAcceptReject
  model := physicalMetropolisSamplingModel
  oldConfiguration := .oldParticleConfiguration
  downhillConfiguration := .lowerEnergyParticleConfiguration
  uphillConfiguration := .higherEnergyParticleConfiguration
  rejectedConfiguration := .rejectedOverlapParticleConfiguration
  actualPostRejectionConfiguration := .oldParticleConfiguration
  orderedGaugeConfiguration := .orderedGaugeConfiguration
  randomizedGaugeConfiguration := .randomizedGaugeConfiguration
  thermalizedGaugeConfiguration := .thermalizedGaugeConfiguration
  finiteParticleCount := 224
  physicalSpatialDimension := 2
  periodicDirectionCount := 2
  interactionEnergyOld := 1
  interactionEnergyDownhill := 0
  interactionEnergyUphill := 2
  uphillThermalEnergy := 1
  forwardProposalProbability := (1 / 2 : Real)
  reverseProposalProbability := (1 / 2 : Real)
  downhillAcceptanceProbability := 1
  uphillAcceptanceProbability := Real.exp (-1)
  oldBoltzmannWeight := 1
  uphillBoltzmannWeight := Real.exp (-1)
  canonicalMeasurementWeight := 1
  rejectedConfigurationCountContribution := 0
  oldConfigurationRepeatedCountContribution := 1
  candidateProposalCount := 2
  acceptedProposalCount := 1
  excludedOverlapProposalCount := 1
  discardedThermalizationCycles := 15
  productionCyclesLowerBound := 48
  productionCyclesUpperBound := 64
  measurementCycleSpacing := 16
  gaugeMatrixDimension := 0
  gaugeGeneratorCount := 0
  latticeSpacetimeDimension := 0
  latticeLinearSize := 0
  comparisonLatticeLinearSize := 0
  gaugeCouplingBeta := 0
  displayedIterationCount := 0
  empiricalThermalizationSweepCount := 0
  postEquilibrationFluctuationIterationCount := 0
  groupConditionalBoltzmannWeight := 0
  compactInvariantMeasureWeight := 0
  heatBathConditionalNormalization := 0
  heatBathConditionalProbabilityDensity := 0
  sampledLoopSideLength := 0
  finiteObservableStatisticalUncertainty := (1 / 8 : Real)
  periodicConfigurationWrapRetained := true
  minimumImagePairDistanceRetained := true
  proposalSymmetryRetained := true
  localProposalAccessibilityRetained := true
  metropolisAcceptRejectRetained := true
  rejectedProposalRepeatsOldState := true
  uphillMoveUsesBoltzmannFactor := true
  downhillMoveAcceptedWithProbabilityOne := true
  hardDiskOverlapForbidden := true
  finiteStateSpaceConnectivityRetained := true
  asymptoticRepeatedUpdateConvergence := true
  selectedFiniteRunExactlyConverged := false
  phaseInterfaceFiniteSizeEffectsAbsent := false
  thermodynamicLimitExactlyEstablished := false
  pureSU2GaugeFieldsRetained := false
  fullCompactGroupDrawRetained := false
  conditionalSingleLinkBoltzmannDrawRetained := false
  groupInvariantHaarMeasureRetained := false
  gaugeFixingRequired := false
  orderedAndRandomStartsCompared := false
  independentStartsDiagnoseEquilibration := false
  finiteSamplingUncertaintyRetained := true
  exactContinuumConfinementProved := false
  dynamicalQuarksIncluded := false

def physicalCreutz1980HeatBathReadout :
    PhysicalSourceEquilibriumSamplingReadout :=
  { physicalMetropolis1953SamplingReadout with
    source := .creutz1980PureSU2
    mechanism := .fullGroupSingleLinkHeatBath
    model := gaugeHeatBathSamplingControlModel
    oldConfiguration := .orderedGaugeConfiguration
    downhillConfiguration := .randomizedGaugeConfiguration
    uphillConfiguration := .thermalizedGaugeConfiguration
    rejectedConfiguration := .orderedGaugeConfiguration
    actualPostRejectionConfiguration := .thermalizedGaugeConfiguration
    finiteParticleCount := 0
    physicalSpatialDimension := 3
    periodicDirectionCount := 4
    forwardProposalProbability := 0
    reverseProposalProbability := 0
    downhillAcceptanceProbability := 0
    uphillAcceptanceProbability := 0
    oldBoltzmannWeight := 0
    uphillBoltzmannWeight := 0
    canonicalMeasurementWeight := 0
    rejectedConfigurationCountContribution := 0
    oldConfigurationRepeatedCountContribution := 0
    candidateProposalCount := 0
    acceptedProposalCount := 0
    excludedOverlapProposalCount := 0
    discardedThermalizationCycles := 0
    productionCyclesLowerBound := 0
    productionCyclesUpperBound := 0
    measurementCycleSpacing := 0
    gaugeMatrixDimension := 2
    gaugeGeneratorCount := 3
    latticeSpacetimeDimension := 4
    latticeLinearSize := 8
    comparisonLatticeLinearSize := 10
    gaugeCouplingBeta := (23 / 10 : Real)
    displayedIterationCount := 30
    empiricalThermalizationSweepCount := 20
    postEquilibrationFluctuationIterationCount := 5
    groupConditionalBoltzmannWeight := 2
    compactInvariantMeasureWeight := 1
    heatBathConditionalNormalization := 2
    heatBathConditionalProbabilityDensity := 1
    sampledLoopSideLength := 5
    finiteObservableStatisticalUncertainty := (1 / 10 : Real)
    minimumImagePairDistanceRetained := false
    proposalSymmetryRetained := false
    metropolisAcceptRejectRetained := false
    rejectedProposalRepeatsOldState := false
    uphillMoveUsesBoltzmannFactor := false
    downhillMoveAcceptedWithProbabilityOne := false
    hardDiskOverlapForbidden := false
    pureSU2GaugeFieldsRetained := true
    fullCompactGroupDrawRetained := true
    conditionalSingleLinkBoltzmannDrawRetained := true
    groupInvariantHaarMeasureRetained := true
    orderedAndRandomStartsCompared := true
    independentStartsDiagnoseEquilibration := true }

def PhysicalMetropolisFinitePeriodicSetupAt
    (readout : PhysicalSourceEquilibriumSamplingReadout) : Prop :=
  readout.source = .metropolisEtAl1953RigidDisk ∧
    readout.mechanism = .symmetricSingleParticleAcceptReject ∧
      readout.model.NonvacuousEquilibriumSamplingAt ∧
        readout.model.update = .metropolisProposal ∧
          readout.model.ensemble = .molecularBoltzmann ∧
            readout.finiteParticleCount = 224 ∧
              readout.physicalSpatialDimension = 2 ∧
                readout.periodicDirectionCount = 2 ∧
                  readout.periodicConfigurationWrapRetained = true ∧
                    readout.minimumImagePairDistanceRetained = true ∧
                      readout.localProposalAccessibilityRetained = true ∧
                        readout.finiteStateSpaceConnectivityRetained = true ∧
                          readout.metropolisAcceptRejectRetained = true

def PhysicalMetropolisAcceptanceBalanceAt
    (readout : PhysicalSourceEquilibriumSamplingReadout) : Prop :=
  PhysicalMetropolisFinitePeriodicSetupAt readout ∧
    readout.downhillConfiguration ≠ readout.oldConfiguration ∧
      readout.uphillConfiguration ≠ readout.oldConfiguration ∧
        readout.interactionEnergyDownhill < readout.interactionEnergyOld ∧
          readout.interactionEnergyOld < readout.interactionEnergyUphill ∧
            0 < readout.uphillThermalEnergy ∧
              0 < readout.forwardProposalProbability ∧
                readout.forwardProposalProbability =
                    readout.reverseProposalProbability ∧
                  readout.proposalSymmetryRetained = true ∧
                    readout.downhillAcceptanceProbability = 1 ∧
                      readout.uphillAcceptanceProbability =
                          Real.exp
                            (-(readout.interactionEnergyUphill -
                                readout.interactionEnergyOld) /
                              readout.uphillThermalEnergy) ∧
                        0 < readout.oldBoltzmannWeight ∧
                          readout.uphillBoltzmannWeight =
                              readout.oldBoltzmannWeight *
                                readout.uphillAcceptanceProbability ∧
                            readout.oldBoltzmannWeight *
                                  readout.forwardProposalProbability *
                                    readout.uphillAcceptanceProbability =
                              readout.uphillBoltzmannWeight *
                                  readout.reverseProposalProbability *
                                    readout.downhillAcceptanceProbability ∧
                              readout.uphillMoveUsesBoltzmannFactor = true ∧
                                readout.downhillMoveAcceptedWithProbabilityOne =
                                  true ∧
                                  readout.canonicalMeasurementWeight = 1

def PhysicalMetropolisRejectedProposalAccountingAt
    (readout : PhysicalSourceEquilibriumSamplingReadout) : Prop :=
  PhysicalMetropolisAcceptanceBalanceAt readout ∧
    readout.rejectedConfiguration ≠ readout.oldConfiguration ∧
      readout.actualPostRejectionConfiguration =
          readout.oldConfiguration ∧
        readout.rejectedConfigurationCountContribution = 0 ∧
          readout.oldConfigurationRepeatedCountContribution = 1 ∧
            readout.rejectedProposalRepeatsOldState = true ∧
              readout.hardDiskOverlapForbidden = true ∧
                readout.candidateProposalCount =
                  readout.acceptedProposalCount +
                    readout.excludedOverlapProposalCount ∧
                  0 < readout.excludedOverlapProposalCount

def PhysicalMetropolisFiniteNumericalEvidenceAt
    (readout : PhysicalSourceEquilibriumSamplingReadout) : Prop :=
  PhysicalMetropolisRejectedProposalAccountingAt readout ∧
    readout.discardedThermalizationCycles < 16 ∧
      readout.productionCyclesLowerBound = 48 ∧
        readout.productionCyclesUpperBound = 64 ∧
          readout.measurementCycleSpacing = 16 ∧
            0 < readout.finiteObservableStatisticalUncertainty ∧
              readout.finiteSamplingUncertaintyRetained = true ∧
                readout.selectedFiniteRunExactlyConverged = false ∧
                  readout.phaseInterfaceFiniteSizeEffectsAbsent = false ∧
                    readout.thermodynamicLimitExactlyEstablished = false

def PhysicalCreutzSU2HeatBathAt
    (readout : PhysicalSourceEquilibriumSamplingReadout) : Prop :=
  readout.source = .creutz1980PureSU2 ∧
    readout.mechanism = .fullGroupSingleLinkHeatBath ∧
      readout.model.NonvacuousEquilibriumSamplingAt ∧
        readout.model.update = .gaugeHeatBath ∧
          readout.model.ensemble = .gaugeBoltzmann ∧
            readout.gaugeMatrixDimension = 2 ∧
              readout.gaugeGeneratorCount = 3 ∧
                readout.latticeSpacetimeDimension = 4 ∧
                  readout.periodicDirectionCount = 4 ∧
                    readout.periodicConfigurationWrapRetained = true ∧
                      readout.pureSU2GaugeFieldsRetained = true ∧
                        readout.fullCompactGroupDrawRetained = true ∧
                          readout.conditionalSingleLinkBoltzmannDrawRetained =
                              true ∧
                            readout.groupInvariantHaarMeasureRetained = true ∧
                              0 < readout.groupConditionalBoltzmannWeight ∧
                                0 < readout.compactInvariantMeasureWeight ∧
                                  0 < readout.heatBathConditionalNormalization ∧
                                    readout.heatBathConditionalProbabilityDensity *
                                        readout.heatBathConditionalNormalization =
                                      readout.groupConditionalBoltzmannWeight *
                                        readout.compactInvariantMeasureWeight ∧
                                      readout.gaugeFixingRequired = false ∧
                                        readout.metropolisAcceptRejectRetained =
                                          false

def PhysicalCreutzIndependentStartDiagnosisAt
    (readout : PhysicalSourceEquilibriumSamplingReadout) : Prop :=
  PhysicalCreutzSU2HeatBathAt readout ∧
    readout.orderedGaugeConfiguration ≠
        readout.randomizedGaugeConfiguration ∧
      readout.randomizedGaugeConfiguration ≠
          readout.thermalizedGaugeConfiguration ∧
        readout.orderedAndRandomStartsCompared = true ∧
          readout.independentStartsDiagnoseEquilibration = true ∧
            readout.gaugeCouplingBeta = (23 / 10 : Real) ∧
              readout.displayedIterationCount = 30 ∧
                readout.empiricalThermalizationSweepCount = 20 ∧
                  readout.empiricalThermalizationSweepCount <
                      readout.displayedIterationCount ∧
                    readout.selectedFiniteRunExactlyConverged = false

def PhysicalCreutzFiniteGaugeMeasurementAt
    (readout : PhysicalSourceEquilibriumSamplingReadout) : Prop :=
  PhysicalCreutzIndependentStartDiagnosisAt readout ∧
    readout.latticeLinearSize = 8 ∧
      readout.comparisonLatticeLinearSize = 10 ∧
        readout.latticeLinearSize ≠
            readout.comparisonLatticeLinearSize ∧
          readout.sampledLoopSideLength = 5 ∧
            readout.postEquilibrationFluctuationIterationCount = 5 ∧
              0 < readout.finiteObservableStatisticalUncertainty ∧
                readout.finiteSamplingUncertaintyRetained = true ∧
                  readout.exactContinuumConfinementProved = false ∧
                    readout.dynamicalQuarksIncluded = false

def physicalMetropolisProposalAsymmetryControl :=
  { physicalMetropolis1953SamplingReadout with
    reverseProposalProbability := (1 / 3 : Real) }
def physicalMetropolisUphillAcceptedAlwaysControl :=
  { physicalMetropolis1953SamplingReadout with
    uphillAcceptanceProbability := 1 }
def physicalMetropolisRejectedStateDroppedControl :=
  { physicalMetropolis1953SamplingReadout with
    oldConfigurationRepeatedCountContribution := 0 }
def physicalMetropolisRejectedConfigurationCountedControl :=
  { physicalMetropolis1953SamplingReadout with
    rejectedConfigurationCountContribution := 1 }
def physicalMetropolisNoPeriodicWrapControl :=
  { physicalMetropolis1953SamplingReadout with
    periodicConfigurationWrapRetained := false }
def physicalMetropolisNoConfigurationAccessibilityControl :=
  { physicalMetropolis1953SamplingReadout with
    localProposalAccessibilityRetained := false }
def physicalMetropolisZeroParticleControl :=
  { physicalMetropolis1953SamplingReadout with
    finiteParticleCount := 0 }
def physicalMetropolisThreeDimensionalRunClaimedControl :=
  { physicalMetropolis1953SamplingReadout with
    physicalSpatialDimension := 3 }
def physicalMetropolisWrongProductionCycleCountControl :=
  { physicalMetropolis1953SamplingReadout with
    productionCyclesLowerBound := 16 }
def physicalMetropolisPhaseInterfaceErasedControl :=
  { physicalMetropolis1953SamplingReadout with
    phaseInterfaceFiniteSizeEffectsAbsent := true }
def physicalMetropolisExactThermodynamicLimitClaimedControl :=
  { physicalMetropolis1953SamplingReadout with
    thermodynamicLimitExactlyEstablished := true }
def physicalCreutzMetropolisProposalConflatedControl :=
  { physicalCreutz1980HeatBathReadout with
    metropolisAcceptRejectRetained := true }
def physicalCreutzFullGroupErasedControl :=
  { physicalCreutz1980HeatBathReadout with
    fullCompactGroupDrawRetained := false }
def physicalCreutzConditionalWeightErasedControl :=
  { physicalCreutz1980HeatBathReadout with
    conditionalSingleLinkBoltzmannDrawRetained := false }
def physicalCreutzHaarMeasureErasedControl :=
  { physicalCreutz1980HeatBathReadout with
    groupInvariantHaarMeasureRetained := false }
def physicalCreutzGaugeFixingRequiredControl :=
  { physicalCreutz1980HeatBathReadout with
    gaugeFixingRequired := true }
def physicalCreutzStartComparisonErasedControl :=
  { physicalCreutz1980HeatBathReadout with
    orderedAndRandomStartsCompared := false }
def physicalCreutzExactFiniteRunClaimedControl :=
  { physicalCreutz1980HeatBathReadout with
    selectedFiniteRunExactlyConverged := true }
def physicalCreutzZeroStatisticalErrorControl :=
  { physicalCreutz1980HeatBathReadout with
    finiteObservableStatisticalUncertainty := 0 }
def physicalCreutzContinuumConfinementClaimedControl :=
  { physicalCreutz1980HeatBathReadout with
    exactContinuumConfinementProved := true }
def physicalCreutzDynamicalQuarksClaimedControl :=
  { physicalCreutz1980HeatBathReadout with
    dynamicalQuarksIncluded := true }
def physicalCreutzWrongLatticeDimensionControl :=
  { physicalCreutz1980HeatBathReadout with
    latticeSpacetimeDimension := 3 }
def physicalCreutzWrongGaugeMatrixDimensionControl :=
  { physicalCreutz1980HeatBathReadout with
    gaugeMatrixDimension := 3 }

def physicalSamplingPossibility :
    PossibilityStatusContext PhysicalSamplingScopeClaim PhysicalSamplingSource where
  consideredPossibleAt
    | .universalFiniteMixingTime, .metropolisEtAl1953RigidDisk => True
    | .thermodynamicLimitEquationOfState,
        .metropolisEtAl1953RigidDisk => True
    | .finiteLatticeProvesContinuumConfinement,
        .creutz1980PureSU2 => True
    | .pureSU2SimulationIncludesDynamicalQuarks,
        .creutz1980PureSU2 => True
    | _, _ => False

def physicalSamplingEstablishment :
    EstablishmentStatusContext
      PhysicalSamplingScopeClaim PhysicalSamplingSource where
  establishedAt
    | .finiteCanonicalConfigurationSampling,
        .metropolisEtAl1953RigidDisk => True
    | .finiteSU2HeatBathEquilibration, .creutz1980PureSU2 => True
    | _, _ => False

theorem physical_metropolis_finite_periodic_canonical_sampling_is_nonvacuous :
    PhysicalMetropolisFinitePeriodicSetupAt
        physicalMetropolis1953SamplingReadout ∧
      physicalMetropolis1953SamplingReadout.finiteParticleCount = 224 := by
  norm_num [PhysicalMetropolisFinitePeriodicSetupAt,
    physicalMetropolis1953SamplingReadout,
    physicalMetropolisSamplingModel, physicalMetropolisSamplingContext,
    EquilibriumSamplingModel.NonvacuousEquilibriumSamplingAt,
    selectedModel, modelAt]

theorem physical_metropolis_boltzmann_accept_reject_balance_is_nonvacuous :
    PhysicalMetropolisAcceptanceBalanceAt
        physicalMetropolis1953SamplingReadout ∧
      physicalMetropolis1953SamplingReadout.downhillAcceptanceProbability =
        1 := by
  norm_num [PhysicalMetropolisAcceptanceBalanceAt,
    PhysicalMetropolisFinitePeriodicSetupAt,
    physicalMetropolis1953SamplingReadout,
    physicalMetropolisSamplingModel, physicalMetropolisSamplingContext,
    EquilibriumSamplingModel.NonvacuousEquilibriumSamplingAt,
    selectedModel, modelAt]
  simp [mul_comm]
  rfl

theorem physical_metropolis_rejected_old_state_accounting_is_nonvacuous :
    PhysicalMetropolisRejectedProposalAccountingAt
        physicalMetropolis1953SamplingReadout ∧
      physicalMetropolis1953SamplingReadout.actualPostRejectionConfiguration =
        .oldParticleConfiguration := by
  norm_num [PhysicalMetropolisRejectedProposalAccountingAt,
    PhysicalMetropolisAcceptanceBalanceAt,
    PhysicalMetropolisFinitePeriodicSetupAt,
    physicalMetropolis1953SamplingReadout,
    physicalMetropolisSamplingModel, physicalMetropolisSamplingContext,
    EquilibriumSamplingModel.NonvacuousEquilibriumSamplingAt,
    selectedModel, modelAt]
  simp [mul_comm]
  rfl

theorem physical_metropolis_finite_numerical_evidence_is_nonvacuous :
    PhysicalMetropolisFiniteNumericalEvidenceAt
        physicalMetropolis1953SamplingReadout ∧
      physicalMetropolis1953SamplingReadout.productionCyclesUpperBound =
        64 := by
  norm_num [PhysicalMetropolisFiniteNumericalEvidenceAt,
    PhysicalMetropolisRejectedProposalAccountingAt,
    PhysicalMetropolisAcceptanceBalanceAt,
    PhysicalMetropolisFinitePeriodicSetupAt,
    physicalMetropolis1953SamplingReadout,
    physicalMetropolisSamplingModel, physicalMetropolisSamplingContext,
    EquilibriumSamplingModel.NonvacuousEquilibriumSamplingAt,
    selectedModel, modelAt]
  simp [mul_comm]
  rfl

theorem physical_creutz_pure_su2_full_group_heat_bath_is_nonvacuous :
    PhysicalCreutzSU2HeatBathAt physicalCreutz1980HeatBathReadout ∧
      physicalCreutz1980HeatBathReadout.gaugeMatrixDimension = 2 := by
  norm_num [PhysicalCreutzSU2HeatBathAt,
    physicalCreutz1980HeatBathReadout,
    physicalMetropolis1953SamplingReadout,
    gaugeHeatBathSamplingControlModel,
    gaugeHeatBathSamplingControlContext,
    physicalMetropolisSamplingContext,
    EquilibriumSamplingModel.NonvacuousEquilibriumSamplingAt,
    selectedModel, modelAt]

theorem physical_creutz_independent_start_diagnosis_is_nonvacuous :
    PhysicalCreutzIndependentStartDiagnosisAt
        physicalCreutz1980HeatBathReadout ∧
      physicalCreutz1980HeatBathReadout.empiricalThermalizationSweepCount =
        20 := by
  norm_num [PhysicalCreutzIndependentStartDiagnosisAt,
    PhysicalCreutzSU2HeatBathAt,
    physicalCreutz1980HeatBathReadout,
    physicalMetropolis1953SamplingReadout,
    gaugeHeatBathSamplingControlModel,
    gaugeHeatBathSamplingControlContext,
    physicalMetropolisSamplingContext,
    EquilibriumSamplingModel.NonvacuousEquilibriumSamplingAt,
    selectedModel, modelAt]
  simp

theorem physical_creutz_finite_loop_measurement_is_nonvacuous :
    PhysicalCreutzFiniteGaugeMeasurementAt
        physicalCreutz1980HeatBathReadout ∧
      physicalCreutz1980HeatBathReadout.sampledLoopSideLength = 5 := by
  norm_num [PhysicalCreutzFiniteGaugeMeasurementAt,
    PhysicalCreutzIndependentStartDiagnosisAt,
    PhysicalCreutzSU2HeatBathAt,
    physicalCreutz1980HeatBathReadout,
    physicalMetropolis1953SamplingReadout,
    gaugeHeatBathSamplingControlModel,
    gaugeHeatBathSamplingControlContext,
    physicalMetropolisSamplingContext,
    EquilibriumSamplingModel.NonvacuousEquilibriumSamplingAt,
    selectedModel, modelAt]
  simp

theorem metropolis_uphill_and_downhill_acceptance_branches_are_distinct :
    physicalMetropolis1953SamplingReadout.downhillAcceptanceProbability = 1 ∧
      0 < physicalMetropolis1953SamplingReadout.uphillAcceptanceProbability ∧
        physicalMetropolis1953SamplingReadout.uphillAcceptanceProbability <
          1 ∧
          ¬PhysicalMetropolisAcceptanceBalanceAt
            physicalMetropolisUphillAcceptedAlwaysControl := by
  constructor
  · rfl
  constructor
  · exact Real.exp_pos _
  constructor
  · exact Real.exp_lt_one_iff.mpr (by norm_num)
  · intro accepted
    have formula := accepted.2.2.2.2.2.2.2.2.2.2
    have strict : Real.exp (-1) < 1 :=
      Real.exp_lt_one_iff.mpr (by norm_num)
    norm_num [physicalMetropolisUphillAcceptedAlwaysControl,
      physicalMetropolis1953SamplingReadout] at formula

theorem metropolis_pairwise_balance_requires_symmetric_reversible_proposal :
    physicalMetropolis1953SamplingReadout.forwardProposalProbability =
        physicalMetropolis1953SamplingReadout.reverseProposalProbability ∧
      ¬PhysicalMetropolisAcceptanceBalanceAt
        physicalMetropolisProposalAsymmetryControl := by
  norm_num [PhysicalMetropolisAcceptanceBalanceAt,
    physicalMetropolisProposalAsymmetryControl,
    physicalMetropolis1953SamplingReadout]

theorem metropolis_rejected_trial_must_repeat_the_old_configuration :
    physicalMetropolis1953SamplingReadout.actualPostRejectionConfiguration =
        physicalMetropolis1953SamplingReadout.oldConfiguration ∧
      physicalMetropolis1953SamplingReadout.rejectedConfigurationCountContribution =
          0 ∧
        physicalMetropolis1953SamplingReadout.oldConfigurationRepeatedCountContribution =
            1 ∧
          ¬PhysicalMetropolisRejectedProposalAccountingAt
            physicalMetropolisRejectedStateDroppedControl ∧
            ¬PhysicalMetropolisRejectedProposalAccountingAt
              physicalMetropolisRejectedConfigurationCountedControl := by
  norm_num [PhysicalMetropolisRejectedProposalAccountingAt,
    physicalMetropolisRejectedStateDroppedControl,
    physicalMetropolisRejectedConfigurationCountedControl,
    physicalMetropolis1953SamplingReadout]

theorem metropolis_periodic_wrap_and_accessibility_are_independent :
    ¬PhysicalMetropolisFinitePeriodicSetupAt
        physicalMetropolisNoPeriodicWrapControl ∧
      ¬PhysicalMetropolisFinitePeriodicSetupAt
        physicalMetropolisNoConfigurationAccessibilityControl := by
  norm_num [PhysicalMetropolisFinitePeriodicSetupAt,
    physicalMetropolisNoPeriodicWrapControl,
    physicalMetropolisNoConfigurationAccessibilityControl,
    physicalMetropolis1953SamplingReadout]

theorem metropolis_original_rigid_disk_run_has_224_particles_in_two_dimensions :
    physicalMetropolis1953SamplingReadout.finiteParticleCount = 224 ∧
      physicalMetropolis1953SamplingReadout.physicalSpatialDimension = 2 ∧
        ¬PhysicalMetropolisFinitePeriodicSetupAt
          physicalMetropolisZeroParticleControl ∧
          ¬PhysicalMetropolisFinitePeriodicSetupAt
            physicalMetropolisThreeDimensionalRunClaimedControl := by
  norm_num [PhysicalMetropolisFinitePeriodicSetupAt,
    physicalMetropolisZeroParticleControl,
    physicalMetropolisThreeDimensionalRunClaimedControl,
    physicalMetropolis1953SamplingReadout]

theorem metropolis_thermalization_and_production_cycles_are_distinct :
    physicalMetropolis1953SamplingReadout.discardedThermalizationCycles <
        16 ∧
      physicalMetropolis1953SamplingReadout.productionCyclesLowerBound =
          48 ∧
        physicalMetropolis1953SamplingReadout.productionCyclesUpperBound =
            64 ∧
          physicalMetropolis1953SamplingReadout.measurementCycleSpacing =
              16 ∧
            ¬PhysicalMetropolisFiniteNumericalEvidenceAt
              physicalMetropolisWrongProductionCycleCountControl := by
  norm_num [PhysicalMetropolisFiniteNumericalEvidenceAt,
    physicalMetropolisWrongProductionCycleCountControl,
    physicalMetropolis1953SamplingReadout]

theorem metropolis_finite_cycles_do_not_erase_phase_interfaces_or_limits :
    physicalMetropolis1953SamplingReadout.phaseInterfaceFiniteSizeEffectsAbsent =
        false ∧
      physicalMetropolis1953SamplingReadout.thermodynamicLimitExactlyEstablished =
          false ∧
        ¬PhysicalMetropolisFiniteNumericalEvidenceAt
          physicalMetropolisPhaseInterfaceErasedControl ∧
          ¬PhysicalMetropolisFiniteNumericalEvidenceAt
            physicalMetropolisExactThermodynamicLimitClaimedControl := by
  norm_num [PhysicalMetropolisFiniteNumericalEvidenceAt,
    physicalMetropolisPhaseInterfaceErasedControl,
    physicalMetropolisExactThermodynamicLimitClaimedControl,
    physicalMetropolis1953SamplingReadout]

theorem creutz_single_link_heat_bath_is_not_metropolis_accept_reject :
    physicalCreutz1980HeatBathReadout.fullCompactGroupDrawRetained = true ∧
      physicalCreutz1980HeatBathReadout.metropolisAcceptRejectRetained =
          false ∧
        ¬PhysicalCreutzSU2HeatBathAt
          physicalCreutzMetropolisProposalConflatedControl ∧
          ¬PhysicalCreutzSU2HeatBathAt
            physicalCreutzFullGroupErasedControl := by
  norm_num [PhysicalCreutzSU2HeatBathAt,
    physicalCreutzMetropolisProposalConflatedControl,
    physicalCreutzFullGroupErasedControl,
    physicalCreutz1980HeatBathReadout,
    physicalMetropolis1953SamplingReadout]

theorem creutz_conditional_update_requires_invariant_group_measure :
    physicalCreutz1980HeatBathReadout.heatBathConditionalProbabilityDensity *
        physicalCreutz1980HeatBathReadout.heatBathConditionalNormalization =
      physicalCreutz1980HeatBathReadout.groupConditionalBoltzmannWeight *
        physicalCreutz1980HeatBathReadout.compactInvariantMeasureWeight ∧
      ¬PhysicalCreutzSU2HeatBathAt
          physicalCreutzConditionalWeightErasedControl ∧
        ¬PhysicalCreutzSU2HeatBathAt
          physicalCreutzHaarMeasureErasedControl := by
  norm_num [PhysicalCreutzSU2HeatBathAt,
    physicalCreutzConditionalWeightErasedControl,
    physicalCreutzHaarMeasureErasedControl,
    physicalCreutz1980HeatBathReadout,
    physicalMetropolis1953SamplingReadout]

theorem creutz_ordered_and_random_starts_diagnose_not_prove_equilibrium :
    physicalCreutz1980HeatBathReadout.orderedGaugeConfiguration ≠
        physicalCreutz1980HeatBathReadout.randomizedGaugeConfiguration ∧
      physicalCreutz1980HeatBathReadout.independentStartsDiagnoseEquilibration =
          true ∧
        physicalCreutz1980HeatBathReadout.selectedFiniteRunExactlyConverged =
            false ∧
          ¬PhysicalCreutzIndependentStartDiagnosisAt
            physicalCreutzStartComparisonErasedControl ∧
            ¬PhysicalCreutzIndependentStartDiagnosisAt
              physicalCreutzExactFiniteRunClaimedControl := by
  norm_num [PhysicalCreutzIndependentStartDiagnosisAt,
    physicalCreutzStartComparisonErasedControl,
    physicalCreutzExactFiniteRunClaimedControl,
    physicalCreutz1980HeatBathReadout,
    physicalMetropolis1953SamplingReadout]
  simp

theorem creutz_thermalization_and_five_iteration_error_are_distinct :
    physicalCreutz1980HeatBathReadout.displayedIterationCount = 30 ∧
      physicalCreutz1980HeatBathReadout.empiricalThermalizationSweepCount =
          20 ∧
        physicalCreutz1980HeatBathReadout.postEquilibrationFluctuationIterationCount =
            5 ∧
          0 <
            physicalCreutz1980HeatBathReadout.finiteObservableStatisticalUncertainty ∧
            ¬PhysicalCreutzFiniteGaugeMeasurementAt
              physicalCreutzZeroStatisticalErrorControl := by
  norm_num [PhysicalCreutzFiniteGaugeMeasurementAt,
    physicalCreutzZeroStatisticalErrorControl,
    physicalCreutz1980HeatBathReadout,
    physicalMetropolis1953SamplingReadout]

theorem creutz_finite_su2_lattices_are_not_continuum_quark_theory :
    physicalCreutz1980HeatBathReadout.latticeSpacetimeDimension = 4 ∧
      physicalCreutz1980HeatBathReadout.gaugeMatrixDimension = 2 ∧
        physicalCreutz1980HeatBathReadout.gaugeGeneratorCount = 3 ∧
          ¬PhysicalCreutzSU2HeatBathAt
            physicalCreutzWrongLatticeDimensionControl ∧
            ¬PhysicalCreutzSU2HeatBathAt
              physicalCreutzWrongGaugeMatrixDimensionControl ∧
              ¬PhysicalCreutzFiniteGaugeMeasurementAt
                physicalCreutzContinuumConfinementClaimedControl ∧
                ¬PhysicalCreutzFiniteGaugeMeasurementAt
                  physicalCreutzDynamicalQuarksClaimedControl := by
  norm_num [PhysicalCreutzSU2HeatBathAt,
    PhysicalCreutzFiniteGaugeMeasurementAt,
    physicalCreutzWrongLatticeDimensionControl,
    physicalCreutzWrongGaugeMatrixDimensionControl,
    physicalCreutzContinuumConfinementClaimedControl,
    physicalCreutzDynamicalQuarksClaimedControl,
    physicalCreutz1980HeatBathReadout,
    physicalMetropolis1953SamplingReadout]

theorem creutz_gauge_fixing_is_not_required_for_heat_bath_sampling :
    physicalCreutz1980HeatBathReadout.gaugeFixingRequired = false ∧
      ¬PhysicalCreutzSU2HeatBathAt
        physicalCreutzGaugeFixingRequiredControl := by
  norm_num [PhysicalCreutzSU2HeatBathAt,
    physicalCreutzGaugeFixingRequiredControl,
    physicalCreutz1980HeatBathReadout,
    physicalMetropolis1953SamplingReadout]

theorem particle_accept_reject_and_compact_link_heat_bath_are_distinct :
    physicalMetropolis1953SamplingReadout.source ≠
        physicalCreutz1980HeatBathReadout.source ∧
      physicalMetropolis1953SamplingReadout.mechanism ≠
          physicalCreutz1980HeatBathReadout.mechanism ∧
        physicalMetropolis1953SamplingReadout.model.update ≠
          physicalCreutz1980HeatBathReadout.model.update ∧
          physicalMetropolis1953SamplingReadout.model.ensemble ≠
            physicalCreutz1980HeatBathReadout.model.ensemble := by
  simp [physicalMetropolis1953SamplingReadout,
    physicalCreutz1980HeatBathReadout,
    physicalMetropolisSamplingModel, physicalMetropolisSamplingContext,
    gaugeHeatBathSamplingControlModel,
    gaugeHeatBathSamplingControlContext, selectedModel, modelAt]

theorem equilibrium_sampling_source_overclaims_remain_epistemically_open :
    physicalSamplingPossibility.TentativeAt physicalSamplingEstablishment
        .universalFiniteMixingTime .metropolisEtAl1953RigidDisk ∧
      physicalSamplingPossibility.TentativeAt physicalSamplingEstablishment
          .thermodynamicLimitEquationOfState
            .metropolisEtAl1953RigidDisk ∧
        physicalSamplingPossibility.TentativeAt
            physicalSamplingEstablishment
            .finiteLatticeProvesContinuumConfinement
              .creutz1980PureSU2 ∧
          ¬physicalSamplingEstablishment.establishedAt
              .exactFiniteRunEquilibrium
                .metropolisEtAl1953RigidDisk ∧
            ¬physicalSamplingEstablishment.establishedAt
                .zeroMonteCarloStatisticalError
                  .creutz1980PureSU2 ∧
              ¬physicalSamplingEstablishment.establishedAt
                  .gaugeFixingRequiredForHeatBath
                    .creutz1980PureSU2 ∧
                ¬physicalSamplingEstablishment.establishedAt
                    .heatBathIsMetropolisAcceptReject
                      .creutz1980PureSU2 := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalSamplingPossibility, physicalSamplingEstablishment]

theorem
    sampling_sources_distinguish_periodic_accept_reject_su2_heat_baths_finite_runs_and_scope :
    PhysicalMetropolisFiniteNumericalEvidenceAt
        physicalMetropolis1953SamplingReadout ∧
      PhysicalCreutzFiniteGaugeMeasurementAt
          physicalCreutz1980HeatBathReadout ∧
        physicalMetropolis1953SamplingReadout.source ≠
            physicalCreutz1980HeatBathReadout.source ∧
          physicalMetropolis1953SamplingReadout.mechanism ≠
              physicalCreutz1980HeatBathReadout.mechanism ∧
            physicalMetropolis1953SamplingReadout.actualPostRejectionConfiguration =
              physicalMetropolis1953SamplingReadout.oldConfiguration ∧
              physicalCreutz1980HeatBathReadout.gaugeFixingRequired =
                  false ∧
                physicalSamplingPossibility.TentativeAt
                    physicalSamplingEstablishment
                    .thermodynamicLimitEquationOfState
                      .metropolisEtAl1953RigidDisk ∧
                  ¬physicalSamplingEstablishment.establishedAt
                      .exactFiniteRunEquilibrium
                        .creutz1980PureSU2 := by
  exact
    ⟨physical_metropolis_finite_numerical_evidence_is_nonvacuous.1,
      physical_creutz_finite_loop_measurement_is_nonvacuous.1,
      particle_accept_reject_and_compact_link_heat_bath_are_distinct.1,
      particle_accept_reject_and_compact_link_heat_bath_are_distinct.2.1,
      metropolis_rejected_trial_must_repeat_the_old_configuration.1,
      creutz_gauge_fixing_is_not_required_for_heat_bath_sampling.1,
      equilibrium_sampling_source_overclaims_remain_epistemically_open.2.1,
      by simp [physicalSamplingEstablishment]⟩

end

end Countermodels

end EquilibriumSamplingContext


/-! ## Actual finite stochastic updates

The discrete Monte Carlo routes in Jarzynski 1997 and Crooks 1999 need
normalized transition probabilities and a canonical invariant weight.
Stationarity, detailed balance, and equilibration remain different claims.
-/

structure FiniteTransitionKernel (State : Type uDescription) where
  transition : State -> State -> Real

namespace FiniteTransitionKernel

open scoped BigOperators

variable {State : Type uDescription} [Fintype State]

noncomputable section

def evolve (kernel : FiniteTransitionKernel State) (weight : State -> Real) (final : State) : Real :=
  ∑ initial, weight initial * kernel.transition initial final

def StochasticAt (kernel : FiniteTransitionKernel State) : Prop :=
  (∀ initial final, 0 ≤ kernel.transition initial final) ∧
    ∀ initial, ∑ final, kernel.transition initial final = 1

def NormalizedWeightsAt (weight : State -> Real) : Prop :=
  (∀ state, 0 ≤ weight state) ∧ ∑ state, weight state = 1

def StationaryAt (kernel : FiniteTransitionKernel State) (weight : State -> Real) : Prop :=
  ∀ state, kernel.evolve weight state = weight state

def DetailedBalanceAt (kernel : FiniteTransitionKernel State) (weight : State -> Real) : Prop :=
  ∀ initial final, weight initial * kernel.transition initial final =
    weight final * kernel.transition final initial

def NonvacuousFiniteStationaryUpdateAt
    (kernel : FiniteTransitionKernel State) (weight : State -> Real) : Prop :=
  kernel.StochasticAt ∧ NormalizedWeightsAt weight ∧ kernel.StationaryAt weight ∧
    ∃ initial final, 0 < weight initial * kernel.transition initial final

theorem normalized_weights_have_an_actual_positive_state
    {weight : State -> Real} (normalized : NormalizedWeightsAt weight) :
    ∃ state, 0 < weight state := by
  by_contra missing
  have zero (state : State) : weight state = 0 :=
    le_antisymm (le_of_not_gt (fun positive => missing ⟨state, positive⟩)) (normalized.1 state)
  have total : ∑ state, weight state = 0 := by simp [zero]
  linarith [normalized.2]

theorem stochastic_row_has_an_actual_positive_transition
    (kernel : FiniteTransitionKernel State) (stochastic : kernel.StochasticAt) (initial : State) :
    ∃ final, 0 < kernel.transition initial final := by
  by_contra missing
  have zero (final : State) : kernel.transition initial final = 0 :=
    le_antisymm (le_of_not_gt (fun positive => missing ⟨final, positive⟩)) (stochastic.1 initial final)
  have total : ∑ final, kernel.transition initial final = 0 := by simp [zero]
  linarith [stochastic.2 initial]

theorem actual_stochastic_evolution_preserves_normalization
    (kernel : FiniteTransitionKernel State) {weight : State -> Real}
    (stochastic : kernel.StochasticAt) (normalized : NormalizedWeightsAt weight) :
    NormalizedWeightsAt (kernel.evolve weight) := by
  constructor
  · intro final
    exact Finset.sum_nonneg (fun initial _ => mul_nonneg (normalized.1 initial) (stochastic.1 initial final))
  · unfold evolve
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, stochastic.2, mul_one]
    exact normalized.2

theorem actual_detailed_balance_derives_stationarity
    (kernel : FiniteTransitionKernel State) {weight : State -> Real}
    (stochastic : kernel.StochasticAt) (balance : kernel.DetailedBalanceAt weight) :
    kernel.StationaryAt weight := by
  intro final
  calc
    kernel.evolve weight final = ∑ initial, weight final * kernel.transition final initial := by
      apply Finset.sum_congr rfl
      intro initial _
      exact balance initial final
    _ = weight final * ∑ initial, kernel.transition final initial := by rw [Finset.mul_sum]
    _ = weight final := by rw [stochastic.2, mul_one]

theorem normalized_stationary_updates_have_a_nonvacuous_transition
    (kernel : FiniteTransitionKernel State) {weight : State -> Real}
    (stochastic : kernel.StochasticAt) (normalized : NormalizedWeightsAt weight)
    (stationary : kernel.StationaryAt weight) :
    kernel.NonvacuousFiniteStationaryUpdateAt weight := by
  obtain ⟨initial, possible⟩ := normalized_weights_have_an_actual_positive_state normalized
  obtain ⟨final, transition⟩ := kernel.stochastic_row_has_an_actual_positive_transition stochastic initial
  exact ⟨stochastic, normalized, stationary, initial, final, mul_pos possible transition⟩

/-- Normalized stochastic stationarity already supplies a positive-weight transition. -/
theorem nonvacuous_stationary_update_iff_stochastic_normalized_stationary
    (kernel : FiniteTransitionKernel State) (weight : State -> Real) :
    kernel.NonvacuousFiniteStationaryUpdateAt weight ↔
      kernel.StochasticAt ∧ NormalizedWeightsAt weight ∧
        ∀ final, ∑ initial, weight initial * kernel.transition initial final = weight final := by
  constructor
  · intro physical
    exact ⟨physical.1, physical.2.1, physical.2.2.1⟩
  · rintro ⟨stochastic, normalized, stationary⟩
    exact kernel.normalized_stationary_updates_have_a_nonvacuous_transition stochastic normalized stationary

theorem detailed_balance_realizes_nonvacuous_stationary_update
    (kernel : FiniteTransitionKernel State) {weight : State -> Real}
    (stochastic : kernel.StochasticAt) (normalized : NormalizedWeightsAt weight)
    (balance : kernel.DetailedBalanceAt weight) :
    kernel.NonvacuousFiniteStationaryUpdateAt weight :=
  kernel.normalized_stationary_updates_have_a_nonvacuous_transition stochastic normalized
    (kernel.actual_detailed_balance_derives_stationarity stochastic balance)

theorem nonvacuous_stationary_update_preserves_each_state_weight
    (kernel : FiniteTransitionKernel State) {weight : State -> Real}
    (physical : kernel.NonvacuousFiniteStationaryUpdateAt weight) (state : State) :
    ∑ initial, weight initial * kernel.transition initial state = weight state :=
  physical.2.2.1 state

def identity (State : Type uDescription) : FiniteTransitionKernel State := by
  classical
  exact ⟨fun initial final => if final = initial then 1 else 0⟩

theorem identity_update_is_stochastic : (identity State).StochasticAt := by
  classical
  constructor
  · intro initial final
    simp only [identity]
    split_ifs <;> norm_num
  · intro initial
    simp [identity]

omit [Fintype State] in
theorem identity_update_obeys_detailed_balance (weight : State -> Real) :
    (identity State).DetailedBalanceAt weight := by
  classical
  intro initial final
  by_cases same : final = initial
  · subst final
    rfl
  · simp [identity, same, Ne.symm same]


section RepeatedUpdates

open Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false

/-- First apply the left kernel, then the right kernel. -/
def followedBy (first second : FiniteTransitionKernel State) : FiniteTransitionKernel State where
  transition initial final := ∑ middle, first.transition initial middle * second.transition middle final

theorem composed_kernel_evolves_in_the_actual_update_order
    (first second : FiniteTransitionKernel State) (weight : State -> Real) :
    (first.followedBy second).evolve weight = second.evolve (first.evolve weight) := by
  funext final
  simp only [evolve, followedBy, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem composition_preserves_stochastic_rows
    (first second : FiniteTransitionKernel State)
    (firstStochastic : first.StochasticAt) (secondStochastic : second.StochasticAt) :
    (first.followedBy second).StochasticAt := by
  constructor
  · intro initial final
    exact Finset.sum_nonneg (fun middle _ => mul_nonneg
      (firstStochastic.1 initial middle) (secondStochastic.1 middle final))
  · intro initial
    change (∑ final, ∑ middle, first.transition initial middle * second.transition middle final) = 1
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, secondStochastic.2, mul_one]
    exact firstStochastic.2 initial

theorem composition_preserves_a_common_stationary_law
    (first second : FiniteTransitionKernel State) (weight : State -> Real)
    (firstStationary : first.StationaryAt weight) (secondStationary : second.StationaryAt weight) :
    (first.followedBy second).StationaryAt weight := by
  intro state
  rw [composed_kernel_evolves_in_the_actual_update_order,
    show first.evolve weight = weight from funext firstStationary]
  exact secondStationary state

/-- Detailed balance reverses the order of two successive local updates. -/
theorem local_detailed_balance_pairs_opposite_update_orders
    (first second : FiniteTransitionKernel State) (weight : State -> Real)
    (firstBalance : first.DetailedBalanceAt weight) (secondBalance : second.DetailedBalanceAt weight)
    (initial final : State) :
    weight initial * (first.followedBy second).transition initial final =
      weight final * (second.followedBy first).transition final initial := by
  simp only [followedBy, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro middle _
  calc
    weight initial * (first.transition initial middle * second.transition middle final) =
        (weight initial * first.transition initial middle) * second.transition middle final := by ring
    _ = (weight middle * first.transition middle initial) * second.transition middle final := by
      rw [firstBalance initial middle]
    _ = (weight middle * second.transition middle final) * first.transition middle initial := by ring
    _ = (weight final * second.transition final middle) * first.transition middle initial := by
      rw [secondBalance middle final]
    _ = _ := by ring

theorem commuting_balanced_updates_have_a_balanced_sweep
    (first second : FiniteTransitionKernel State) (weight : State -> Real)
    (firstBalance : first.DetailedBalanceAt weight) (secondBalance : second.DetailedBalanceAt weight)
    (commute : first.followedBy second = second.followedBy first) :
    (first.followedBy second).DetailedBalanceAt weight := by
  intro initial final
  rw [local_detailed_balance_pairs_opposite_update_orders first second weight firstBalance secondBalance,
    ← commute]

def evolveSteps (kernel : FiniteTransitionKernel State) : Nat -> (State -> Real) -> State -> Real
  | 0, weight => weight
  | steps + 1, weight => kernel.evolve (kernel.evolveSteps steps weight)

theorem every_iterate_is_a_normalized_probability_law
    (kernel : FiniteTransitionKernel State) (weight : State -> Real)
    (stochastic : kernel.StochasticAt) (normalized : NormalizedWeightsAt weight) (steps : Nat) :
    NormalizedWeightsAt (kernel.evolveSteps steps weight) := by
  induction steps with
  | zero => exact normalized
  | succ steps previous => exact kernel.actual_stochastic_evolution_preserves_normalization stochastic previous

theorem a_stationary_preparation_is_preserved_by_every_iterate
    (kernel : FiniteTransitionKernel State) (weight : State -> Real)
    (stationary : kernel.StationaryAt weight) (steps : Nat) :
    kernel.evolveSteps steps weight = weight := by
  induction steps with
  | zero => rfl
  | succ steps previous =>
      simpa only [evolveSteps, previous] using funext stationary

def observableMean (weight observable : State -> Real) : Real := ∑ state, weight state * observable state

def conditionalMean (kernel : FiniteTransitionKernel State) (observable : State -> Real) (initial : State) : Real :=
  ∑ final, kernel.transition initial final * observable final

theorem evolving_the_law_transports_the_observable_mean
    (kernel : FiniteTransitionKernel State) (weight observable : State -> Real) :
    observableMean (kernel.evolve weight) observable = observableMean weight (kernel.conditionalMean observable) := by
  simp only [observableMean, evolve, conditionalMean, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem a_calculated_mode_has_the_actual_iterated_mean
    (kernel : FiniteTransitionKernel State) (weight observable : State -> Real) (rate : Real)
    (mode : ∀ state, kernel.conditionalMean observable state = rate * observable state) (steps : Nat) :
    observableMean (kernel.evolveSteps steps weight) observable =
      rate ^ steps * observableMean weight observable := by
  induction steps with
  | zero => simp [evolveSteps]
  | succ steps previous =>
      rw [evolveSteps, evolving_the_law_transports_the_observable_mean]
      calc
        _ = rate * observableMean (kernel.evolveSteps steps weight) observable := by
          simp only [observableMean, mode, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro state _
          ring
        _ = _ := by rw [previous, pow_succ]; ring

theorem a_strictly_decaying_mode_has_zero_asymptotic_mean
    (kernel : FiniteTransitionKernel State) (weight observable : State -> Real) (rate : Real)
    (mode : ∀ state, kernel.conditionalMean observable state = rate * observable state)
    (nonnegative : 0 ≤ rate) (contracting : rate < 1) :
    Tendsto (fun steps => observableMean (kernel.evolveSteps steps weight) observable) atTop (nhds 0) := by
  simp_rw [a_calculated_mode_has_the_actual_iterated_mean kernel weight observable rate mode]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one nonnegative contracting).mul_const
    (observableMean weight observable)

/-- A negative mode can alternate while decaying; its modulus is what must contract. -/
theorem an_absolutely_contracting_mode_has_zero_asymptotic_mean
    (kernel : FiniteTransitionKernel State) (weight observable : State -> Real) (rate : Real)
    (mode : ∀ state, kernel.conditionalMean observable state = rate * observable state)
    (contracting : |rate| < 1) :
    Tendsto (fun steps => observableMean (kernel.evolveSteps steps weight) observable) atTop (nhds 0) := by
  simp_rw [a_calculated_mode_has_the_actual_iterated_mean kernel weight observable rate mode]
  simpa using ((tendsto_pow_atTop_nhds_zero_iff).mpr contracting).mul_const
    (observableMean weight observable)

def refresh (target : State -> Real) (probability : Real) : FiniteTransitionKernel State := by
  classical
  exact ⟨fun initial final => (1 - probability) * (if final = initial then 1 else 0) +
    probability * target final⟩

theorem refresh_preserves_a_normalized_target
    (target : State -> Real) (probability : Real) (domain : 0 ≤ probability ∧ probability ≤ 1)
    (normalized : NormalizedWeightsAt target) :
    (refresh target probability).NonvacuousFiniteStationaryUpdateAt target := by
  classical
  apply detailed_balance_realizes_nonvacuous_stationary_update
  · constructor
    · intro initial final
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr domain.2) (by split_ifs <;> norm_num))
        (mul_nonneg domain.1 (normalized.1 final))
    · intro initial
      simp [refresh, Finset.sum_add_distrib, ← Finset.mul_sum, normalized.2]
  · exact normalized
  · intro initial final
    by_cases same : final = initial
    · subst final; rfl
    · simp [refresh, same, Ne.symm same]; ring

theorem refreshing_has_the_actual_affine_evolution
    (target weight : State -> Real) (probability : Real) (normalized : NormalizedWeightsAt weight)
    (state : State) :
    (refresh target probability).evolve weight state =
      target state + (1 - probability) * (weight state - target state) := by
  classical
  simp only [evolve, refresh, mul_add, Finset.sum_add_distrib]
  have first : (∑ initial, weight initial * ((1 - probability) * if state = initial then 1 else 0)) =
      (1 - probability) * weight state := by
    simp [mul_ite]
    ring
  rw [first]
  simp_rw [← mul_assoc, ← Finset.sum_mul, normalized.2]
  ring

theorem every_refresh_iterate_has_the_actual_relaxation_factor
    (target weight : State -> Real) (probability : Real) (domain : 0 ≤ probability ∧ probability ≤ 1)
    (targetNormalized : NormalizedWeightsAt target) (normalized : NormalizedWeightsAt weight)
    (steps : Nat) (state : State) :
    (refresh target probability).evolveSteps steps weight state =
      target state + (1 - probability) ^ steps * (weight state - target state) := by
  induction steps with
  | zero => simp [evolveSteps]
  | succ steps previous =>
      rw [evolveSteps, refreshing_has_the_actual_affine_evolution target _ probability
        (every_iterate_is_a_normalized_probability_law _ weight
          (refresh_preserves_a_normalized_target target probability domain targetNormalized).1 normalized steps),
        previous, pow_succ]
      ring

theorem positive_refresh_probability_gives_actual_distribution_convergence
    (target weight : State -> Real) (probability : Real) (domain : 0 < probability ∧ probability ≤ 1)
    (targetNormalized : NormalizedWeightsAt target) (normalized : NormalizedWeightsAt weight) (state : State) :
    Tendsto (fun steps => (refresh target probability).evolveSteps steps weight state) atTop (nhds (target state)) := by
  simp_rw [every_refresh_iterate_has_the_actual_relaxation_factor target weight probability
    ⟨domain.1.le, domain.2⟩ targetNormalized normalized]
  have decay := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr domain.2) (by linarith : 1 - probability < 1)
  simpa using tendsto_const_nhds.add (decay.mul_const (weight state - target state))

end RepeatedUpdates

/-! ## Joint sampling laws and retained-state dynamics -/

/-- The actual probability of consecutive retained configurations. -/
def stepJointLaw (kernel : FiniteTransitionKernel State) (weight : State -> Real)
    (pair : State × State) : Real :=
  weight pair.1 * kernel.transition pair.1 pair.2

def StationaryJointLawAt (kernel : FiniteTransitionKernel State) (weight : State -> Real) : Prop :=
  NormalizedWeightsAt (kernel.stepJointLaw weight) ∧
    (∀ initial, ∑ final, kernel.stepJointLaw weight (initial, final) = weight initial) ∧
      ∀ final, ∑ initial, kernel.stepJointLaw weight (initial, final) = weight final

theorem a_stationary_update_has_the_actual_joint_law
    (kernel : FiniteTransitionKernel State) (weight : State -> Real)
    (active : kernel.NonvacuousFiniteStationaryUpdateAt weight) :
    kernel.StationaryJointLawAt weight := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro pair
    exact mul_nonneg (active.2.1.1 pair.1) (active.1.1 pair.1 pair.2)
  · simp only [Fintype.sum_prod_type, stepJointLaw, ← Finset.mul_sum, active.1.2, mul_one]
    exact active.2.1.2
  · intro initial
    simp only [stepJointLaw, ← Finset.mul_sum, active.1.2, mul_one]
  · intro final
    exact active.2.2.1 final

/-- One update of the retained state only, with no additional hidden state. -/
def DeterministicOnRetainedStates (kernel : FiniteTransitionKernel State) : Prop := by
  classical
  exact ∃ update : State -> State, ∀ initial final,
    kernel.transition initial final = if final = update initial then 1 else 0

omit [Fintype State] in
theorem a_branching_row_excludes_deterministic_retained_state_evolution
    (kernel : FiniteTransitionKernel State) (initial first second : State)
    (distinct : first ≠ second)
    (firstPossible : 0 < kernel.transition initial first)
    (secondPossible : 0 < kernel.transition initial second) :
    ¬kernel.DeterministicOnRetainedStates := by
  classical
  rintro ⟨update, realizes⟩
  have firstImage : first = update initial := by
    by_contra different
    rw [realizes initial first, if_neg different] at firstPossible
    exact lt_irrefl _ firstPossible
  have secondImage : second = update initial := by
    by_contra different
    rw [realizes initial second, if_neg different] at secondPossible
    exact lt_irrefl _ secondPossible
  exact distinct (firstImage.trans secondImage.symm)

/-- A correlation between consecutive update indices, not a supplied physical clock. -/
def laggedProductMean (kernel : FiniteTransitionKernel State)
    (weight left right : State -> Real) : Real :=
  ∑ pair : State × State, kernel.stepJointLaw weight pair * left pair.1 * right pair.2

theorem the_lagged_product_uses_the_actual_conditional_mean
    (kernel : FiniteTransitionKernel State) (weight left right : State -> Real) :
    kernel.laggedProductMean weight left right =
      observableMean weight (fun state => left state * kernel.conditionalMean right state) := by
  simp only [laggedProductMean, Fintype.sum_prod_type, stepJointLaw,
    observableMean, conditionalMean, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro initial _
  apply Finset.sum_congr rfl
  intro final _
  ring

theorem a_calculated_mode_determines_the_actual_lagged_product
    (kernel : FiniteTransitionKernel State) (weight left right : State -> Real) (rate : Real)
    (mode : ∀ state, kernel.conditionalMean right state = rate * right state) :
    kernel.laggedProductMean weight left right =
      rate * observableMean weight (fun state => left state * right state) := by
  rw [the_lagged_product_uses_the_actual_conditional_mean]
  simp only [observableMean, mode, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro state _
  ring

theorem different_lagged_products_require_different_actual_joint_laws
    (first second : FiniteTransitionKernel State) (weight left right : State -> Real)
    (different : first.laggedProductMean weight left right ≠
      second.laggedProductMean weight left right) :
    first.stepJointLaw weight ≠ second.stepJointLaw weight := by
  intro same
  apply different
  simp only [laggedProductMean, same]

section ParadigmDynamics

open PhysicsLogic.Paradigm.Dynamics
set_option backward.isDefEq.respectTransparency false

/-- One algorithmic update; Unit is not a physical clock. -/
def retainedStepDynamics (kernel : FiniteTransitionKernel State) : Dynamics State Unit where
  evolves _ initial final := 0 < kernel.transition initial final

/-- States here are normalized laws, not individual configurations. -/
def distributionStepDynamics (kernel : FiniteTransitionKernel State) :
    Dynamics {weight : State -> Real // NormalizedWeightsAt weight} Unit where
  evolves _ initial final := final.1 = kernel.evolve initial.1

theorem stochastic_rows_supply_actual_retained_successors
    (kernel : FiniteTransitionKernel State) (stochastic : kernel.StochasticAt) :
    kernel.retainedStepDynamics.ForwardTotal := by
  intro _ initial
  exact stochastic_row_has_an_actual_positive_transition kernel stochastic initial

/-- Existence and uniqueness of the law update; no stability claim is needed here. -/
theorem stochastic_evolution_is_total_deterministic_on_normalized_laws
    (kernel : FiniteTransitionKernel State) (stochastic : kernel.StochasticAt) :
    kernel.distributionStepDynamics.TotalDeterministicEvolution := by
  constructor
  · intro _ initial
    exact ⟨⟨kernel.evolve initial.1,
      actual_stochastic_evolution_preserves_normalization kernel stochastic initial.2⟩, rfl⟩
  · intro _ initial first second firstEvolution secondEvolution
    apply Subtype.ext
    exact firstEvolution.trans secondEvolution.symm

/-- Compatibility name for existence and uniqueness, not a topological well-posedness claim. -/
@[deprecated stochastic_evolution_is_total_deterministic_on_normalized_laws (since := "2026-09-05")]
theorem stochastic_evolution_is_well_posed_on_normalized_laws
    (kernel : FiniteTransitionKernel State) (stochastic : kernel.StochasticAt) :
    kernel.distributionStepDynamics.TotalDeterministicEvolution :=
  stochastic_evolution_is_total_deterministic_on_normalized_laws kernel stochastic

omit [Fintype State] in
theorem positive_transition_branches_realize_paradigm_branching
    (kernel : FiniteTransitionKernel State) (initial first second : State)
    (distinct : first ≠ second)
    (firstPossible : 0 < kernel.transition initial first)
    (secondPossible : 0 < kernel.transition initial second) :
    kernel.retainedStepDynamics.ForwardBranchingAt () initial :=
  ⟨first, second, firstPossible, secondPossible, distinct⟩

omit [Fintype State] in
theorem deterministic_point_mass_updates_have_paradigm_forward_uniqueness
    (kernel : FiniteTransitionKernel State) (deterministic : kernel.DeterministicOnRetainedStates) :
    kernel.retainedStepDynamics.ForwardDeterministic := by
  intro _ initial first second firstPossible secondPossible
  by_contra distinct
  exact a_branching_row_excludes_deterministic_retained_state_evolution
    kernel initial first second distinct firstPossible secondPossible deterministic

theorem paradigm_uniqueness_of_stochastic_rows_forces_point_mass_updates
    (kernel : FiniteTransitionKernel State) (stochastic : kernel.StochasticAt)
    (deterministic : kernel.retainedStepDynamics.ForwardDeterministic) :
    kernel.DeterministicOnRetainedStates := by
  classical
  let update (initial : State) := Classical.choose (stochastic_row_has_an_actual_positive_transition kernel stochastic initial)
  have positive (initial : State) : 0 < kernel.transition initial (update initial) :=
    Classical.choose_spec (stochastic_row_has_an_actual_positive_transition kernel stochastic initial)
  refine ⟨update, ?_⟩
  intro initial final
  have otherZero (state : State) (different : state ≠ update initial) : kernel.transition initial state = 0 := by
    apply le_antisymm _ (stochastic.1 initial state)
    exact le_of_not_gt (fun possible => different
      (deterministic () initial state (update initial) possible (positive initial)))
  have selected : kernel.transition initial (update initial) = 1 := by
    have sum : (∑ state, kernel.transition initial state) = kernel.transition initial (update initial) :=
      Finset.sum_eq_single (update initial) (fun state _ different => otherZero state different)
        (by simp)
    rw [stochastic.2 initial] at sum
    exact sum.symm
  by_cases same : final = update initial
  · simp [same, selected]
  · simp [same, otherZero final same]

theorem probabilistic_and_paradigm_determinism_agree_on_finite_stochastic_updates
    (kernel : FiniteTransitionKernel State) (stochastic : kernel.StochasticAt) :
    kernel.DeterministicOnRetainedStates ↔ kernel.retainedStepDynamics.ForwardDeterministic :=
  ⟨deterministic_point_mass_updates_have_paradigm_forward_uniqueness kernel,
    paradigm_uniqueness_of_stochastic_rows_forces_point_mass_updates kernel stochastic⟩

def NonvacuousDistributionEvolutionWithRetainedBranchingAt
    (kernel : FiniteTransitionKernel State) (weight : State -> Real) (initial : State) : Prop :=
  kernel.NonvacuousFiniteStationaryUpdateAt weight ∧ 0 < weight initial ∧
    kernel.distributionStepDynamics.TotalDeterministicEvolution ∧
      kernel.retainedStepDynamics.ForwardTotal ∧
        kernel.retainedStepDynamics.ForwardBranchingAt () initial

theorem actual_positive_branching_separates_distribution_and_state_evolution
    (kernel : FiniteTransitionKernel State) (weight : State -> Real) (initial first second : State)
    (active : kernel.NonvacuousFiniteStationaryUpdateAt weight) (populated : 0 < weight initial)
    (distinct : first ≠ second) (firstPossible : 0 < kernel.transition initial first)
    (secondPossible : 0 < kernel.transition initial second) :
    kernel.NonvacuousDistributionEvolutionWithRetainedBranchingAt weight initial :=
  ⟨active, populated, stochastic_evolution_is_total_deterministic_on_normalized_laws kernel active.1,
    stochastic_rows_supply_actual_retained_successors kernel active.1,
    positive_transition_branches_realize_paradigm_branching kernel initial first second
      distinct firstPossible secondPossible⟩

theorem unique_distribution_evolution_does_not_remove_actual_retained_branching
    (kernel : FiniteTransitionKernel State) (weight : State -> Real) (initial : State)
    (active : kernel.NonvacuousDistributionEvolutionWithRetainedBranchingAt weight initial) :
    ¬kernel.retainedStepDynamics.ForwardDeterministic := by
  intro deterministic
  exact forward_determinism_excludes_forward_branching kernel.retainedStepDynamics
    deterministic () initial active.2.2.2.2

/-- A constructed larger-state dynamics, not a microscopic model of either paper. -/
def coordinateSwap (pair : State × State) : State × State := (pair.2, pair.1)

def twoCoordinateDynamics (State : Type uDescription) : Dynamics (State × State) Nat where
  evolves steps initial final := final = coordinateSwap^[steps] initial

omit [Fintype State] in
theorem two_coordinate_evolution_is_total_deterministic :
    (twoCoordinateDynamics State).TotalDeterministicEvolution := by
  constructor
  · intro steps initial
    exact ⟨coordinateSwap^[steps] initial, rfl⟩
  · intro steps initial first second firstEvolution secondEvolution
    exact firstEvolution.trans secondEvolution.symm

omit [Fintype State] in
/-- Compatibility name; no topology on the coordinate type was assumed. -/
@[deprecated two_coordinate_evolution_is_total_deterministic (since := "2026-09-05")]
theorem two_coordinate_evolution_is_well_posed_and_deterministic :
    (twoCoordinateDynamics State).TotalDeterministicEvolution :=
  two_coordinate_evolution_is_total_deterministic

/-- Push forward the same initial joint law along the observed first coordinate. -/
def twoCoordinateObservedJoint (kernel : FiniteTransitionKernel State) (weight : State -> Real)
    (steps : Nat) (pair : State × State) : Real := by
  classical
  exact ∑ full : State × State,
    if (full.1, (coordinateSwap^[steps] full).1) = pair then kernel.stepJointLaw weight full else 0

theorem the_deterministic_larger_state_realizes_the_actual_one_step_joint
    (kernel : FiniteTransitionKernel State) (weight : State -> Real) :
    kernel.twoCoordinateObservedJoint weight 1 = kernel.stepJointLaw weight := by
  classical
  funext pair
  simp [twoCoordinateObservedJoint, coordinateSwap]

def DeterministicOneStepRealizationAt (kernel : FiniteTransitionKernel State) (weight : State -> Real) : Prop :=
  (twoCoordinateDynamics State).TotalDeterministicEvolution ∧
    NormalizedWeightsAt (kernel.stepJointLaw weight) ∧
      kernel.twoCoordinateObservedJoint weight 1 = kernel.stepJointLaw weight

theorem an_actual_stationary_joint_law_has_a_deterministic_one_step_realization
    (kernel : FiniteTransitionKernel State) (weight : State -> Real)
    (active : kernel.NonvacuousFiniteStationaryUpdateAt weight) :
    kernel.DeterministicOneStepRealizationAt weight :=
  ⟨two_coordinate_evolution_is_total_deterministic,
    (a_stationary_update_has_the_actual_joint_law kernel weight active).1,
    the_deterministic_larger_state_realizes_the_actual_one_step_joint kernel weight⟩

theorem the_larger_state_returns_each_retained_state_after_two_steps
    (kernel : FiniteTransitionKernel State) (weight : State -> Real)
    (stochastic : kernel.StochasticAt) :
    kernel.twoCoordinateObservedJoint weight 2 = (identity State).stepJointLaw weight := by
  classical
  funext pair
  rcases pair with ⟨initial, final⟩
  by_cases same : final = initial
  · subst final
    simp [twoCoordinateObservedJoint, coordinateSwap, Function.iterate_succ_apply,
      Fintype.sum_prod_type, stepJointLaw, identity, ← Finset.mul_sum, stochastic.2]
  · have noDiagonal (state : State) : ¬(state = initial ∧ state = final) := by
      rintro ⟨first, second⟩
      exact same (second.symm.trans first)
    simp [twoCoordinateObservedJoint, coordinateSwap, Function.iterate_succ_apply,
      stepJointLaw, noDiagonal, identity, same]

theorem matching_one_step_statistics_does_not_supply_the_second_step_law
    (kernel : FiniteTransitionKernel State) (weight : State -> Real) (initial final : State)
    (stochastic : kernel.StochasticAt) (different : final ≠ initial)
    (actualTwoStepMass : 0 < (kernel.followedBy kernel).stepJointLaw weight (initial, final)) :
    kernel.twoCoordinateObservedJoint weight 1 = kernel.stepJointLaw weight ∧
      kernel.twoCoordinateObservedJoint weight 2 ≠ (kernel.followedBy kernel).stepJointLaw weight := by
  classical
  refine ⟨the_deterministic_larger_state_realizes_the_actual_one_step_joint kernel weight, ?_⟩
  intro alleged
  have point := congrFun alleged (initial, final)
  rw [the_larger_state_returns_each_retained_state_after_two_steps kernel weight stochastic] at point
  simp only [stepJointLaw, identity, if_neg different, mul_zero] at point
  change 0 < weight initial * (kernel.followedBy kernel).transition initial final at actualTwoStepMass
  linarith

end ParadigmDynamics

namespace Countermodels

def directedCycle : FiniteTransitionKernel (Fin 3) where
  transition := fun initial final => if final.val = (initial.val + 1) % 3 then 1 else 0

def uniformCycleWeight (_state : Fin 3) : Real := 1 / 3

theorem a_stationary_probability_current_need_not_satisfy_detailed_balance :
    directedCycle.NonvacuousFiniteStationaryUpdateAt uniformCycleWeight ∧
      ¬directedCycle.DetailedBalanceAt uniformCycleWeight := by
  have stochastic : directedCycle.StochasticAt := by
    constructor
    · intro initial final
      dsimp [directedCycle]
      split_ifs <;> norm_num
    · intro initial
      rw [Fin.sum_univ_three]
      fin_cases initial <;> norm_num [directedCycle]
  have normalized : NormalizedWeightsAt uniformCycleWeight := by
    constructor
    · intro state
      norm_num [uniformCycleWeight]
    · change (∑ _state : Fin 3, (1 / 3 : Real)) = 1
      rw [Fin.sum_univ_three]
      norm_num
  have stationary : directedCycle.StationaryAt uniformCycleWeight := by
    intro state
    simp only [evolve, Fin.sum_univ_three]
    fin_cases state <;> norm_num [directedCycle, uniformCycleWeight]
  refine ⟨directedCycle.normalized_stationary_updates_have_a_nonvacuous_transition
    stochastic normalized stationary, ?_⟩
  intro balance
  have wrong := balance 0 1
  norm_num [directedCycle, uniformCycleWeight] at wrong

def alternatingUpdate : FiniteTransitionKernel Bool where
  transition := fun initial final => if final = !initial then 1 else 0

def fairWeight (_state : Bool) : Real := 1 / 2

def certainFalse (state : Bool) : Real := if state then 0 else 1

theorem detailed_balance_does_not_equilibrate_an_arbitrary_preparation_in_one_step :
    alternatingUpdate.NonvacuousFiniteStationaryUpdateAt fairWeight ∧
      NormalizedWeightsAt certainFalse ∧
        alternatingUpdate.evolve certainFalse true = 1 ∧
          alternatingUpdate.evolve certainFalse true ≠ fairWeight true := by
  have stochastic : alternatingUpdate.StochasticAt := by
    constructor
    · intro initial final
      cases initial <;> cases final <;> norm_num [alternatingUpdate]
    · intro initial
      cases initial <;> norm_num [alternatingUpdate, Fintype.sum_bool]
  have normalized : NormalizedWeightsAt fairWeight := by
    constructor
    · intro state
      norm_num [fairWeight]
    · change (∑ _state : Bool, (1 / 2 : Real)) = 1
      rw [Fintype.sum_bool]
      norm_num
  have balance : alternatingUpdate.DetailedBalanceAt fairWeight := by
    intro initial final
    cases initial <;> cases final <;> norm_num [alternatingUpdate, fairWeight]
  refine ⟨alternatingUpdate.detailed_balance_realizes_nonvacuous_stationary_update
    stochastic normalized balance, ?_, ?_, ?_⟩
  · constructor
    · intro state
      cases state <;> norm_num [certainFalse]
    · norm_num [certainFalse, Fintype.sum_bool]
  · norm_num [evolve, alternatingUpdate, certainFalse, Fintype.sum_bool]
  · norm_num [evolve, alternatingUpdate, certainFalse, fairWeight, Fintype.sum_bool]

end Countermodels

end

end FiniteTransitionKernel

end PhysicsLogic.Framework
