import Mathlib.Tactic.NormNum
import PhysicsLogic.Philosophy.Symmetry
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes

/-!
# Finite Symmetry Breaking and Vacuum Multiplicity

This module extracts the finite-symmetry inference independently used by
Witten's 1982 chiral-vacuum interpretation and Seiberg-Witten's 1994
comparison between microscopic chiral breaking and the two deformed vacua.

The framework does not identify a vacuum with a coset by definition.
Spontaneous breaking, group orders, the coset-to-vacuum correspondence, and
an independent vacuum calculation remain separate propositions.

The context owns the selected system, regime, parent and residual orders, and
predicted vacuum count. A candidate calculation cannot alter those indices
and certify itself against values read back from the altered candidate.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes

universe uSystem uRegime uTheory uWorld uDerivation
universe uTransformation uLaw uState uObservable uValue

/--
Technical data for a finite exact symmetry broken to a residual subgroup in a
selected physical regime.

`independentlyCalculatedVacuumCount` records a route other than the
symmetry-breaking count. It is relational so a paper must state which
calculation establishes which number.
-/
structure DiscreteSymmetryVacuumContext
    (System : Type uSystem) (Regime : Type uRegime) where
  selectedSystem : System
  selectedRegime : Regime
  selectedParentOrder : Nat
  selectedResidualOrder : Nat
  selectedPredictedCount : Nat
  exactLawSymmetry : System → Regime → Prop
  spontaneouslyBroken : System → Regime → Prop
  parentSymmetryOrder : System → Regime → Nat
  residualSymmetryOrder : System → Regime → Nat
  vacuumCount : System → Regime → Nat
  independentlyCalculatedVacuumCount :
    System → Regime → Nat → Prop

/--
Proof-free data for one selected finite-symmetry vacuum calculation. The
model retains the five relation families used by the counting route. No field
carries a proof of exact symmetry, breaking, an order calculation, coset
realization, or vacuum multiplicity.
-/
structure DiscreteSymmetryVacuumCalculationModel
    (System : Type uSystem) (Regime : Type uRegime) where
  system : System
  regime : Regime
  parentOrder : Nat
  residualOrder : Nat
  predictedCount : Nat
  exactLawSymmetry : System → Regime → Prop
  spontaneouslyBroken : System → Regime → Prop
  parentSymmetryOrder : System → Regime → Nat
  residualSymmetryOrder : System → Regime → Nat
  vacuumCount : System → Regime → Nat

/--
Proof-free constraint selecting one exact finite-symmetry vacuum model. It
stores no symmetry, breaking, order, coset, count, route, or endpoint proof.
-/
structure DiscreteSymmetryVacuumConstraint
    (System : Type uSystem) (Regime : Type uRegime) where
  model : DiscreteSymmetryVacuumCalculationModel System Regime

/--
The selected constraint together with one typed paper-local counting
derivation. The source relation stores no proof and prevents Witten's chiral
count and Seiberg-Witten's deformed two-vacuum count from becoming anonymous.
-/
structure DiscreteSymmetryVacuumDerivationConstraint
    (System : Type uSystem)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  vacuumConstraint : DiscreteSymmetryVacuumConstraint System Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The situated finite-vacuum multiplicity explained by one complete counting
route. Its fields retain selected physical and finite-order data, not proofs.
-/
structure FiniteVacuumMultiplicityPhenomenon
    (System : Type uSystem) (Regime : Type uRegime) where
  system : System
  regime : Regime
  parentOrder : Nat
  residualOrder : Nat
  predictedCount : Nat

/-- The containing theory is distinct from the finite-vacuum model. -/
structure DiscreteSymmetryVacuumTheory
    (Theory : Type uTheory) (System : Type uSystem)
    (Regime : Type uRegime) where
  theory : Theory
  calculation : DiscreteSymmetryVacuumCalculationModel System Regime

/-- The represented world is distinct from model and theory. -/
structure DiscreteSymmetryVacuumWorld
    (World : Type uWorld) (System : Type uSystem)
    (Regime : Type uRegime) where
  world : World
  calculation : DiscreteSymmetryVacuumCalculationModel System Regime

/--
Claims transferred by both paper adapters. An independent vacuum calculation
is intentionally absent because Witten does not provide one in this route and
Seiberg-Witten treats it as a separate later calculation.
-/
inductive DiscreteSymmetryVacuumClaim where
  | selectedDiscreteSymmetryVacuumSemantics
  | exactLawSymmetry
  | spontaneouslyBroken
  | parentSymmetryOrderCalculation
  | residualSymmetryOrderCalculation
  | positiveResidualOrder
  | properResidualOrder
  | subgroupIndexCalculation
  | cosetsRealizeVacua
  | symmetryCountingRouteApplicable
  | exactVacuumCount
  | multipleVacua
  | establishedSymmetryBreakingPrediction
  | nonvacuousSymmetryBreakingPrediction

/-- Paper-local interpretation of a finite-symmetry vacuum model. -/
structure DiscreteSymmetryVacuumInterpretation
    (Theory : Type uTheory) (World : Type uWorld)
    (System : Type uSystem) (Regime : Type uRegime) where
  theoryUsesDiscreteSymmetryVacuumModel :
    Theory → DiscreteSymmetryVacuumCalculationModel System Regime → Prop
  discreteSymmetryVacuumModelRepresentsWorld :
    DiscreteSymmetryVacuumCalculationModel System Regime → World → Prop
  theoryClaim :
    Theory →
      DiscreteSymmetryVacuumCalculationModel System Regime →
      DiscreteSymmetryVacuumClaim → Prop
  physicalClaim :
    World →
      DiscreteSymmetryVacuumCalculationModel System Regime →
      DiscreteSymmetryVacuumClaim → Prop

namespace DiscreteSymmetryVacuumCalculationModel

variable
  {System : Type uSystem} {Regime : Type uRegime}
  (model : DiscreteSymmetryVacuumCalculationModel System Regime)

def ExactLawSymmetry : Prop :=
  model.exactLawSymmetry model.system model.regime

def SpontaneouslyBroken : Prop :=
  model.spontaneouslyBroken model.system model.regime

def ParentOrderCalculation : Prop :=
  model.parentSymmetryOrder model.system model.regime = model.parentOrder

def ResidualOrderCalculation : Prop :=
  model.residualSymmetryOrder model.system model.regime = model.residualOrder

/--
The residual symmetry is a proper subgroup at the level of finite orders.
Without this condition, a nominal breaking label could retain the full parent
symmetry and predict only one vacuum.
-/
def ProperResidualOrder : Prop :=
  model.residualOrder < model.parentOrder

def FiniteBreakingPattern : Prop :=
  model.ExactLawSymmetry ∧
    model.SpontaneouslyBroken ∧
      model.ParentOrderCalculation ∧ model.ResidualOrderCalculation

def CosetsRealizeVacua : Prop :=
  model.vacuumCount model.system model.regime *
      model.residualSymmetryOrder model.system model.regime =
    model.parentSymmetryOrder model.system model.regime

def HasExactlyVacua : Prop :=
  model.vacuumCount model.system model.regime = model.predictedCount

/-- The finite breaking route predicts more than one vacuum. -/
def MultipleVacua : Prop :=
  1 < model.predictedCount

def TechnicalRouteApplicable : Prop :=
  model.FiniteBreakingPattern ∧
    0 < model.residualOrder ∧
      model.ProperResidualOrder ∧
        model.parentOrder = model.predictedCount * model.residualOrder ∧
          model.CosetsRealizeVacua

def SymmetryBreakingPrediction : Prop :=
  model.TechnicalRouteApplicable ∧ model.HasExactlyVacua

/--
Direct physical content of a finite broken-symmetry vacuum prediction.
Unlike the context-selected established proposition, this endpoint drops exact
record equality and requires the proper residual symmetry, the coset bridge,
the exact count, and a genuinely multiple-vacuum conclusion on one model.
-/
def NonvacuousSymmetryBreakingPredictionAt : Prop :=
  model.FiniteBreakingPattern ∧
    0 < model.residualOrder ∧
      model.ProperResidualOrder ∧
        model.parentOrder = model.predictedCount * model.residualOrder ∧
          model.CosetsRealizeVacua ∧
            model.HasExactlyVacua ∧ model.MultipleVacua

/-- The proof-free exact-model constraint selected by one counting model. -/
def selectedDiscreteSymmetryVacuumConstraint :
    DiscreteSymmetryVacuumConstraint System Regime where
  model := model

/-- The selected vacuum constraint together with one typed paper source. -/
def selectedDiscreteSymmetryVacuumDerivationConstraint
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    DiscreteSymmetryVacuumDerivationConstraint System Regime Derivation where
  vacuumConstraint := model.selectedDiscreteSymmetryVacuumConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The proof-free situated finite-vacuum phenomenon selected by one model. -/
def selectedFiniteVacuumMultiplicityPhenomenon :
    FiniteVacuumMultiplicityPhenomenon System Regime where
  system := model.system
  regime := model.regime
  parentOrder := model.parentOrder
  residualOrder := model.residualOrder
  predictedCount := model.predictedCount

end DiscreteSymmetryVacuumCalculationModel

def discreteSymmetryVacuumTheoryAt
    {Theory : Type uTheory} {System : Type uSystem}
    {Regime : Type uRegime}
    (theory : Theory)
    (calculation : DiscreteSymmetryVacuumCalculationModel System Regime) :
    DiscreteSymmetryVacuumTheory Theory System Regime :=
  ⟨theory, calculation⟩

def discreteSymmetryVacuumWorldAt
    {World : Type uWorld} {System : Type uSystem}
    {Regime : Type uRegime}
    (world : World)
    (calculation : DiscreteSymmetryVacuumCalculationModel System Regime) :
    DiscreteSymmetryVacuumWorld World System Regime :=
  ⟨world, calculation⟩

namespace DiscreteSymmetryVacuumContext

variable
  {System : Type uSystem} {Regime : Type uRegime}
  (context : DiscreteSymmetryVacuumContext System Regime)

/-- The complete context-induced counting model at the selected five indices. -/
def modelAt
    (system : System) (regime : Regime)
    (parentOrder residualOrder predictedCount : Nat) :
    DiscreteSymmetryVacuumCalculationModel System Regime :=
  {
    system := system
    regime := regime
    parentOrder := parentOrder
    residualOrder := residualOrder
    predictedCount := predictedCount
    exactLawSymmetry := context.exactLawSymmetry
    spontaneouslyBroken := context.spontaneouslyBroken
    parentSymmetryOrder := context.parentSymmetryOrder
    residualSymmetryOrder := context.residualSymmetryOrder
    vacuumCount := context.vacuumCount
  }

/-- The unique finite-vacuum calculation selected by this context. -/
def selectedCalculation :
    DiscreteSymmetryVacuumCalculationModel System Regime :=
  context.modelAt context.selectedSystem context.selectedRegime
    context.selectedParentOrder context.selectedResidualOrder
      context.selectedPredictedCount

/--
The selected model is exactly induced by the paper-local context, retaining
all five route-used relation families.
-/
def SelectedDiscreteSymmetryVacuumSemanticsAt
    (model : DiscreteSymmetryVacuumCalculationModel System Regime) : Prop :=
  model = context.selectedCalculation

/--
The finite breaking pattern keeps exact law symmetry, spontaneous breaking,
and the two group orders visible as distinct ingredients.
-/
def FiniteBreakingPatternAt
    (_context : DiscreteSymmetryVacuumContext System Regime)
    (model : DiscreteSymmetryVacuumCalculationModel System Regime) : Prop :=
  model.FiniteBreakingPattern

/--
The paper-local physical bridge saying that the distinct vacua exhaust the
cosets of the residual subgroup in the parent finite symmetry.
-/
def CosetsRealizeVacuaAt
    (_context : DiscreteSymmetryVacuumContext System Regime)
    (model : DiscreteSymmetryVacuumCalculationModel System Regime) : Prop :=
  model.CosetsRealizeVacua

def HasExactlyVacuaAt
    (_context : DiscreteSymmetryVacuumContext System Regime)
    (model : DiscreteSymmetryVacuumCalculationModel System Regime) : Prop :=
  model.HasExactlyVacua

/--
The finite-symmetry counting route is applicable when the physical breaking
pattern, nonzero residual subgroup, subgroup-index arithmetic, and
coset-to-vacuum bridge are all available. This proposition contains neither
the predicted count as an assumed conclusion nor an independent calculation.
-/
def SymmetryCountingRouteApplicableAt
    (model : DiscreteSymmetryVacuumCalculationModel System Regime) : Prop :=
  context.SelectedDiscreteSymmetryVacuumSemanticsAt model ∧
    model.TechnicalRouteApplicable

/--
A symmetry-breaking prediction exposes the physical breaking pattern, the
nontrivial residual subgroup, the arithmetic subgroup index, the physical
coset-to-vacuum bridge, and the resulting count.
-/
def SymmetryBreakingPredictionAt
    (_context : DiscreteSymmetryVacuumContext System Regime)
    (model : DiscreteSymmetryVacuumCalculationModel System Regime) : Prop :=
  model.SymmetryBreakingPrediction

/--
The output-led established prediction keeps exact context selection together
with the direct proper-subgroup, exact-count, multiple-vacuum result. The
counting route is reconstructed from those physical outputs rather than
retained as evidence.
-/
def EstablishedSymmetryBreakingPredictionAt
    (model : DiscreteSymmetryVacuumCalculationModel System Regime) : Prop :=
  context.SelectedDiscreteSymmetryVacuumSemanticsAt model ∧
    model.NonvacuousSymmetryBreakingPredictionAt

/-!
Ordinary structural semantics for one complete finite-vacuum counting route.
The constraint is proof-free and satisfaction requires the raw breaking,
order, subgroup-index, and coset data; the phenomenon retains the selected
system, regime, group orders, and predicted multiplicity.
-/
def toStructuralExplanationContext
    (model : DiscreteSymmetryVacuumCalculationModel System Regime) :
    StructuralExplanationContext
      (DiscreteSymmetryVacuumCalculationModel System Regime)
      (DiscreteSymmetryVacuumConstraint System Regime)
      (FiniteVacuumMultiplicityPhenomenon System Regime)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint = model.selectedDiscreteSymmetryVacuumConstraint ∧
        scope = () ∧
          context.SymmetryCountingRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon = model.selectedFiniteVacuumMultiplicityPhenomenon ∧
        scope = () ∧
          candidate.NonvacuousSymmetryBreakingPredictionAt

/-- Ordinary structural explanation of one selected finite-vacuum count. -/
def DirectStructuralFiniteVacuumMultiplicityExplanationAt
    (model : DiscreteSymmetryVacuumCalculationModel System Regime) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedFiniteVacuumMultiplicityPhenomenon ()

/-!
Source-sensitive structural semantics adds one realized typed paper-local
counting derivation while retaining the same ordinary route and phenomenon.
-/
def toSourceSensitiveStructuralExplanationContext
    (model : DiscreteSymmetryVacuumCalculationModel System Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (DiscreteSymmetryVacuumCalculationModel System Regime)
      (DiscreteSymmetryVacuumDerivationConstraint
        System Regime Derivation)
      (FiniteVacuumMultiplicityPhenomenon System Regime)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint =
          model.selectedDiscreteSymmetryVacuumDerivationConstraint
            sourceDerivation derivationObtains ∧
        scope = () ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedDiscreteSymmetryVacuumConstraint scope
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/-- Source-sensitive structural explanation of one selected finite-vacuum count. -/
def DirectSourceStructuralFiniteVacuumMultiplicityExplanationAt
    (model : DiscreteSymmetryVacuumCalculationModel System Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains
    model model.selectedFiniteVacuumMultiplicityPhenomenon ()

theorem established_prediction_iff_selected_and_nonvacuous
    {model : DiscreteSymmetryVacuumCalculationModel System Regime} :
    context.EstablishedSymmetryBreakingPredictionAt model ↔
      context.SelectedDiscreteSymmetryVacuumSemanticsAt model ∧
        model.NonvacuousSymmetryBreakingPredictionAt :=
  Iff.rfl

/-- The semantic content of each claim for one selected calculation. -/
def DiscreteSymmetryVacuumClaimHoldsAt
    (calculation : DiscreteSymmetryVacuumCalculationModel System Regime)
    (claim : DiscreteSymmetryVacuumClaim) : Prop :=
  match claim with
  | .selectedDiscreteSymmetryVacuumSemantics =>
      context.SelectedDiscreteSymmetryVacuumSemanticsAt calculation
  | .exactLawSymmetry =>
      calculation.ExactLawSymmetry
  | .spontaneouslyBroken =>
      calculation.SpontaneouslyBroken
  | .parentSymmetryOrderCalculation =>
      calculation.ParentOrderCalculation
  | .residualSymmetryOrderCalculation =>
      calculation.ResidualOrderCalculation
  | .positiveResidualOrder =>
      0 < calculation.residualOrder
  | .properResidualOrder =>
      calculation.ProperResidualOrder
  | .subgroupIndexCalculation =>
      calculation.parentOrder =
        calculation.predictedCount * calculation.residualOrder
  | .cosetsRealizeVacua =>
      calculation.CosetsRealizeVacua
  | .symmetryCountingRouteApplicable =>
      context.SymmetryCountingRouteApplicableAt calculation
  | .exactVacuumCount =>
      calculation.HasExactlyVacua
  | .multipleVacua =>
      calculation.MultipleVacua
  | .establishedSymmetryBreakingPrediction =>
      context.EstablishedSymmetryBreakingPredictionAt calculation
  | .nonvacuousSymmetryBreakingPrediction =>
      calculation.NonvacuousSymmetryBreakingPredictionAt

def toTheoryModelContext
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      DiscreteSymmetryVacuumInterpretation Theory World System Regime) :
    TheoryModelContext
      (DiscreteSymmetryVacuumWorld World System Regime)
      (DiscreteSymmetryVacuumTheory Theory System Regime)
      (DiscreteSymmetryVacuumCalculationModel System Regime)
      DiscreteSymmetryVacuumClaim
      Unit where
  modelOf calculation theory :=
    theory.calculation = calculation ∧
      context.SelectedDiscreteSymmetryVacuumSemanticsAt calculation ∧
        interpretation.theoryUsesDiscreteSymmetryVacuumModel
          theory.theory calculation
  represents calculation world _scope :=
    world.calculation = calculation ∧
      context.SelectedDiscreteSymmetryVacuumSemanticsAt calculation ∧
        interpretation.discreteSymmetryVacuumModelRepresentsWorld
          calculation world.world
  modelEntails calculation claim _scope :=
    context.SelectedDiscreteSymmetryVacuumSemanticsAt calculation ∧
      context.DiscreteSymmetryVacuumClaimHoldsAt calculation claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesDiscreteSymmetryVacuumModel
        theory.theory theory.calculation ∧
      interpretation.theoryClaim
        theory.theory theory.calculation claim
  trueIn world claim _scope :=
    interpretation.discreteSymmetryVacuumModelRepresentsWorld
        world.calculation world.world ∧
      interpretation.physicalClaim
        world.world world.calculation claim

def TheoryModelGroundingAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      DiscreteSymmetryVacuumInterpretation Theory World System Regime)
    (theory : Theory) (world : World)
    (model : DiscreteSymmetryVacuumCalculationModel System Regime) : Prop :=
  (context.toTheoryModelContext interpretation
    |>.ModelConclusionsTransferToTheory
      model
      (discreteSymmetryVacuumTheoryAt theory model)
      ()) ∧
    (context.toTheoryModelContext interpretation
    |>.ModelConclusionsAreWorldSound
      model
      (discreteSymmetryVacuumWorldAt world model)
      ())

def TheoryModelGroundedSymmetryBreakingPredictionAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      DiscreteSymmetryVacuumInterpretation Theory World System Regime)
    (theory : Theory) (world : World)
    (model : DiscreteSymmetryVacuumCalculationModel System Regime) : Prop :=
  context.EstablishedSymmetryBreakingPredictionAt model ∧
    context.TheoryModelGroundingAt
      interpretation theory world model

/--
Agreement means that the symmetry-breaking prediction and a logically
independent paper-local calculation establish the same vacuum count.
-/
def IndependentCalculationAgreesAt
    (model : DiscreteSymmetryVacuumCalculationModel System Regime) : Prop :=
  context.EstablishedSymmetryBreakingPredictionAt model ∧
    context.independentlyCalculatedVacuumCount
      model.system model.regime model.predictedCount

/--
Connection to the philosophy layer: a paper-local technical breaking
predicate realizes spontaneous breaking only when it agrees with an explicit
physical-symmetry context. Exact law symmetry is related separately so it
cannot be inferred from a non-invariant state alone.
-/
def RealizesFoundationBreakingAt
    {Transformation : Type uTransformation} {Law : Type uLaw}
    {State : Type uState} {Observable : Type uObservable}
    {Value : Type uValue}
    (foundation :
      PhysicsLogic.Philosophy.Symmetry.SelectedPhysicalSymmetryContext
        Transformation Law State Observable Value Regime)
    (law : Law) (transformation : Transformation) (state : State)
    (model : DiscreteSymmetryVacuumCalculationModel System Regime) : Prop :=
  context.SelectedDiscreteSymmetryVacuumSemanticsAt model ∧
    (model.ExactLawSymmetry ↔
        foundation.lawInvariantUnder law transformation) ∧
      (model.SpontaneouslyBroken ↔
        foundation.SpontaneouslyBrokenAt
          law transformation state model.regime)

theorem finite_breaking_data_make_counting_route_applicable
    {model : DiscreteSymmetryVacuumCalculationModel System Regime}
    (selected : context.SelectedDiscreteSymmetryVacuumSemanticsAt model)
    (pattern : model.FiniteBreakingPattern)
    (residualNonzero : 0 < model.residualOrder)
    (properResidual : model.ProperResidualOrder)
    (indexCalculation :
      model.parentOrder = model.predictedCount * model.residualOrder)
    (cosetBridge : model.CosetsRealizeVacua) :
    context.SymmetryCountingRouteApplicableAt model :=
  ⟨selected, pattern, residualNonzero, properResidual, indexCalculation,
    cosetBridge⟩

theorem applicable_counting_route_exposes_inputs
    {model : DiscreteSymmetryVacuumCalculationModel System Regime}
    (applicable :
      context.SymmetryCountingRouteApplicableAt model) :
    context.SelectedDiscreteSymmetryVacuumSemanticsAt model ∧
      model.FiniteBreakingPattern ∧
        0 < model.residualOrder ∧
          model.ProperResidualOrder ∧
            model.parentOrder = model.predictedCount * model.residualOrder ∧
              model.CosetsRealizeVacua :=
  applicable

theorem applicable_counting_route_predicts_vacuum_count
    {model : DiscreteSymmetryVacuumCalculationModel System Regime}
    (applicable :
      context.SymmetryCountingRouteApplicableAt model) :
    context.SymmetryBreakingPredictionAt model := by
  rcases applicable with
    ⟨_selected, pattern, residualNonzero, properResidual, indexCalculation,
      cosetBridge⟩
  refine
    ⟨⟨pattern, residualNonzero, properResidual, indexCalculation,
        cosetBridge⟩, ?_⟩
  unfold DiscreteSymmetryVacuumCalculationModel.HasExactlyVacua
  unfold DiscreteSymmetryVacuumCalculationModel.CosetsRealizeVacua at cosetBridge
  rw [pattern.2.2.1, pattern.2.2.2] at cosetBridge
  exact
    Nat.eq_of_mul_eq_mul_right residualNonzero
      (cosetBridge.trans indexCalculation)

/--
A proper residual subgroup and positive residual order force a nontrivial
finite index, so the predicted vacuum count is genuinely greater than one.
-/
theorem applicable_counting_route_predicts_multiple_vacua
    {model : DiscreteSymmetryVacuumCalculationModel System Regime}
    (applicable :
      context.SymmetryCountingRouteApplicableAt model) :
    model.MultipleVacua := by
  rcases applicable with
    ⟨_selected, _pattern, _residualNonzero, properResidual,
      indexCalculation, _cosetBridge⟩
  change 1 < model.predictedCount
  change model.residualOrder < model.parentOrder at properResidual
  by_contra notMultiple
  have predictedAtMostOne : model.predictedCount ≤ 1 :=
    Nat.not_lt.mp notMultiple
  have parentAtMostResidual :
      model.parentOrder ≤ model.residualOrder := by
    rw [indexCalculation]
    simpa using
      Nat.mul_le_mul_right model.residualOrder predictedAtMostOne
  exact (Nat.not_le_of_lt properResidual) parentAtMostResidual

theorem applicable_counting_route_establishes_vacuum_prediction
    {model : DiscreteSymmetryVacuumCalculationModel System Regime}
    (applicable :
      context.SymmetryCountingRouteApplicableAt model) :
    context.EstablishedSymmetryBreakingPredictionAt model := by
  have prediction :=
    context.applicable_counting_route_predicts_vacuum_count applicable
  have multiple :=
    context.applicable_counting_route_predicts_multiple_vacua applicable
  exact
    ⟨applicable.1, applicable.2.1, applicable.2.2.1,
      applicable.2.2.2.1, applicable.2.2.2.2.1,
      applicable.2.2.2.2.2, prediction.2, multiple⟩

/-!
The complete raw finite-symmetry route structurally explains the selected
vacuum multiplicity without consuming an established endpoint. The proof
derives both exact count and nontrivial multiplicity from the coset equation,
positive residual order, and proper residual subgroup.
-/
theorem
    applicable_counting_route_realizes_structural_finite_vacuum_multiplicity_explanation
    {model : DiscreteSymmetryVacuumCalculationModel System Regime}
    (applicable :
      context.SymmetryCountingRouteApplicableAt model) :
    context.DirectStructuralFiniteVacuumMultiplicityExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model)
    model model.selectedDiscreteSymmetryVacuumConstraint
      model.selectedFiniteVacuumMultiplicityPhenomenon ()
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedScope, candidateRoute⟩
    rcases candidateRoute with
      ⟨_selected, pattern, residualNonzero, properResidual,
        indexCalculation, cosetBridge⟩
    have exactCount : candidate.HasExactlyVacua := by
      unfold DiscreteSymmetryVacuumCalculationModel.HasExactlyVacua
      unfold DiscreteSymmetryVacuumCalculationModel.CosetsRealizeVacua
        at cosetBridge
      rw [pattern.2.2.1, pattern.2.2.2] at cosetBridge
      exact
        Nat.eq_of_mul_eq_mul_right residualNonzero
          (cosetBridge.trans indexCalculation)
    have multiple : candidate.MultipleVacua := by
      change 1 < candidate.predictedCount
      change candidate.residualOrder < candidate.parentOrder at properResidual
      by_contra notMultiple
      have predictedAtMostOne : candidate.predictedCount ≤ 1 :=
        Nat.not_lt.mp notMultiple
      have parentAtMostResidual :
          candidate.parentOrder ≤ candidate.residualOrder := by
        rw [indexCalculation]
        simpa using
          Nat.mul_le_mul_right candidate.residualOrder predictedAtMostOne
      exact (Nat.not_le_of_lt properResidual) parentAtMostResidual
    exact
      ⟨rfl, rfl, rfl,
        ⟨pattern, residualNonzero, properResidual, indexCalculation,
          cosetBridge, exactCount, multiple⟩⟩

/-!
A realized typed paper-local counting derivation and complete raw route
source-sensitively explain the selected multiplicity without consuming an
endpoint or ordinary explanation wrapper.
-/
theorem
    source_derivation_and_applicable_counting_route_realize_source_structural_finite_vacuum_multiplicity_explanation
    (model : DiscreteSymmetryVacuumCalculationModel System Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.SymmetryCountingRouteApplicableAt model) :
    context.DirectSourceStructuralFiniteVacuumMultiplicityExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedDiscreteSymmetryVacuumDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedFiniteVacuumMultiplicityPhenomenon ()
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, applicable⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceScope, _sourceRealized,
        _sameCandidate, _ordinaryConstraint, _ordinaryScope, candidateRoute⟩
    rcases candidateRoute with
      ⟨_selected, pattern, residualNonzero, properResidual,
        indexCalculation, cosetBridge⟩
    have exactCount : candidate.HasExactlyVacua := by
      unfold DiscreteSymmetryVacuumCalculationModel.HasExactlyVacua
      unfold DiscreteSymmetryVacuumCalculationModel.CosetsRealizeVacua
        at cosetBridge
      rw [pattern.2.2.1, pattern.2.2.2] at cosetBridge
      exact
        Nat.eq_of_mul_eq_mul_right residualNonzero
          (cosetBridge.trans indexCalculation)
    have multiple : candidate.MultipleVacua := by
      change 1 < candidate.predictedCount
      change candidate.residualOrder < candidate.parentOrder at properResidual
      by_contra notMultiple
      have predictedAtMostOne : candidate.predictedCount ≤ 1 :=
        Nat.not_lt.mp notMultiple
      have parentAtMostResidual :
          candidate.parentOrder ≤ candidate.residualOrder := by
        rw [indexCalculation]
        simpa using
          Nat.mul_le_mul_right candidate.residualOrder predictedAtMostOne
      exact (Nat.not_le_of_lt properResidual) parentAtMostResidual
    exact
      ⟨rfl, rfl, rfl,
        ⟨pattern, residualNonzero, properResidual, indexCalculation,
          cosetBridge, exactCount, multiple⟩⟩

/-- Source-sensitive multiplicity explanation exposes its paper derivation. -/
theorem
    source_structural_finite_vacuum_multiplicity_explanation_exposes_derivation
    (model : DiscreteSymmetryVacuumCalculationModel System Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralFiniteVacuumMultiplicityExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary multiplicity explanation. -/
theorem
    source_structural_finite_vacuum_multiplicity_explanation_entails_ordinary_explanation
    (model : DiscreteSymmetryVacuumCalculationModel System Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralFiniteVacuumMultiplicityExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralFiniteVacuumMultiplicityExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context
      |>.applicable_counting_route_realizes_structural_finite_vacuum_multiplicity_explanation
        satisfies.2.2.2.2.2.2.2

/-- Structural explanation exposes the direct nonvacuous multiplicity. -/
theorem
    structural_finite_vacuum_multiplicity_explanation_exposes_nonvacuous_prediction
    {model : DiscreteSymmetryVacuumCalculationModel System Regime}
    (explanation :
      context.DirectStructuralFiniteVacuumMultiplicityExplanationAt model) :
    model.NonvacuousSymmetryBreakingPredictionAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model)
      model model.selectedFiniteVacuumMultiplicityPhenomenon () explanation
  exact obtains.2.2.2

/-- Structural explanation retains enough raw route data to establish it. -/
theorem
    structural_finite_vacuum_multiplicity_explanation_entails_established_prediction
    {model : DiscreteSymmetryVacuumCalculationModel System Regime}
    (explanation :
      context.DirectStructuralFiniteVacuumMultiplicityExplanationAt model) :
    context.EstablishedSymmetryBreakingPredictionAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context.applicable_counting_route_establishes_vacuum_prediction
      satisfies.2.2.2

theorem established_prediction_exposes_complete_route
    {model : DiscreteSymmetryVacuumCalculationModel System Regime}
    (established :
      context.EstablishedSymmetryBreakingPredictionAt model) :
    context.SymmetryCountingRouteApplicableAt model :=
  ⟨established.1, established.2.1, established.2.2.1,
    established.2.2.2.1, established.2.2.2.2.1,
    established.2.2.2.2.2.1⟩

theorem established_prediction_exposes_selected_semantics
    {model : DiscreteSymmetryVacuumCalculationModel System Regime}
    (established :
      context.EstablishedSymmetryBreakingPredictionAt model) :
    context.SelectedDiscreteSymmetryVacuumSemanticsAt model :=
  established.1

theorem established_prediction_exposes_breaking_pattern
    {model : DiscreteSymmetryVacuumCalculationModel System Regime}
    (established :
      context.EstablishedSymmetryBreakingPredictionAt model) :
    model.FiniteBreakingPattern :=
  established.2.1

theorem established_prediction_exposes_subgroup_index
    {model : DiscreteSymmetryVacuumCalculationModel System Regime}
    (established :
      context.EstablishedSymmetryBreakingPredictionAt model) :
    0 < model.residualOrder ∧
      model.parentOrder = model.predictedCount * model.residualOrder :=
  ⟨established.2.2.1, established.2.2.2.2.1⟩

theorem established_prediction_exposes_proper_residual_order
    {model : DiscreteSymmetryVacuumCalculationModel System Regime}
    (established :
      context.EstablishedSymmetryBreakingPredictionAt model) :
    model.ProperResidualOrder :=
  established.2.2.2.1

theorem established_prediction_exposes_coset_bridge
    {model : DiscreteSymmetryVacuumCalculationModel System Regime}
    (established :
      context.EstablishedSymmetryBreakingPredictionAt model) :
    model.CosetsRealizeVacua :=
  established.2.2.2.2.2.1

theorem established_prediction_predicts_vacuum_count
    {model : DiscreteSymmetryVacuumCalculationModel System Regime}
    (established :
      context.EstablishedSymmetryBreakingPredictionAt model) :
    model.HasExactlyVacua :=
  established.2.2.2.2.2.2.1

theorem established_prediction_realizes_flattened_prediction
    {model : DiscreteSymmetryVacuumCalculationModel System Regime}
    (established :
      context.EstablishedSymmetryBreakingPredictionAt model) :
    context.SymmetryBreakingPredictionAt model :=
  ⟨(context.established_prediction_exposes_complete_route established).2,
    context.established_prediction_predicts_vacuum_count established⟩

/--
The selected established route projects to a direct proper-subgroup,
multiple-vacuum prediction after dropping exact context equality.
-/
theorem
    established_prediction_exhibits_nonvacuous_symmetry_breaking_prediction
    {model : DiscreteSymmetryVacuumCalculationModel System Regime}
    (established :
      context.EstablishedSymmetryBreakingPredictionAt model) :
    model.NonvacuousSymmetryBreakingPredictionAt :=
  established.2

theorem established_prediction_realizes_every_shared_claim
    {model : DiscreteSymmetryVacuumCalculationModel System Regime}
    (established :
      context.EstablishedSymmetryBreakingPredictionAt model) :
    ∀ claim,
      context.DiscreteSymmetryVacuumClaimHoldsAt model claim := by
  intro claim
  cases claim with
  | selectedDiscreteSymmetryVacuumSemantics => exact established.1
  | exactLawSymmetry => exact established.2.1.1
  | spontaneouslyBroken => exact established.2.1.2.1
  | parentSymmetryOrderCalculation => exact established.2.1.2.2.1
  | residualSymmetryOrderCalculation => exact established.2.1.2.2.2
  | positiveResidualOrder => exact established.2.2.1
  | properResidualOrder => exact established.2.2.2.1
  | subgroupIndexCalculation => exact established.2.2.2.2.1
  | cosetsRealizeVacua => exact established.2.2.2.2.2.1
  | symmetryCountingRouteApplicable =>
      exact context.established_prediction_exposes_complete_route established
  | exactVacuumCount => exact established.2.2.2.2.2.2.1
  | multipleVacua => exact established.2.2.2.2.2.2.2
  | establishedSymmetryBreakingPrediction => exact established
  | nonvacuousSymmetryBreakingPrediction => exact established.2

/--
Ground the exact selected finite-vacuum model through paper-local theory use,
world representation, and conditional claim-transfer bridges. The exact-law,
breaking, order, subgroup-index, coset, and vacuum-count propositions remain
independent technical-route inputs.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      DiscreteSymmetryVacuumInterpretation Theory World System Regime)
    (theory : Theory) (world : World)
    (model : DiscreteSymmetryVacuumCalculationModel System Regime)
    (selected : context.SelectedDiscreteSymmetryVacuumSemanticsAt model)
    (theoryUses :
      interpretation.theoryUsesDiscreteSymmetryVacuumModel
        theory model)
    (represents :
      interpretation.discreteSymmetryVacuumModelRepresentsWorld
        model world)
    (theoryTransfer :
      ∀ claim,
        context.DiscreteSymmetryVacuumClaimHoldsAt model claim →
          interpretation.theoryClaim
            theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.DiscreteSymmetryVacuumClaimHoldsAt model claim →
          interpretation.physicalClaim
            world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  let semantics :=
    context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (discreteSymmetryVacuumTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (discreteSymmetryVacuumWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selected, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selected, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion.2⟩

theorem established_prediction_and_grounding_establish_grounded_prediction
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      DiscreteSymmetryVacuumInterpretation Theory World System Regime}
    {theory : Theory} {world : World}
    {model : DiscreteSymmetryVacuumCalculationModel System Regime}
    (established :
      context.EstablishedSymmetryBreakingPredictionAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedSymmetryBreakingPredictionAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_prediction_exposes_complete_technical_route
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      DiscreteSymmetryVacuumInterpretation Theory World System Regime}
    {theory : Theory} {world : World}
    {model : DiscreteSymmetryVacuumCalculationModel System Regime}
    (grounded :
      context.TheoryModelGroundedSymmetryBreakingPredictionAt
        interpretation theory world model) :
    context.SymmetryCountingRouteApplicableAt model :=
  context.established_prediction_exposes_complete_route grounded.1

theorem grounded_prediction_exposes_theory_and_world_bridges
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      DiscreteSymmetryVacuumInterpretation Theory World System Regime}
    {theory : Theory} {world : World}
    {model : DiscreteSymmetryVacuumCalculationModel System Regime}
    (grounded :
      context.TheoryModelGroundedSymmetryBreakingPredictionAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_prediction_exposes_exact_vacuum_count
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      DiscreteSymmetryVacuumInterpretation Theory World System Regime}
    {theory : Theory} {world : World}
    {model : DiscreteSymmetryVacuumCalculationModel System Regime}
    (grounded :
      context.TheoryModelGroundedSymmetryBreakingPredictionAt
        interpretation theory world model) :
    model.HasExactlyVacua :=
  context.established_prediction_predicts_vacuum_count grounded.1

theorem grounded_prediction_transfers_all_claims
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      DiscreteSymmetryVacuumInterpretation Theory World System Regime}
    {theory : Theory} {world : World}
    {model : DiscreteSymmetryVacuumCalculationModel System Regime}
    (grounded :
      context.TheoryModelGroundedSymmetryBreakingPredictionAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails
          (discreteSymmetryVacuumTheoryAt theory model)
          claim ()) ∧
        (context.toTheoryModelContext interpretation
        |>.trueIn
          (discreteSymmetryVacuumWorldAt world model)
          claim ()) := by
  intro claim
  have modelConclusion :
      context.toTheoryModelContext interpretation
        |>.modelEntails model claim () :=
    ⟨grounded.1.1,
      context.established_prediction_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model
        (discreteSymmetryVacuumTheoryAt theory model)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model
        (discreteSymmetryVacuumWorldAt world model)
        claim () modelConclusion grounded.2.2⟩

theorem finite_breaking_and_coset_bridge_predict_vacuum_count
    {model : DiscreteSymmetryVacuumCalculationModel System Regime}
    (selected : context.SelectedDiscreteSymmetryVacuumSemanticsAt model)
    (pattern : model.FiniteBreakingPattern)
    (residualNonzero : 0 < model.residualOrder)
    (properResidual : model.ProperResidualOrder)
    (indexCalculation :
      model.parentOrder = model.predictedCount * model.residualOrder)
    (cosetBridge : model.CosetsRealizeVacua) :
    context.SymmetryBreakingPredictionAt model := by
  exact
    context.applicable_counting_route_predicts_vacuum_count
      (context.finite_breaking_data_make_counting_route_applicable
        selected pattern residualNonzero properResidual indexCalculation
          cosetBridge)

theorem finite_breaking_and_coset_bridge_establish_vacuum_prediction
    {model : DiscreteSymmetryVacuumCalculationModel System Regime}
    (selected : context.SelectedDiscreteSymmetryVacuumSemanticsAt model)
    (pattern : model.FiniteBreakingPattern)
    (residualNonzero : 0 < model.residualOrder)
    (properResidual : model.ProperResidualOrder)
    (indexCalculation :
      model.parentOrder = model.predictedCount * model.residualOrder)
    (cosetBridge : model.CosetsRealizeVacua) :
    context.EstablishedSymmetryBreakingPredictionAt model :=
  context.applicable_counting_route_establishes_vacuum_prediction
    (context.finite_breaking_data_make_counting_route_applicable
      selected pattern residualNonzero properResidual indexCalculation
        cosetBridge)

theorem independent_calculation_agrees_with_established_prediction
    {model : DiscreteSymmetryVacuumCalculationModel System Regime}
    (prediction :
      context.EstablishedSymmetryBreakingPredictionAt model)
    (calculation :
      context.independentlyCalculatedVacuumCount
        model.system model.regime model.predictedCount) :
    context.IndependentCalculationAgreesAt model :=
  ⟨prediction, calculation⟩

theorem independent_calculation_agrees_with_symmetry_prediction
    {model : DiscreteSymmetryVacuumCalculationModel System Regime}
    (selected : context.SelectedDiscreteSymmetryVacuumSemanticsAt model)
    (prediction :
      context.SymmetryBreakingPredictionAt model)
    (calculation :
      context.independentlyCalculatedVacuumCount
        model.system model.regime model.predictedCount) :
    context.IndependentCalculationAgreesAt model :=
  context.independent_calculation_agrees_with_established_prediction
    (context.applicable_counting_route_establishes_vacuum_prediction
      ⟨selected, prediction.1⟩)
    calculation

theorem agreement_exposes_established_prediction
    {model : DiscreteSymmetryVacuumCalculationModel System Regime}
    (agreement :
      context.IndependentCalculationAgreesAt model) :
    context.EstablishedSymmetryBreakingPredictionAt model :=
  agreement.1

theorem agreement_exposes_complete_symmetry_route
    {model : DiscreteSymmetryVacuumCalculationModel System Regime}
    (agreement :
      context.IndependentCalculationAgreesAt model) :
    context.SymmetryCountingRouteApplicableAt model :=
  context.established_prediction_exposes_complete_route agreement.1

theorem agreement_exposes_both_routes
    {model : DiscreteSymmetryVacuumCalculationModel System Regime}
    (agreement :
      context.IndependentCalculationAgreesAt model) :
    model.HasExactlyVacua ∧
      context.independentlyCalculatedVacuumCount
        model.system model.regime model.predictedCount :=
  ⟨context.established_prediction_predicts_vacuum_count agreement.1,
    agreement.2⟩

theorem foundation_breaking_realization_supplies_exact_broken_phase
    {Transformation : Type uTransformation} {Law : Type uLaw}
    {State : Type uState} {Observable : Type uObservable}
    {Value : Type uValue}
    (foundation :
      PhysicsLogic.Philosophy.Symmetry.SelectedPhysicalSymmetryContext
        Transformation Law State Observable Value Regime)
    {law : Law} {transformation : Transformation} {state : State}
    {model : DiscreteSymmetryVacuumCalculationModel System Regime}
    (realization :
      context.RealizesFoundationBreakingAt foundation
        law transformation state model)
    (broken :
      foundation.SpontaneouslyBrokenAt
        law transformation state model.regime) :
    model.ExactLawSymmetry ∧ model.SpontaneouslyBroken := by
  have foundationData :=
    PhysicsLogic.Philosophy.Symmetry.spontaneous_breaking_preserves_law_symmetry
      foundation law transformation state model.regime broken
  exact
    ⟨realization.2.1.mpr foundationData.1,
      realization.2.2.mpr broken⟩

namespace Countermodels

def brokenWithoutCosetBridge :
    DiscreteSymmetryVacuumContext Unit Unit where
  selectedSystem := ()
  selectedRegime := ()
  selectedParentOrder := 4
  selectedResidualOrder := 2
  selectedPredictedCount := 2
  exactLawSymmetry := fun _ _ => True
  spontaneouslyBroken := fun _ _ => True
  parentSymmetryOrder := fun _ _ => 4
  residualSymmetryOrder := fun _ _ => 2
  vacuumCount := fun _ _ => 1
  independentlyCalculatedVacuumCount := fun _ _ _ => False

def brokenWithoutCosetBridgeModel :
    DiscreteSymmetryVacuumCalculationModel Unit Unit :=
  brokenWithoutCosetBridge.selectedCalculation

theorem finite_breaking_pattern_does_not_determine_vacuum_count :
    brokenWithoutCosetBridgeModel.FiniteBreakingPattern ∧
      ¬brokenWithoutCosetBridgeModel.CosetsRealizeVacua ∧
      ¬brokenWithoutCosetBridgeModel.HasExactlyVacua := by
  exact
    ⟨⟨trivial, trivial, rfl, rfl⟩,
      by norm_num [DiscreteSymmetryVacuumCalculationModel.CosetsRealizeVacua,
        brokenWithoutCosetBridgeModel, selectedCalculation, modelAt,
        brokenWithoutCosetBridge],
      by norm_num [DiscreteSymmetryVacuumCalculationModel.HasExactlyVacua,
        brokenWithoutCosetBridgeModel, selectedCalculation, modelAt,
        brokenWithoutCosetBridge]⟩

def zeroResidualOrder :
    DiscreteSymmetryVacuumContext Unit Unit where
  selectedSystem := ()
  selectedRegime := ()
  selectedParentOrder := 0
  selectedResidualOrder := 0
  selectedPredictedCount := 3
  exactLawSymmetry := fun _ _ => True
  spontaneouslyBroken := fun _ _ => True
  parentSymmetryOrder := fun _ _ => 0
  residualSymmetryOrder := fun _ _ => 0
  vacuumCount := fun _ _ => 7
  independentlyCalculatedVacuumCount := fun _ _ _ => False

def zeroResidualOrderModel :
    DiscreteSymmetryVacuumCalculationModel Unit Unit :=
  zeroResidualOrder.selectedCalculation

theorem zero_residual_order_makes_coset_equation_noninformative :
    zeroResidualOrderModel.FiniteBreakingPattern ∧
      0 = 3 * 0 ∧
      zeroResidualOrderModel.CosetsRealizeVacua ∧
      ¬zeroResidualOrderModel.HasExactlyVacua := by
  exact
    ⟨⟨trivial, trivial, rfl, rfl⟩, rfl,
      by norm_num [DiscreteSymmetryVacuumCalculationModel.CosetsRealizeVacua,
        zeroResidualOrderModel, selectedCalculation, modelAt,
        zeroResidualOrder],
      by norm_num [DiscreteSymmetryVacuumCalculationModel.HasExactlyVacua,
        zeroResidualOrderModel, selectedCalculation, modelAt,
        zeroResidualOrder]⟩

/--
A nominal breaking label plus a trivial subgroup index can still predict one
vacuum if the residual order equals the parent order. The strengthened route
rejects this collapsed case through proper residual order and multiple vacua.
-/
def brokenWithoutProperResidual :
    DiscreteSymmetryVacuumContext Unit Unit where
  selectedSystem := ()
  selectedRegime := ()
  selectedParentOrder := 2
  selectedResidualOrder := 2
  selectedPredictedCount := 1
  exactLawSymmetry := fun _ _ => True
  spontaneouslyBroken := fun _ _ => True
  parentSymmetryOrder := fun _ _ => 2
  residualSymmetryOrder := fun _ _ => 2
  vacuumCount := fun _ _ => 1
  independentlyCalculatedVacuumCount := fun _ _ _ => False

def brokenWithoutProperResidualModel :
    DiscreteSymmetryVacuumCalculationModel Unit Unit :=
  brokenWithoutProperResidual.selectedCalculation

theorem
    broken_label_and_trivial_index_do_not_establish_multiple_vacua :
    brokenWithoutProperResidualModel.FiniteBreakingPattern ∧
      0 < brokenWithoutProperResidualModel.residualOrder ∧
      brokenWithoutProperResidualModel.parentOrder =
          brokenWithoutProperResidualModel.predictedCount *
            brokenWithoutProperResidualModel.residualOrder ∧
      brokenWithoutProperResidualModel.CosetsRealizeVacua ∧
      brokenWithoutProperResidualModel.HasExactlyVacua ∧
      ¬brokenWithoutProperResidualModel.ProperResidualOrder ∧
      ¬brokenWithoutProperResidualModel.MultipleVacua ∧
      ¬brokenWithoutProperResidual.SymmetryCountingRouteApplicableAt
        brokenWithoutProperResidualModel ∧
      ¬(brokenWithoutProperResidualModel
        |>.NonvacuousSymmetryBreakingPredictionAt) := by
  norm_num [
    DiscreteSymmetryVacuumCalculationModel.FiniteBreakingPattern,
    DiscreteSymmetryVacuumCalculationModel.ExactLawSymmetry,
    DiscreteSymmetryVacuumCalculationModel.SpontaneouslyBroken,
    DiscreteSymmetryVacuumCalculationModel.ParentOrderCalculation,
    DiscreteSymmetryVacuumCalculationModel.ResidualOrderCalculation,
    DiscreteSymmetryVacuumCalculationModel.ProperResidualOrder,
    DiscreteSymmetryVacuumCalculationModel.MultipleVacua,
    DiscreteSymmetryVacuumCalculationModel.CosetsRealizeVacua,
    DiscreteSymmetryVacuumCalculationModel.HasExactlyVacua,
    DiscreteSymmetryVacuumCalculationModel.TechnicalRouteApplicable,
    DiscreteSymmetryVacuumCalculationModel.NonvacuousSymmetryBreakingPredictionAt,
    SymmetryCountingRouteApplicableAt, brokenWithoutProperResidualModel,
    brokenWithoutProperResidual, selectedCalculation, modelAt]

def rightCountWithoutBreaking :
    DiscreteSymmetryVacuumContext Unit Unit where
  selectedSystem := ()
  selectedRegime := ()
  selectedParentOrder := 4
  selectedResidualOrder := 2
  selectedPredictedCount := 2
  exactLawSymmetry := fun _ _ => True
  spontaneouslyBroken := fun _ _ => False
  parentSymmetryOrder := fun _ _ => 4
  residualSymmetryOrder := fun _ _ => 2
  vacuumCount := fun _ _ => 2
  independentlyCalculatedVacuumCount := fun _ _ count => count = 2

def rightCountWithoutBreakingModel :
    DiscreteSymmetryVacuumCalculationModel Unit Unit :=
  rightCountWithoutBreaking.selectedCalculation

theorem correct_count_and_coset_arithmetic_do_not_establish_breaking :
    rightCountWithoutBreakingModel.HasExactlyVacua ∧
      rightCountWithoutBreakingModel.CosetsRealizeVacua ∧
      ¬rightCountWithoutBreakingModel.FiniteBreakingPattern := by
  refine
    ⟨rfl,
      by norm_num [DiscreteSymmetryVacuumCalculationModel.CosetsRealizeVacua,
        rightCountWithoutBreakingModel, selectedCalculation, modelAt,
        rightCountWithoutBreaking],
      ?_⟩
  intro pattern
  exact pattern.2.1

theorem correct_count_does_not_make_symmetry_counting_route_applicable :
    rightCountWithoutBreakingModel.HasExactlyVacua ∧
      ¬rightCountWithoutBreaking.SymmetryCountingRouteApplicableAt
        rightCountWithoutBreakingModel := by
  refine ⟨rfl, ?_⟩
  intro applicable
  exact applicable.2.1.2.1

theorem correct_count_does_not_establish_symmetry_breaking_prediction :
    rightCountWithoutBreakingModel.HasExactlyVacua ∧
      ¬rightCountWithoutBreaking.EstablishedSymmetryBreakingPredictionAt
        rightCountWithoutBreakingModel := by
  refine ⟨rfl, ?_⟩
  intro established
  exact established.2.1.2.1

/--
The numerically correct count and coset arithmetic still do not realize the
direct physical endpoint when spontaneous breaking is absent.
-/
theorem
    correct_count_without_breaking_does_not_establish_nonvacuous_prediction :
    rightCountWithoutBreakingModel.HasExactlyVacua ∧
      rightCountWithoutBreakingModel.CosetsRealizeVacua ∧
        ¬(rightCountWithoutBreakingModel
          |>.NonvacuousSymmetryBreakingPredictionAt) := by
  refine ⟨rfl, ?_, ?_⟩
  · norm_num [DiscreteSymmetryVacuumCalculationModel.CosetsRealizeVacua,
      rightCountWithoutBreakingModel, selectedCalculation, modelAt,
      rightCountWithoutBreaking]
  · intro nonvacuous
    have broken := nonvacuous.1.2.1
    simp [DiscreteSymmetryVacuumCalculationModel.SpontaneouslyBroken,
      rightCountWithoutBreakingModel, selectedCalculation, modelAt,
      rightCountWithoutBreaking] at broken

def validPredictionWithoutIndependentCalculation :
    DiscreteSymmetryVacuumContext Unit Unit where
  selectedSystem := ()
  selectedRegime := ()
  selectedParentOrder := 4
  selectedResidualOrder := 2
  selectedPredictedCount := 2
  exactLawSymmetry := fun _ _ => True
  spontaneouslyBroken := fun _ _ => True
  parentSymmetryOrder := fun _ _ => 4
  residualSymmetryOrder := fun _ _ => 2
  vacuumCount := fun _ _ => 2
  independentlyCalculatedVacuumCount := fun _ _ _ => False

def validPredictionWithoutIndependentCalculationModel :
    DiscreteSymmetryVacuumCalculationModel Unit Unit :=
  validPredictionWithoutIndependentCalculation.selectedCalculation

theorem applicable_symmetry_counting_route_does_not_supply_independent_calculation :
    validPredictionWithoutIndependentCalculation.SymmetryCountingRouteApplicableAt
        validPredictionWithoutIndependentCalculationModel ∧
      validPredictionWithoutIndependentCalculationModel.HasExactlyVacua ∧
      ¬validPredictionWithoutIndependentCalculation.independentlyCalculatedVacuumCount
        () () 2 := by
  exact
    ⟨⟨rfl, ⟨⟨trivial, trivial, rfl, rfl⟩,
        by norm_num [validPredictionWithoutIndependentCalculationModel,
          validPredictionWithoutIndependentCalculation,
          selectedCalculation, modelAt],
        by norm_num [
          DiscreteSymmetryVacuumCalculationModel.ProperResidualOrder,
          validPredictionWithoutIndependentCalculationModel,
          validPredictionWithoutIndependentCalculation,
          selectedCalculation, modelAt],
        by norm_num [validPredictionWithoutIndependentCalculationModel,
          validPredictionWithoutIndependentCalculation,
          selectedCalculation, modelAt],
        by norm_num [
          DiscreteSymmetryVacuumCalculationModel.CosetsRealizeVacua,
          validPredictionWithoutIndependentCalculationModel,
          selectedCalculation, modelAt,
          validPredictionWithoutIndependentCalculation]⟩⟩,
      rfl, id⟩

theorem established_symmetry_prediction_does_not_supply_independent_calculation :
    validPredictionWithoutIndependentCalculation.EstablishedSymmetryBreakingPredictionAt
        validPredictionWithoutIndependentCalculationModel ∧
      ¬validPredictionWithoutIndependentCalculation.independentlyCalculatedVacuumCount
        () () 2 := by
  exact
    ⟨validPredictionWithoutIndependentCalculation
        |>.applicable_counting_route_establishes_vacuum_prediction
          applicable_symmetry_counting_route_does_not_supply_independent_calculation.1,
      id⟩

/--
The positive finite route has a proper residual subgroup and therefore reaches
the direct multiple-vacuum endpoint without an independent calculation.
-/
theorem
    valid_prediction_model_realizes_nonvacuous_symmetry_breaking_prediction :
    validPredictionWithoutIndependentCalculationModel
      |>.NonvacuousSymmetryBreakingPredictionAt :=
  validPredictionWithoutIndependentCalculation
    |>.established_prediction_exhibits_nonvacuous_symmetry_breaking_prediction
      established_symmetry_prediction_does_not_supply_independent_calculation.1

theorem valid_prediction_route_realizes_structural_explanation :
    validPredictionWithoutIndependentCalculation
      |>.DirectStructuralFiniteVacuumMultiplicityExplanationAt
        validPredictionWithoutIndependentCalculationModel := by
  apply
    validPredictionWithoutIndependentCalculation
      |>.applicable_counting_route_realizes_structural_finite_vacuum_multiplicity_explanation
  exact
    applicable_symmetry_counting_route_does_not_supply_independent_calculation.1

/-!
A valid finite-vacuum prediction, its route, and ordinary explanation do not
manufacture the paper-local symmetry-breaking and coset-counting derivation.
-/
theorem
    valid_prediction_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    (validPredictionWithoutIndependentCalculation
        |>.EstablishedSymmetryBreakingPredictionAt
          validPredictionWithoutIndependentCalculationModel) ∧
      (validPredictionWithoutIndependentCalculation
        |>.SymmetryCountingRouteApplicableAt
          validPredictionWithoutIndependentCalculationModel) ∧
        (validPredictionWithoutIndependentCalculation
          |>.DirectStructuralFiniteVacuumMultiplicityExplanationAt
            validPredictionWithoutIndependentCalculationModel) ∧
          ¬(validPredictionWithoutIndependentCalculation
            |>.DirectSourceStructuralFiniteVacuumMultiplicityExplanationAt
              validPredictionWithoutIndependentCalculationModel ()
                (fun _ : Unit => False)) := by
  have established :=
    established_symmetry_prediction_does_not_supply_independent_calculation.1
  have route :=
    applicable_symmetry_counting_route_does_not_supply_independent_calculation.1
  have ordinary :=
    validPredictionWithoutIndependentCalculation
      |>.applicable_counting_route_realizes_structural_finite_vacuum_multiplicity_explanation
        route
  refine ⟨established, route, ordinary, ?_⟩
  intro sourced
  exact
    validPredictionWithoutIndependentCalculation
      |>.source_structural_finite_vacuum_multiplicity_explanation_exposes_derivation
        validPredictionWithoutIndependentCalculationModel sourced

theorem independent_count_does_not_supply_symmetry_prediction :
    rightCountWithoutBreaking.independentlyCalculatedVacuumCount () () 2 ∧
      ¬rightCountWithoutBreaking.IndependentCalculationAgreesAt
        rightCountWithoutBreakingModel := by
  constructor
  · rfl
  · intro agreement
    exact agreement.1.2.1.2.1

inductive TestTheory where
  | selected

inductive TestWorld where
  | selected

def theoryRejectsEstablishedPrediction :
    DiscreteSymmetryVacuumInterpretation
      TestTheory TestWorld Unit Unit where
  theoryUsesDiscreteSymmetryVacuumModel := fun _ _ => True
  discreteSymmetryVacuumModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    claim ≠ .establishedSymmetryBreakingPrediction
  physicalClaim := fun _ _ _ => True

theorem established_prediction_does_not_supply_theory_model_grounding :
    validPredictionWithoutIndependentCalculation.EstablishedSymmetryBreakingPredictionAt
        validPredictionWithoutIndependentCalculationModel ∧
      ¬validPredictionWithoutIndependentCalculation.TheoryModelGroundingAt
        theoryRejectsEstablishedPrediction
        .selected .selected validPredictionWithoutIndependentCalculationModel := by
  have established :
      validPredictionWithoutIndependentCalculation
        |>.EstablishedSymmetryBreakingPredictionAt
          validPredictionWithoutIndependentCalculationModel :=
    validPredictionWithoutIndependentCalculation
      |>.applicable_counting_route_establishes_vacuum_prediction
        applicable_symmetry_counting_route_does_not_supply_independent_calculation.1
  refine ⟨established, ?_⟩
  intro grounding
  have transferred :=
    grounding.1.2
      DiscreteSymmetryVacuumClaim.establishedSymmetryBreakingPrediction
      ⟨established.1, established⟩
  exact transferred.2 rfl

def allVacuumClaimsTrue :
    DiscreteSymmetryVacuumInterpretation
      TestTheory TestWorld Unit Unit where
  theoryUsesDiscreteSymmetryVacuumModel := fun _ _ => True
  discreteSymmetryVacuumModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def selectedVacuumModelGroundingWithoutBreakingRoute :
    rightCountWithoutBreaking.TheoryModelGroundingAt
      allVacuumClaimsTrue .selected .selected
        rightCountWithoutBreakingModel := by
  apply
    rightCountWithoutBreaking.theory_model_inputs_establish_grounding
      allVacuumClaimsTrue .selected .selected rightCountWithoutBreakingModel
      rfl
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_symmetry_counting_route :
    rightCountWithoutBreaking.TheoryModelGroundingAt
        allVacuumClaimsTrue .selected .selected
          rightCountWithoutBreakingModel ∧
      ¬rightCountWithoutBreaking.SymmetryCountingRouteApplicableAt
        rightCountWithoutBreakingModel :=
  ⟨selectedVacuumModelGroundingWithoutBreakingRoute,
    correct_count_does_not_make_symmetry_counting_route_applicable.2⟩

theorem theory_and_world_vacuum_claims_do_not_reconstruct_counting_route :
    let calculation :=
      rightCountWithoutBreakingModel
    let semantic :=
      rightCountWithoutBreaking.toTheoryModelContext
        allVacuumClaimsTrue
    semantic.theoryEntails
        (discreteSymmetryVacuumTheoryAt TestTheory.selected calculation)
        .establishedSymmetryBreakingPrediction () ∧
      semantic.trueIn
          (discreteSymmetryVacuumWorldAt TestWorld.selected calculation)
          .establishedSymmetryBreakingPrediction () ∧
        ¬rightCountWithoutBreaking.SymmetryCountingRouteApplicableAt
          calculation := by
  dsimp
  exact
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩,
      correct_count_does_not_make_symmetry_counting_route_applicable.2⟩

/--
Finite source-shaped context used for both exact-retention and direct
activity audits.  The selected model realizes a proper order-four to
order-two breaking pattern with two vacua, while every relation is sensitive
to the selected system and regime.
-/
def selectedSemanticsContext :
    DiscreteSymmetryVacuumContext Bool Bool where
  selectedSystem := false
  selectedRegime := false
  selectedParentOrder := 4
  selectedResidualOrder := 2
  selectedPredictedCount := 2
  exactLawSymmetry := fun system regime =>
    system = false ∧ regime = false
  spontaneouslyBroken := fun system regime =>
    system = false ∧ regime = false
  parentSymmetryOrder := fun system regime =>
    if system = false ∧ regime = false then 4 else 0
  residualSymmetryOrder := fun system regime =>
    if system = false ∧ regime = false then 2 else 0
  vacuumCount := fun system regime =>
    if system = false ∧ regime = false then 2 else 0
  independentlyCalculatedVacuumCount := fun _ _ _ => False

def selectedSemanticsModel :
    DiscreteSymmetryVacuumCalculationModel Bool Bool :=
  selectedSemanticsContext.selectedCalculation

/-- A context with the same relation families but a different selected system. -/
def unselectedOutputContext :
    DiscreteSymmetryVacuumContext Bool Bool :=
  { selectedSemanticsContext with selectedSystem := true }

def changedSystemModel :
    DiscreteSymmetryVacuumCalculationModel Bool Bool :=
  { selectedSemanticsModel with system := true }

def changedRegimeModel :
    DiscreteSymmetryVacuumCalculationModel Bool Bool :=
  { selectedSemanticsModel with regime := true }

def changedParentOrderModel :
    DiscreteSymmetryVacuumCalculationModel Bool Bool :=
  { selectedSemanticsModel with parentOrder := 5 }

def changedResidualOrderModel :
    DiscreteSymmetryVacuumCalculationModel Bool Bool :=
  { selectedSemanticsModel with residualOrder := 3 }

def changedPredictedCountModel :
    DiscreteSymmetryVacuumCalculationModel Bool Bool :=
  { selectedSemanticsModel with predictedCount := 3 }

def changedExactLawModel :
    DiscreteSymmetryVacuumCalculationModel Bool Bool :=
  { selectedSemanticsModel with exactLawSymmetry := fun _ _ => False }

def changedBreakingModel :
    DiscreteSymmetryVacuumCalculationModel Bool Bool :=
  { selectedSemanticsModel with spontaneouslyBroken := fun _ _ => False }

def changedParentOrderRelationModel :
    DiscreteSymmetryVacuumCalculationModel Bool Bool :=
  { selectedSemanticsModel with parentSymmetryOrder := fun _ _ => 1 }

def changedResidualOrderRelationModel :
    DiscreteSymmetryVacuumCalculationModel Bool Bool :=
  { selectedSemanticsModel with residualSymmetryOrder := fun _ _ => 1 }

def changedVacuumCountModel :
    DiscreteSymmetryVacuumCalculationModel Bool Bool :=
  { selectedSemanticsModel with vacuumCount := fun _ _ => 1 }

inductive SelectedDiscreteVacuumIndex where
  | system
  | regime
  | parentOrder
  | residualOrder
  | predictedCount
deriving DecidableEq, Repr

def mutateSelectedDiscreteVacuumIndex :
    SelectedDiscreteVacuumIndex →
      DiscreteSymmetryVacuumCalculationModel Bool Bool
  | .system => changedSystemModel
  | .regime => changedRegimeModel
  | .parentOrder => changedParentOrderModel
  | .residualOrder => changedResidualOrderModel
  | .predictedCount => changedPredictedCountModel

inductive DiscreteVacuumRelationFamily where
  | exactLawSymmetry
  | spontaneouslyBroken
  | parentSymmetryOrder
  | residualSymmetryOrder
  | vacuumCount
deriving DecidableEq, Repr

def mutateDiscreteVacuumRelationFamily :
    DiscreteVacuumRelationFamily →
      DiscreteSymmetryVacuumCalculationModel Bool Bool
  | .exactLawSymmetry => changedExactLawModel
  | .spontaneouslyBroken => changedBreakingModel
  | .parentSymmetryOrder => changedParentOrderRelationModel
  | .residualSymmetryOrder => changedResidualOrderRelationModel
  | .vacuumCount => changedVacuumCountModel

theorem selected_discrete_vacuum_indices_are_distinct :
    selectedSemanticsContext.SelectedDiscreteSymmetryVacuumSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedDiscreteSymmetryVacuumSemanticsAt
        changedSystemModel) ∧
      (¬selectedSemanticsContext.SelectedDiscreteSymmetryVacuumSemanticsAt
        changedRegimeModel) ∧
      (¬selectedSemanticsContext.SelectedDiscreteSymmetryVacuumSemanticsAt
        changedParentOrderModel) ∧
      (¬selectedSemanticsContext.SelectedDiscreteSymmetryVacuumSemanticsAt
        changedResidualOrderModel) ∧
      ¬selectedSemanticsContext.SelectedDiscreteSymmetryVacuumSemanticsAt
        changedPredictedCountModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg (fun model => model.system) selected
    simp [changedSystemModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedCalculation, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.regime) selected
    simp [changedRegimeModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedCalculation, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.parentOrder) selected
    norm_num [changedParentOrderModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedCalculation, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.residualOrder) selected
    norm_num [changedResidualOrderModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedCalculation, modelAt] at changed
  · intro selected
    have changed := congrArg (fun model => model.predictedCount) selected
    norm_num [changedPredictedCountModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedCalculation, modelAt] at changed

theorem selected_discrete_vacuum_relations_are_not_semantically_inert :
    (¬selectedSemanticsContext.SelectedDiscreteSymmetryVacuumSemanticsAt
        changedExactLawModel) ∧
      (¬selectedSemanticsContext.SelectedDiscreteSymmetryVacuumSemanticsAt
        changedBreakingModel) ∧
      (¬selectedSemanticsContext.SelectedDiscreteSymmetryVacuumSemanticsAt
        changedParentOrderRelationModel) ∧
      (¬selectedSemanticsContext.SelectedDiscreteSymmetryVacuumSemanticsAt
        changedResidualOrderRelationModel) ∧
      ¬selectedSemanticsContext.SelectedDiscreteSymmetryVacuumSemanticsAt
        changedVacuumCountModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed :=
      congrArg (fun model => model.exactLawSymmetry false false) selected
    simp [changedExactLawModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedCalculation, modelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.spontaneouslyBroken false false) selected
    simp [changedBreakingModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedCalculation, modelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.parentSymmetryOrder false false) selected
    norm_num [changedParentOrderRelationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedCalculation, modelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.residualSymmetryOrder false false) selected
    norm_num [changedResidualOrderRelationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedCalculation, modelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.vacuumCount false false) selected
    norm_num [changedVacuumCountModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedCalculation, modelAt] at changed

theorem
    selected_semantics_model_realizes_nonvacuous_symmetry_breaking_prediction :
    selectedSemanticsModel.NonvacuousSymmetryBreakingPredictionAt := by
  norm_num [
    DiscreteSymmetryVacuumCalculationModel.NonvacuousSymmetryBreakingPredictionAt,
    DiscreteSymmetryVacuumCalculationModel.FiniteBreakingPattern,
    DiscreteSymmetryVacuumCalculationModel.ExactLawSymmetry,
    DiscreteSymmetryVacuumCalculationModel.SpontaneouslyBroken,
    DiscreteSymmetryVacuumCalculationModel.ParentOrderCalculation,
    DiscreteSymmetryVacuumCalculationModel.ResidualOrderCalculation,
    DiscreteSymmetryVacuumCalculationModel.ProperResidualOrder,
    DiscreteSymmetryVacuumCalculationModel.CosetsRealizeVacua,
    DiscreteSymmetryVacuumCalculationModel.HasExactlyVacua,
    DiscreteSymmetryVacuumCalculationModel.MultipleVacua,
    selectedSemanticsModel, selectedSemanticsContext, selectedCalculation,
    modelAt]

theorem
    direct_vacuum_outputs_without_context_selection_do_not_establish_prediction :
    selectedSemanticsModel.NonvacuousSymmetryBreakingPredictionAt ∧
      (¬unselectedOutputContext.SelectedDiscreteSymmetryVacuumSemanticsAt
        selectedSemanticsModel) ∧
        ¬unselectedOutputContext.EstablishedSymmetryBreakingPredictionAt
          selectedSemanticsModel := by
  have unselected :
      ¬unselectedOutputContext.SelectedDiscreteSymmetryVacuumSemanticsAt
        selectedSemanticsModel := by
    intro selected
    have changed := congrArg (fun model => model.system) selected
    simp [unselectedOutputContext, selectedSemanticsModel,
      selectedSemanticsContext, selectedCalculation, modelAt] at changed
  exact
    ⟨selected_semantics_model_realizes_nonvacuous_symmetry_breaking_prediction,
      unselected, fun established => unselected established.1⟩

theorem
    every_selected_discrete_vacuum_index_directly_changes_nonvacuous_prediction :
    ∀ index : SelectedDiscreteVacuumIndex,
      selectedSemanticsModel.NonvacuousSymmetryBreakingPredictionAt ∧
        ¬((mutateSelectedDiscreteVacuumIndex index)
          |>.NonvacuousSymmetryBreakingPredictionAt) := by
  intro index
  constructor
  · exact
      selected_semantics_model_realizes_nonvacuous_symmetry_breaking_prediction
  · cases index <;>
      norm_num [
        DiscreteSymmetryVacuumCalculationModel.NonvacuousSymmetryBreakingPredictionAt,
        DiscreteSymmetryVacuumCalculationModel.FiniteBreakingPattern,
        DiscreteSymmetryVacuumCalculationModel.ExactLawSymmetry,
        DiscreteSymmetryVacuumCalculationModel.SpontaneouslyBroken,
        DiscreteSymmetryVacuumCalculationModel.ParentOrderCalculation,
        DiscreteSymmetryVacuumCalculationModel.ResidualOrderCalculation,
        DiscreteSymmetryVacuumCalculationModel.ProperResidualOrder,
        DiscreteSymmetryVacuumCalculationModel.CosetsRealizeVacua,
        DiscreteSymmetryVacuumCalculationModel.HasExactlyVacua,
        DiscreteSymmetryVacuumCalculationModel.MultipleVacua,
        mutateSelectedDiscreteVacuumIndex, changedSystemModel,
        changedRegimeModel, changedParentOrderModel,
        changedResidualOrderModel, changedPredictedCountModel,
        selectedSemanticsModel, selectedSemanticsContext, selectedCalculation,
        modelAt]

theorem
    every_discrete_vacuum_relation_family_directly_changes_nonvacuous_prediction :
    ∀ relation : DiscreteVacuumRelationFamily,
      selectedSemanticsModel.NonvacuousSymmetryBreakingPredictionAt ∧
        ¬((mutateDiscreteVacuumRelationFamily relation)
          |>.NonvacuousSymmetryBreakingPredictionAt) := by
  intro relation
  constructor
  · exact
      selected_semantics_model_realizes_nonvacuous_symmetry_breaking_prediction
  · cases relation <;>
      norm_num [
        DiscreteSymmetryVacuumCalculationModel.NonvacuousSymmetryBreakingPredictionAt,
        DiscreteSymmetryVacuumCalculationModel.FiniteBreakingPattern,
        DiscreteSymmetryVacuumCalculationModel.ExactLawSymmetry,
        DiscreteSymmetryVacuumCalculationModel.SpontaneouslyBroken,
        DiscreteSymmetryVacuumCalculationModel.ParentOrderCalculation,
        DiscreteSymmetryVacuumCalculationModel.ResidualOrderCalculation,
        DiscreteSymmetryVacuumCalculationModel.ProperResidualOrder,
        DiscreteSymmetryVacuumCalculationModel.CosetsRealizeVacua,
        DiscreteSymmetryVacuumCalculationModel.HasExactlyVacua,
        DiscreteSymmetryVacuumCalculationModel.MultipleVacua,
        mutateDiscreteVacuumRelationFamily, changedExactLawModel,
        changedBreakingModel, changedParentOrderRelationModel,
        changedResidualOrderRelationModel, changedVacuumCountModel,
        selectedSemanticsModel, selectedSemanticsContext, selectedCalculation,
        modelAt]

theorem
    all_ten_discrete_vacuum_components_directly_change_nonvacuous_prediction :
    (∀ index : SelectedDiscreteVacuumIndex,
      selectedSemanticsModel.NonvacuousSymmetryBreakingPredictionAt ∧
        ¬((mutateSelectedDiscreteVacuumIndex index)
          |>.NonvacuousSymmetryBreakingPredictionAt)) ∧
      (∀ relation : DiscreteVacuumRelationFamily,
        selectedSemanticsModel.NonvacuousSymmetryBreakingPredictionAt ∧
          ¬((mutateDiscreteVacuumRelationFamily relation)
            |>.NonvacuousSymmetryBreakingPredictionAt)) :=
  ⟨every_selected_discrete_vacuum_index_directly_changes_nonvacuous_prediction,
    every_discrete_vacuum_relation_family_directly_changes_nonvacuous_prediction⟩

inductive PhysicalDiscreteVacuumSource where
  | witten1982
  | seibergWitten1994
deriving DecidableEq, Repr

inductive PhysicalDiscreteVacuumTheory where
  | pureNOneSUN
  | massDeformedNOneSUTwo
deriving DecidableEq, Repr

inductive PhysicalDiscreteVacuumMechanism where
  | conjecturalGluinoCondensation
  | isolatedMonopoleAndDyonCondensation
deriving DecidableEq, Repr

structure PhysicalDiscreteVacuumReadout where
  source : PhysicalDiscreteVacuumSource
  theory : PhysicalDiscreteVacuumTheory
  mechanism : PhysicalDiscreteVacuumMechanism
  colors : Nat
  microscopicAnomalyFreeOrder : Nat
  parentSymmetryOrder : Nat
  residualSymmetryOrder : Nat
  predictedVacuumCount : Nat
  finiteVolumeIndexMagnitude : Nat
  finiteVolumeIndexEstablished : Bool
  gluinoCondensateHypothesized : Bool
  gluinoCondensateEstablished : Bool
  finiteVolumeVacuumIdentificationEstablished : Bool
  massDeformationApplied : Bool
  distinctChargedSingularityCount : Nat
  chargedVacuaIndependentlyEstablished : Bool
  monopoleMagneticCharge : Int
  dyonElectricCharge : Int

def physicalWitten1982ConditionalDiscreteVacua :
    PhysicalDiscreteVacuumReadout where
  source := .witten1982
  theory := .pureNOneSUN
  mechanism := .conjecturalGluinoCondensation
  colors := 3
  microscopicAnomalyFreeOrder := 6
  parentSymmetryOrder := 6
  residualSymmetryOrder := 2
  predictedVacuumCount := 3
  finiteVolumeIndexMagnitude := 3
  finiteVolumeIndexEstablished := true
  gluinoCondensateHypothesized := true
  gluinoCondensateEstablished := false
  finiteVolumeVacuumIdentificationEstablished := false
  massDeformationApplied := false
  distinctChargedSingularityCount := 0
  chargedVacuaIndependentlyEstablished := false
  monopoleMagneticCharge := 0
  dyonElectricCharge := 0

def physicalSeibergWitten1994ChargedDiscreteVacua :
    PhysicalDiscreteVacuumReadout where
  source := .seibergWitten1994
  theory := .massDeformedNOneSUTwo
  mechanism := .isolatedMonopoleAndDyonCondensation
  colors := 2
  microscopicAnomalyFreeOrder := 8
  parentSymmetryOrder := 4
  residualSymmetryOrder := 2
  predictedVacuumCount := 2
  finiteVolumeIndexMagnitude := 0
  finiteVolumeIndexEstablished := false
  gluinoCondensateHypothesized := false
  gluinoCondensateEstablished := false
  finiteVolumeVacuumIdentificationEstablished := false
  massDeformationApplied := true
  distinctChargedSingularityCount := 2
  chargedVacuaIndependentlyEstablished := true
  monopoleMagneticCharge := 1
  dyonElectricCharge := -1

def PhysicalWittenConditionalDiscreteVacuaAt
    (readout : PhysicalDiscreteVacuumReadout) : Prop :=
  readout.source = .witten1982 ∧
    readout.theory = .pureNOneSUN ∧
      readout.mechanism = .conjecturalGluinoCondensation ∧
        readout.microscopicAnomalyFreeOrder = 2 * readout.colors ∧
          readout.parentSymmetryOrder =
              readout.microscopicAnomalyFreeOrder ∧
            readout.residualSymmetryOrder = 2 ∧
              readout.parentSymmetryOrder =
                  readout.predictedVacuumCount *
                    readout.residualSymmetryOrder ∧
                readout.predictedVacuumCount = readout.colors ∧
                  readout.finiteVolumeIndexMagnitude = readout.colors ∧
                    readout.finiteVolumeIndexEstablished = true ∧
                      readout.gluinoCondensateHypothesized = true ∧
                        readout.gluinoCondensateEstablished = false ∧
                          readout.finiteVolumeVacuumIdentificationEstablished =
                              false ∧
                            readout.massDeformationApplied = false ∧
                              readout.chargedVacuaIndependentlyEstablished = false

def PhysicalSeibergWittenChargedDiscreteVacuaAt
    (readout : PhysicalDiscreteVacuumReadout) : Prop :=
  readout.source = .seibergWitten1994 ∧
    readout.theory = .massDeformedNOneSUTwo ∧
      readout.mechanism = .isolatedMonopoleAndDyonCondensation ∧
        readout.microscopicAnomalyFreeOrder = 8 ∧
          readout.parentSymmetryOrder = 4 ∧
            readout.residualSymmetryOrder = 2 ∧
              readout.parentSymmetryOrder =
                  readout.predictedVacuumCount *
                    readout.residualSymmetryOrder ∧
                readout.predictedVacuumCount = 2 ∧
                  readout.massDeformationApplied = true ∧
                    readout.distinctChargedSingularityCount =
                        readout.predictedVacuumCount ∧
                      readout.chargedVacuaIndependentlyEstablished = true ∧
                        readout.monopoleMagneticCharge = 1 ∧
                          readout.dyonElectricCharge = -1 ∧
                            readout.gluinoCondensateEstablished = false

theorem physical_witten_conditional_discrete_vacua_are_nonvacuous :
    PhysicalWittenConditionalDiscreteVacuaAt
      physicalWitten1982ConditionalDiscreteVacua := by
  norm_num [PhysicalWittenConditionalDiscreteVacuaAt,
    physicalWitten1982ConditionalDiscreteVacua]

theorem physical_seiberg_witten_charged_discrete_vacua_are_nonvacuous :
    PhysicalSeibergWittenChargedDiscreteVacuaAt
      physicalSeibergWitten1994ChargedDiscreteVacua := by
  norm_num [PhysicalSeibergWittenChargedDiscreteVacuaAt,
    physicalSeibergWitten1994ChargedDiscreteVacua]

def physicalWittenDiscreteCondensateOverclaim :
    PhysicalDiscreteVacuumReadout :=
  { physicalWitten1982ConditionalDiscreteVacua with
    gluinoCondensateEstablished := true }

def physicalWittenDiscreteInfiniteVolumeOverclaim :
    PhysicalDiscreteVacuumReadout :=
  { physicalWitten1982ConditionalDiscreteVacua with
    finiteVolumeVacuumIdentificationEstablished := true }

def physicalWittenUnbrokenDiscreteParent :
    PhysicalDiscreteVacuumReadout :=
  { physicalWitten1982ConditionalDiscreteVacua with
    residualSymmetryOrder := 6 }

def physicalSeibergWittenMissingChargedSingularity :
    PhysicalDiscreteVacuumReadout :=
  { physicalSeibergWitten1994ChargedDiscreteVacua with
    distinctChargedSingularityCount := 1 }

def physicalSeibergWittenWrongChargedVacuum :
    PhysicalDiscreteVacuumReadout :=
  { physicalSeibergWitten1994ChargedDiscreteVacua with
    dyonElectricCharge := 0 }

theorem physical_discrete_vacua_reject_condensate_and_volume_overclaims :
    ¬PhysicalWittenConditionalDiscreteVacuaAt
        physicalWittenDiscreteCondensateOverclaim ∧
      ¬PhysicalWittenConditionalDiscreteVacuaAt
        physicalWittenDiscreteInfiniteVolumeOverclaim ∧
        ¬PhysicalWittenConditionalDiscreteVacuaAt
          physicalWittenUnbrokenDiscreteParent := by
  norm_num [PhysicalWittenConditionalDiscreteVacuaAt,
    physicalWittenDiscreteCondensateOverclaim,
    physicalWittenDiscreteInfiniteVolumeOverclaim,
    physicalWittenUnbrokenDiscreteParent,
    physicalWitten1982ConditionalDiscreteVacua]

theorem physical_discrete_vacua_reject_missing_singularities_and_wrong_charges :
    ¬PhysicalSeibergWittenChargedDiscreteVacuaAt
        physicalSeibergWittenMissingChargedSingularity ∧
      ¬PhysicalSeibergWittenChargedDiscreteVacuaAt
        physicalSeibergWittenWrongChargedVacuum := by
  norm_num [PhysicalSeibergWittenChargedDiscreteVacuaAt,
    physicalSeibergWittenMissingChargedSingularity,
    physicalSeibergWittenWrongChargedVacuum,
    physicalSeibergWitten1994ChargedDiscreteVacua]

theorem
    discrete_vacua_distinguish_conditional_gluino_cosets_and_mass_deformed_monopole_vacua :
    PhysicalWittenConditionalDiscreteVacuaAt
        physicalWitten1982ConditionalDiscreteVacua ∧
      PhysicalSeibergWittenChargedDiscreteVacuaAt
        physicalSeibergWitten1994ChargedDiscreteVacua ∧
        physicalWitten1982ConditionalDiscreteVacua.microscopicAnomalyFreeOrder =
            6 ∧
          physicalWitten1982ConditionalDiscreteVacua.predictedVacuumCount =
              3 ∧
            physicalSeibergWitten1994ChargedDiscreteVacua.microscopicAnomalyFreeOrder =
                8 ∧
              physicalSeibergWitten1994ChargedDiscreteVacua.parentSymmetryOrder =
                  4 ∧
                physicalSeibergWitten1994ChargedDiscreteVacua.predictedVacuumCount =
                    2 ∧
                  ¬PhysicalWittenConditionalDiscreteVacuaAt
                    physicalWittenDiscreteCondensateOverclaim ∧
                    ¬PhysicalSeibergWittenChargedDiscreteVacuaAt
                      physicalSeibergWittenMissingChargedSingularity := by
  norm_num [PhysicalWittenConditionalDiscreteVacuaAt,
    PhysicalSeibergWittenChargedDiscreteVacuaAt,
    physicalWittenDiscreteCondensateOverclaim,
    physicalSeibergWittenMissingChargedSingularity,
    physicalWitten1982ConditionalDiscreteVacua,
    physicalSeibergWitten1994ChargedDiscreteVacua]

end Countermodels

end DiscreteSymmetryVacuumContext

end PhysicsLogic.Framework
