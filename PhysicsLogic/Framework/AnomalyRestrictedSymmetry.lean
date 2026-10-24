import Mathlib.Tactic.NormNum
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Framework.QuantumCurrentAnomaly
import PhysicsLogic.Paradigm.ExplanationModes

/-!
# Anomaly-Restricted Finite Symmetry

Witten's 1982 supersymmetric-index paper and Seiberg-Witten 1994
independently use the same narrow quantum-field-theory inference after the
current anomaly has been established. A paper-local anomaly calculation fixes
the anomaly coefficient, selects a nontrivial anomaly sector, verifies that
the candidate finite subgroup preserves the quantum measure, and excludes
larger candidates by the anomaly phase. A separate interpretation bridge then
identifies that maximal anomaly-free subgroup as an exact quantum law.

This module does not define a current, path-integral measure, instanton,
fermion representation, chiral charge, condensate, or vacuum. The coefficient
and phase calculations remain explicit theorem premises rather than locally
proved mathematics. In particular, an exact anomaly-free subgroup is kept
logically separate from any later spontaneous breaking of that subgroup.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Paradigm.SymmetryBreakingAndAnomaly
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Philosophy.TheoryModel

universe uSystem uSymmetry uTheory uWorld uDerivation

/--
Technical data for identifying the exact finite quantum subgroup left by a
current anomaly in a selected physical system.

The current-level anomaly route is supplied by the independently earned
`QuantumCurrentAnomalyContext`. The coefficient, anomaly-sector test,
measure-phase tests, residual order, and exact finite-law predicate remain
technical, paper-local data.
-/
structure AnomalyRestrictedSymmetryContext
    (System : Type uSystem) (Symmetry : Type uSymmetry) where
  currentAnomaly :
    QuantumCurrentAnomalyContext System Symmetry
  selectedOrder : Nat
  anomalyCoefficient : System → Symmetry → Nat
  selectedNontrivialAnomalySector : System → Symmetry → Prop
  candidateSubgroupPreservesQuantumMeasure :
    System → Symmetry → Nat → Prop
  largerSubgroupsObstructedByAnomalyPhase :
    System → Symmetry → Nat → Prop
  residualSubgroupOrder : System → Symmetry → Nat
  exactFiniteQuantumSymmetry : System → Symmetry → Nat → Prop

/--
Proof-free data for one selected anomaly-reduction calculation. The model
retains the exact upstream current model and all six downstream relation
families used by the route. No field carries a proof of anomaly, coefficient
calculation, sector selection, phase test, exact symmetry, theory use, or
physical representation.
-/
structure AnomalyRestrictedSymmetryCalculationModel
    (System : Type uSystem) (Symmetry : Type uSymmetry) where
  system : System
  symmetry : Symmetry
  order : Nat
  currentAnomaly :
    QuantumCurrentAnomalyCalculationModel System Symmetry
  anomalyCoefficient : System → Symmetry → Nat
  selectedNontrivialAnomalySector : System → Symmetry → Prop
  candidateSubgroupPreservesQuantumMeasure :
    System → Symmetry → Nat → Prop
  largerSubgroupsObstructedByAnomalyPhase :
    System → Symmetry → Nat → Prop
  residualSubgroupOrder : System → Symmetry → Nat
  exactFiniteQuantumSymmetry : System → Symmetry → Nat → Prop

/--
Proof-free constraint selecting one exact anomaly-restriction model. It stores
no route applicability, calculation result, bridge, or established endpoint.
-/
structure AnomalyRestrictedSymmetryConstraint
    (System : Type uSystem) (Symmetry : Type uSymmetry) where
  model :
    AnomalyRestrictedSymmetryCalculationModel System Symmetry

/--
The selected model constraint together with one typed paper-local derivation.
The proposition-valued source relation stores no proof and keeps distinct
anomaly-phase arguments from collapsing into one anonymous calculation.
-/
structure AnomalyRestrictedSymmetryDerivationConstraint
    (System : Type uSystem) (Symmetry : Type uSymmetry)
    (Derivation : Type uDerivation) where
  restrictedSymmetryConstraint :
    AnomalyRestrictedSymmetryConstraint System Symmetry
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

/--
The situated system, symmetry, and residual order explained by an
anomaly-restriction route. Its fields are selected physical data, not proofs.
-/
structure AnomalyRestrictedSymmetryPhenomenon
    (System : Type uSystem) (Symmetry : Type uSymmetry) where
  system : System
  symmetry : Symmetry
  order : Nat

/-- The proof-free constraint selected by one calculation model. -/
def AnomalyRestrictedSymmetryCalculationModel.selectedAnomalyRestrictedSymmetryConstraint
    {System : Type uSystem} {Symmetry : Type uSymmetry}
    (model : AnomalyRestrictedSymmetryCalculationModel System Symmetry) :
    AnomalyRestrictedSymmetryConstraint System Symmetry where
  model := model

/-- The selected constraint plus one typed paper-local derivation relation. -/
def AnomalyRestrictedSymmetryCalculationModel.selectedAnomalyRestrictedSymmetryDerivationConstraint
    {System : Type uSystem} {Symmetry : Type uSymmetry}
    (model : AnomalyRestrictedSymmetryCalculationModel System Symmetry)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    AnomalyRestrictedSymmetryDerivationConstraint
      System Symmetry Derivation where
  restrictedSymmetryConstraint :=
    model.selectedAnomalyRestrictedSymmetryConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The proof-free situated phenomenon selected by one calculation model. -/
def AnomalyRestrictedSymmetryCalculationModel.selectedAnomalyRestrictedSymmetryPhenomenon
    {System : Type uSystem} {Symmetry : Type uSymmetry}
    (model : AnomalyRestrictedSymmetryCalculationModel System Symmetry) :
    AnomalyRestrictedSymmetryPhenomenon System Symmetry where
  system := model.system
  symmetry := model.symmetry
  order := model.order

/-- The containing theory is distinct from the anomaly-reduction model. -/
structure AnomalyRestrictedSymmetryTheory
    (Theory : Type uTheory) (System : Type uSystem)
    (Symmetry : Type uSymmetry) where
  theory : Theory
  calculation :
    AnomalyRestrictedSymmetryCalculationModel System Symmetry

/-- The represented world is distinct from model and theory. -/
structure AnomalyRestrictedSymmetryWorld
    (World : Type uWorld) (System : Type uSystem)
    (Symmetry : Type uSymmetry) where
  world : World
  calculation :
    AnomalyRestrictedSymmetryCalculationModel System Symmetry

/--
The shared claims transferred by the Witten and Seiberg-Witten adapters.
The candidate-subgroup phase test and the obstruction of larger candidates
are distinct claims. Condensates, mass deformations, spontaneous breaking,
and vacuum multiplicities are downstream and are not constructors.
-/
inductive AnomalyRestrictedSymmetryClaim where
  | selectedAnomalyRestrictedSymmetrySemantics
  | currentAnomalyRouteApplicable
  | establishedQuantumCurrentAnomaly
  | anomalyCoefficientCalculation
  | selectedNontrivialAnomalySector
  | residualOrderCalculation
  | positiveResidualOrder
  | candidateSubgroupPreservesQuantumMeasure
  | largerSubgroupsObstructedByAnomalyPhase
  | residualSymmetryBridge
  | anomalyReductionRouteApplicable
  | exactFiniteQuantumSymmetry
  | nonvacuousAnomalyRestrictedSymmetry
  | establishedAnomalyRestrictedSymmetry

/--
Paper-local interpretation of an anomaly-reduction model. The embedded
current-anomaly interpretation requires the upstream calculation to transfer
to the same theory and be sound for the same represented world.
-/
structure AnomalyRestrictedSymmetryInterpretation
    (Theory : Type uTheory) (World : Type uWorld)
    (System : Type uSystem) (Symmetry : Type uSymmetry) where
  currentAnomalyInterpretation :
    QuantumCurrentAnomalyInterpretation Theory World System Symmetry
  theoryUsesAnomalyRestrictedSymmetryModel :
    Theory →
      AnomalyRestrictedSymmetryCalculationModel System Symmetry → Prop
  anomalyRestrictedSymmetryModelRepresentsWorld :
    AnomalyRestrictedSymmetryCalculationModel System Symmetry →
      World → Prop
  theoryClaim :
    Theory →
      AnomalyRestrictedSymmetryCalculationModel System Symmetry →
      AnomalyRestrictedSymmetryClaim → Prop
  physicalClaim :
    World →
      AnomalyRestrictedSymmetryCalculationModel System Symmetry →
      AnomalyRestrictedSymmetryClaim → Prop

namespace AnomalyRestrictedSymmetryCalculationModel

variable
  {System : Type uSystem} {Symmetry : Type uSymmetry}
  (model : AnomalyRestrictedSymmetryCalculationModel System Symmetry)

def AnomalyCoefficientCalculation : Prop :=
  model.anomalyCoefficient model.system model.symmetry = model.order

def NontrivialAnomalySectorSelected : Prop :=
  model.selectedNontrivialAnomalySector model.system model.symmetry

def ResidualOrderCalculation : Prop :=
  model.residualSubgroupOrder model.system model.symmetry = model.order

def CandidateSubgroupMeasureInvariant : Prop :=
  model.candidateSubgroupPreservesQuantumMeasure
    model.system model.symmetry model.order

def LargerSubgroupsPhaseObstructed : Prop :=
  model.largerSubgroupsObstructedByAnomalyPhase
    model.system model.symmetry model.order

/--
Direct content of one completed anomaly-restriction calculation. The nested
current-anomaly model must concern the same selected system and symmetry,
and its current-level result must be nonvacuous. The coefficient, sector,
order, positivity, both phase tests, and exact finite-law output then hold
together directly on one proof-free model, without using context equality or
counting an implication-valued residual bridge by itself.
-/
def NonvacuousAnomalyRestrictedSymmetryAt : Prop :=
  model.currentAnomaly.system = model.system ∧
    model.currentAnomaly.symmetry = model.symmetry ∧
      model.currentAnomaly.NonvacuousQuantumCurrentAnomalyAt ∧
        model.AnomalyCoefficientCalculation ∧
          model.NontrivialAnomalySectorSelected ∧
            model.ResidualOrderCalculation ∧
              0 < model.order ∧
                model.CandidateSubgroupMeasureInvariant ∧
                  model.LargerSubgroupsPhaseObstructed ∧
                    model.exactFiniteQuantumSymmetry
                      model.system model.symmetry model.order

end AnomalyRestrictedSymmetryCalculationModel

def anomalyRestrictedSymmetryTheoryAt
    {Theory : Type uTheory} {System : Type uSystem}
    {Symmetry : Type uSymmetry}
    (theory : Theory)
    (calculation :
      AnomalyRestrictedSymmetryCalculationModel System Symmetry) :
    AnomalyRestrictedSymmetryTheory Theory System Symmetry :=
  ⟨theory, calculation⟩

def anomalyRestrictedSymmetryWorldAt
    {World : Type uWorld} {System : Type uSystem}
    {Symmetry : Type uSymmetry}
    (world : World)
    (calculation :
      AnomalyRestrictedSymmetryCalculationModel System Symmetry) :
    AnomalyRestrictedSymmetryWorld World System Symmetry :=
  ⟨world, calculation⟩

namespace AnomalyRestrictedSymmetryContext

variable
  {System : Type uSystem} {Symmetry : Type uSymmetry}
  (context :
    AnomalyRestrictedSymmetryContext System Symmetry)

def currentAnomalyModelAt
    (system : System) (symmetry : Symmetry) :
    QuantumCurrentAnomalyCalculationModel System Symmetry :=
  context.currentAnomaly.modelAt system symmetry

/-- The complete context-induced model at the three selected indices. -/
def modelAt
    (system : System) (symmetry : Symmetry) (order : Nat) :
    AnomalyRestrictedSymmetryCalculationModel System Symmetry :=
  {
    system := system
    symmetry := symmetry
    order := order
    currentAnomaly := context.currentAnomalyModelAt system symmetry
    anomalyCoefficient := context.anomalyCoefficient
    selectedNontrivialAnomalySector :=
      context.selectedNontrivialAnomalySector
    candidateSubgroupPreservesQuantumMeasure :=
      context.candidateSubgroupPreservesQuantumMeasure
    largerSubgroupsObstructedByAnomalyPhase :=
      context.largerSubgroupsObstructedByAnomalyPhase
    residualSubgroupOrder := context.residualSubgroupOrder
    exactFiniteQuantumSymmetry := context.exactFiniteQuantumSymmetry
  }

/--
The unique anomaly-restriction model fixed by the upstream context's selected
system and current, this context's selected order, the exact upstream current
model, and all six downstream relation families.
-/
def selectedModel :
    AnomalyRestrictedSymmetryCalculationModel System Symmetry :=
  context.modelAt context.currentAnomaly.selectedSystem
    context.currentAnomaly.selectedSymmetry context.selectedOrder

/--
Exact selected semantics is equality with the context-owned model, not a model
reconstructed from a candidate's own three indices.
-/
def SelectedAnomalyRestrictedSymmetrySemanticsAt
    (model : AnomalyRestrictedSymmetryCalculationModel System Symmetry) : Prop :=
  model = context.selectedModel

/--
The selected paper system has a complete applicable current-anomaly route.
-/
def AnomalyReductionSetupAt
    (model : AnomalyRestrictedSymmetryCalculationModel System Symmetry) : Prop :=
  context.currentAnomaly.CurrentAnomalyRouteApplicableAt
    model.currentAnomaly

/--
The paper-local anomaly coefficient equals the proposed surviving subgroup
order. This is the repeated relation in the two active clients: `2N` in
Witten's `SU(N)` theory and `4 N_c - 2 N_f = 8` in pure `N = 2`, `SU(2)`.
-/
def AnomalyCoefficientCalculationAt
    (_context : AnomalyRestrictedSymmetryContext System Symmetry)
    (model : AnomalyRestrictedSymmetryCalculationModel System Symmetry) : Prop :=
  model.AnomalyCoefficientCalculation

/--
The paper selects a nontrivial sector in which the anomalous transformation
phase is physically tested. The concrete sector remains paper-local.
-/
def NontrivialAnomalySectorSelectedAt
    (_context : AnomalyRestrictedSymmetryContext System Symmetry)
    (model : AnomalyRestrictedSymmetryCalculationModel System Symmetry) : Prop :=
  model.NontrivialAnomalySectorSelected

/-- The paper-local calculation of the surviving finite subgroup order. -/
def ResidualOrderCalculationAt
    (_context : AnomalyRestrictedSymmetryContext System Symmetry)
    (model : AnomalyRestrictedSymmetryCalculationModel System Symmetry) : Prop :=
  model.ResidualOrderCalculation

/--
The anomaly phase is trivial on the proposed finite subgroup, so those
transformations preserve the quantum measure in the selected anomaly sector.
-/
def CandidateSubgroupMeasureInvariantAt
    (_context : AnomalyRestrictedSymmetryContext System Symmetry)
    (model : AnomalyRestrictedSymmetryCalculationModel System Symmetry) : Prop :=
  model.CandidateSubgroupMeasureInvariant

/--
The phase calculation obstructs every larger candidate subgroup relevant to
the paper, so the proposed anomaly-free subgroup is maximal for this route.
-/
def LargerSubgroupsPhaseObstructedAt
    (_context : AnomalyRestrictedSymmetryContext System Symmetry)
    (model : AnomalyRestrictedSymmetryCalculationModel System Symmetry) : Prop :=
  model.LargerSubgroupsPhaseObstructed

/--
The physical interpretation bridge from the established anomaly, coefficient
and order calculations, selected sector, phase-invariance test, and maximality
test to an exact finite quantum law.
-/
def ResidualSymmetryBridgeAt
    (model : AnomalyRestrictedSymmetryCalculationModel System Symmetry) : Prop :=
  context.currentAnomaly.EstablishedQuantumCurrentAnomalyAt
      model.currentAnomaly →
    model.AnomalyCoefficientCalculation →
      model.NontrivialAnomalySectorSelected →
        model.ResidualOrderCalculation →
          0 < model.order →
            model.CandidateSubgroupMeasureInvariant →
              model.LargerSubgroupsPhaseObstructed →
                model.exactFiniteQuantumSymmetry
                  model.system model.symmetry model.order

/--
Applicability keeps the current-anomaly route, coefficient calculation,
selected nontrivial sector, positive calculated order, both anomaly-phase
tests, and exact-law interpretation bridge separate.
-/
def AnomalyReductionRouteApplicableAt
    (model : AnomalyRestrictedSymmetryCalculationModel System Symmetry) : Prop :=
  context.SelectedAnomalyRestrictedSymmetrySemanticsAt model ∧
    context.AnomalyReductionSetupAt model ∧
      model.AnomalyCoefficientCalculation ∧
        model.NontrivialAnomalySectorSelected ∧
          model.ResidualOrderCalculation ∧
            0 < model.order ∧
              model.CandidateSubgroupMeasureInvariant ∧
                model.LargerSubgroupsPhaseObstructed ∧
                  context.ResidualSymmetryBridgeAt model

/--
The output-led established result keeps exact context selection and the
direct content of the completed anomaly-restriction calculation. The
implication-valued residual-symmetry bridge and both technical routes are
reconstructed from these outputs rather than retained as evidence.
-/
def EstablishedAnomalyRestrictedSymmetryAt
    (model : AnomalyRestrictedSymmetryCalculationModel System Symmetry) : Prop :=
  context.SelectedAnomalyRestrictedSymmetrySemanticsAt model ∧
    model.NonvacuousAnomalyRestrictedSymmetryAt

/--
Ordinary structural explanation treats the raw anomaly-reduction route as the
necessitating constraint for the selected finite-symmetry phenomenon.
-/
def toStructuralExplanationContext
    (model : AnomalyRestrictedSymmetryCalculationModel System Symmetry) :
    StructuralExplanationContext
      (AnomalyRestrictedSymmetryCalculationModel System Symmetry)
      (AnomalyRestrictedSymmetryConstraint System Symmetry)
      (AnomalyRestrictedSymmetryPhenomenon System Symmetry)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint = model.selectedAnomalyRestrictedSymmetryConstraint ∧
        scope = () ∧
          context.AnomalyReductionRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon = model.selectedAnomalyRestrictedSymmetryPhenomenon ∧
        scope = () ∧
          candidate.NonvacuousAnomalyRestrictedSymmetryAt

/-- Ordinary structural explanation of one selected anomaly restriction. -/
def DirectStructuralAnomalyRestrictedSymmetryExplanationAt
    (model : AnomalyRestrictedSymmetryCalculationModel System Symmetry) :
    Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedAnomalyRestrictedSymmetryPhenomenon ()

/--
Source-sensitive explanation additionally requires one realized typed
paper-local derivation while retaining the same ordinary technical route.
-/
def toSourceSensitiveStructuralExplanationContext
    (model : AnomalyRestrictedSymmetryCalculationModel System Symmetry)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (AnomalyRestrictedSymmetryCalculationModel System Symmetry)
      (AnomalyRestrictedSymmetryDerivationConstraint
        System Symmetry Derivation)
      (AnomalyRestrictedSymmetryPhenomenon System Symmetry)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint =
          model.selectedAnomalyRestrictedSymmetryDerivationConstraint
            sourceDerivation derivationObtains ∧
        scope = () ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedAnomalyRestrictedSymmetryConstraint scope
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/--
Source-sensitive structural explanation of one selected anomaly restriction.
The source relation is independent of the completed finite-symmetry endpoint.
-/
def DirectSourceStructuralAnomalyRestrictedSymmetryExplanationAt
    (model : AnomalyRestrictedSymmetryCalculationModel System Symmetry)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains
    model model.selectedAnomalyRestrictedSymmetryPhenomenon ()

theorem established_anomaly_restriction_iff_selected_and_nonvacuous
    {model : AnomalyRestrictedSymmetryCalculationModel System Symmetry} :
    context.EstablishedAnomalyRestrictedSymmetryAt model ↔
      context.SelectedAnomalyRestrictedSymmetrySemanticsAt model ∧
        model.NonvacuousAnomalyRestrictedSymmetryAt :=
  Iff.rfl

def AnomalyRestrictedSymmetryClaimHoldsAt
    (calculation :
      AnomalyRestrictedSymmetryCalculationModel System Symmetry)
    (claim : AnomalyRestrictedSymmetryClaim) : Prop :=
  match claim with
  | .selectedAnomalyRestrictedSymmetrySemantics =>
      context.SelectedAnomalyRestrictedSymmetrySemanticsAt calculation
  | .currentAnomalyRouteApplicable =>
      context.currentAnomaly.CurrentAnomalyRouteApplicableAt
        calculation.currentAnomaly
  | .establishedQuantumCurrentAnomaly =>
      context.currentAnomaly.EstablishedQuantumCurrentAnomalyAt
        calculation.currentAnomaly
  | .anomalyCoefficientCalculation =>
      calculation.AnomalyCoefficientCalculation
  | .selectedNontrivialAnomalySector =>
      calculation.NontrivialAnomalySectorSelected
  | .residualOrderCalculation =>
      calculation.ResidualOrderCalculation
  | .positiveResidualOrder =>
      0 < calculation.order
  | .candidateSubgroupPreservesQuantumMeasure =>
      calculation.CandidateSubgroupMeasureInvariant
  | .largerSubgroupsObstructedByAnomalyPhase =>
      calculation.LargerSubgroupsPhaseObstructed
  | .residualSymmetryBridge =>
      context.ResidualSymmetryBridgeAt calculation
  | .anomalyReductionRouteApplicable =>
      context.AnomalyReductionRouteApplicableAt calculation
  | .exactFiniteQuantumSymmetry =>
      calculation.exactFiniteQuantumSymmetry
        calculation.system calculation.symmetry calculation.order
  | .nonvacuousAnomalyRestrictedSymmetry =>
      calculation.NonvacuousAnomalyRestrictedSymmetryAt
  | .establishedAnomalyRestrictedSymmetry =>
      context.EstablishedAnomalyRestrictedSymmetryAt calculation

def CurrentAnomalyTheoryTransferAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      AnomalyRestrictedSymmetryInterpretation
        Theory World System Symmetry)
    (theory : Theory)
    (model : AnomalyRestrictedSymmetryCalculationModel System Symmetry) : Prop :=
  context.currentAnomaly.toTheoryModelContext
    interpretation.currentAnomalyInterpretation
      |>.ModelConclusionsTransferToTheory
        model.currentAnomaly
        (quantumCurrentAnomalyTheoryAt theory model.currentAnomaly)
        ()

def CurrentAnomalyWorldSoundnessAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      AnomalyRestrictedSymmetryInterpretation
        Theory World System Symmetry)
    (world : World)
    (model : AnomalyRestrictedSymmetryCalculationModel System Symmetry) : Prop :=
  context.currentAnomaly.toTheoryModelContext
    interpretation.currentAnomalyInterpretation
      |>.ModelConclusionsAreWorldSound
        model.currentAnomaly
        (quantumCurrentAnomalyWorldAt world model.currentAnomaly)
        ()

def toTheoryModelContext
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      AnomalyRestrictedSymmetryInterpretation
        Theory World System Symmetry) :
    TheoryModelContext
      (AnomalyRestrictedSymmetryWorld World System Symmetry)
      (AnomalyRestrictedSymmetryTheory Theory System Symmetry)
      (AnomalyRestrictedSymmetryCalculationModel System Symmetry)
      AnomalyRestrictedSymmetryClaim
      Unit where
  modelOf calculation theory :=
    theory.calculation = calculation ∧
      context.SelectedAnomalyRestrictedSymmetrySemanticsAt calculation ∧
        context.CurrentAnomalyTheoryTransferAt
            interpretation theory.theory calculation ∧
          interpretation.theoryUsesAnomalyRestrictedSymmetryModel
            theory.theory calculation
  represents calculation world _scope :=
    world.calculation = calculation ∧
      context.SelectedAnomalyRestrictedSymmetrySemanticsAt calculation ∧
        context.CurrentAnomalyWorldSoundnessAt
            interpretation world.world calculation ∧
          interpretation.anomalyRestrictedSymmetryModelRepresentsWorld
            calculation world.world
  modelEntails calculation claim _scope :=
    context.SelectedAnomalyRestrictedSymmetrySemanticsAt calculation ∧
      context.AnomalyRestrictedSymmetryClaimHoldsAt calculation claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesAnomalyRestrictedSymmetryModel
        theory.theory theory.calculation ∧
      interpretation.theoryClaim
        theory.theory theory.calculation claim
  trueIn world claim _scope :=
    interpretation.anomalyRestrictedSymmetryModelRepresentsWorld
        world.calculation world.world ∧
      interpretation.physicalClaim
        world.world world.calculation claim

def TheoryModelGroundingAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      AnomalyRestrictedSymmetryInterpretation
        Theory World System Symmetry)
    (theory : Theory) (world : World)
    (model : AnomalyRestrictedSymmetryCalculationModel System Symmetry) : Prop :=
  (context.toTheoryModelContext interpretation
    |>.ModelConclusionsTransferToTheory
      model
      (anomalyRestrictedSymmetryTheoryAt theory model)
      ()) ∧
    (context.toTheoryModelContext interpretation
    |>.ModelConclusionsAreWorldSound
      model
      (anomalyRestrictedSymmetryWorldAt world model)
      ())

def TheoryModelGroundedAnomalyRestrictedSymmetryAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      AnomalyRestrictedSymmetryInterpretation
        Theory World System Symmetry)
    (theory : Theory) (world : World)
    (model : AnomalyRestrictedSymmetryCalculationModel System Symmetry) : Prop :=
  context.EstablishedAnomalyRestrictedSymmetryAt model ∧
    context.TheoryModelGroundingAt
      interpretation theory world model

theorem setup_calculation_and_bridge_make_anomaly_route_applicable
    {model : AnomalyRestrictedSymmetryCalculationModel System Symmetry}
    (selected :
      context.SelectedAnomalyRestrictedSymmetrySemanticsAt model)
    (setup : context.AnomalyReductionSetupAt model)
    (coefficientCalculation :
      model.AnomalyCoefficientCalculation)
    (sector : model.NontrivialAnomalySectorSelected)
    (orderCalculation : model.ResidualOrderCalculation)
    (positiveOrder : 0 < model.order)
    (measureInvariant : model.CandidateSubgroupMeasureInvariant)
    (largerObstructed : model.LargerSubgroupsPhaseObstructed)
    (bridge : context.ResidualSymmetryBridgeAt model) :
    context.AnomalyReductionRouteApplicableAt model :=
  ⟨selected, setup, coefficientCalculation, sector, orderCalculation,
    positiveOrder, measureInvariant, largerObstructed, bridge⟩

theorem applicable_route_establishes_exact_finite_quantum_symmetry
    {model : AnomalyRestrictedSymmetryCalculationModel System Symmetry}
    (applicable : context.AnomalyReductionRouteApplicableAt model) :
    context.EstablishedAnomalyRestrictedSymmetryAt model := by
  rcases applicable with
    ⟨selected, setup, coefficientCalculation, sector, orderCalculation,
      positiveOrder, measureInvariant, largerObstructed, bridge⟩
  have anomaly :=
    context.currentAnomaly.applicable_route_establishes_quantum_current_anomaly
      setup
  have exactFiniteSymmetry :=
    bridge anomaly coefficientCalculation sector orderCalculation
      positiveOrder measureInvariant largerObstructed
  refine ⟨selected, ?_⟩
  rcases selected with rfl
  exact
    ⟨rfl, rfl,
      context.currentAnomaly
        |>.established_anomaly_exhibits_nonvacuous_quantum_current_anomaly
          anomaly,
      coefficientCalculation, sector, orderCalculation, positiveOrder,
      measureInvariant, largerObstructed, exactFiniteSymmetry⟩

/--
The raw current-anomaly, coefficient, sector, order, and phase route
structurally explains the selected exact finite symmetry without consuming the
output-led endpoint.
-/
theorem
    applicable_route_realizes_structural_anomaly_restricted_symmetry_explanation
    {model : AnomalyRestrictedSymmetryCalculationModel System Symmetry}
    (applicable : context.AnomalyReductionRouteApplicableAt model) :
    context.DirectStructuralAnomalyRestrictedSymmetryExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model)
    model model.selectedAnomalyRestrictedSymmetryConstraint
      model.selectedAnomalyRestrictedSymmetryPhenomenon ()
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with ⟨rfl, _constraint, _scope, candidateRoute⟩
    have established :=
      context.applicable_route_establishes_exact_finite_quantum_symmetry
        candidateRoute
    exact ⟨rfl, rfl, rfl, established.2⟩

/--
A realized typed paper derivation and the raw anomaly-reduction route explain
the selected finite symmetry without consuming the established endpoint or
ordinary explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_anomaly_restricted_symmetry_explanation
    {model : AnomalyRestrictedSymmetryCalculationModel System Symmetry}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable : context.AnomalyReductionRouteApplicableAt model) :
    context.DirectSourceStructuralAnomalyRestrictedSymmetryExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedAnomalyRestrictedSymmetryDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedAnomalyRestrictedSymmetryPhenomenon ()
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, applicable⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceScope, _sourceRealized,
        _sameCandidate, _ordinaryConstraint, _ordinaryScope, candidateRoute⟩
    have established :=
      context.applicable_route_establishes_exact_finite_quantum_symmetry
        candidateRoute
    exact ⟨rfl, rfl, rfl, established.2⟩

/-- Source-sensitive explanation exposes its typed paper derivation. -/
theorem
    source_structural_anomaly_restricted_symmetry_explanation_exposes_derivation
    {model : AnomalyRestrictedSymmetryCalculationModel System Symmetry}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralAnomalyRestrictedSymmetryExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary structural explanation. -/
theorem
    source_structural_anomaly_restricted_symmetry_explanation_entails_ordinary_explanation
    {model : AnomalyRestrictedSymmetryCalculationModel System Symmetry}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralAnomalyRestrictedSymmetryExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralAnomalyRestrictedSymmetryExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context
      |>.applicable_route_realizes_structural_anomaly_restricted_symmetry_explanation
        satisfies.2.2.2.2.2.2.2

/-- Structural explanation entails the selected output-led finite symmetry. -/
theorem
    structural_anomaly_restricted_symmetry_explanation_entails_established_restricted_symmetry
    {model : AnomalyRestrictedSymmetryCalculationModel System Symmetry}
    (explanation :
      context.DirectStructuralAnomalyRestrictedSymmetryExplanationAt model) :
    context.EstablishedAnomalyRestrictedSymmetryAt model := by
  rcases explanation with ⟨_constraint, satisfies, necessitates⟩
  have obtains := necessitates model satisfies
  exact ⟨satisfies.2.2.2.1, obtains.2.2.2⟩

theorem established_anomaly_reduction_exposes_selected_semantics
    {model : AnomalyRestrictedSymmetryCalculationModel System Symmetry}
    (established : context.EstablishedAnomalyRestrictedSymmetryAt model) :
    context.SelectedAnomalyRestrictedSymmetrySemanticsAt model :=
  established.1

theorem established_anomaly_reduction_exposes_current_anomaly
    {model : AnomalyRestrictedSymmetryCalculationModel System Symmetry}
    (established : context.EstablishedAnomalyRestrictedSymmetryAt model) :
    context.currentAnomaly.EstablishedQuantumCurrentAnomalyAt
      model.currentAnomaly := by
  rcases established with ⟨selected, direct⟩
  rcases selected with rfl
  exact
    ⟨⟨rfl, direct.2.2.1.1⟩, direct.2.2.1.2.1,
      direct.2.2.1.2.2.1, direct.2.2.1.2.2.2⟩

theorem established_anomaly_reduction_exposes_complete_setup
    {model : AnomalyRestrictedSymmetryCalculationModel System Symmetry}
    (established : context.EstablishedAnomalyRestrictedSymmetryAt model) :
    context.currentAnomaly.CurrentAnomalyRouteApplicableAt
      model.currentAnomaly :=
  context.currentAnomaly.established_anomaly_reconstructs_complete_route
    (context.established_anomaly_reduction_exposes_current_anomaly established)

theorem established_anomaly_reduction_exposes_residual_bridge
    {model : AnomalyRestrictedSymmetryCalculationModel System Symmetry}
    (established : context.EstablishedAnomalyRestrictedSymmetryAt model) :
  context.ResidualSymmetryBridgeAt model :=
  fun _currentAnomaly _coefficient _sector _order _positive
      _measureInvariant _largerObstructed =>
    established.2.2.2.2.2.2.2.2.2.2

theorem established_anomaly_reduction_exposes_coefficient
    {model : AnomalyRestrictedSymmetryCalculationModel System Symmetry}
    (established : context.EstablishedAnomalyRestrictedSymmetryAt model) :
    model.anomalyCoefficient model.system model.symmetry = model.order :=
  established.2.2.2.2.1

theorem established_anomaly_reduction_exposes_nontrivial_sector
    {model : AnomalyRestrictedSymmetryCalculationModel System Symmetry}
    (established : context.EstablishedAnomalyRestrictedSymmetryAt model) :
    model.NontrivialAnomalySectorSelected :=
  established.2.2.2.2.2.1

theorem established_anomaly_reduction_exposes_measure_invariance
    {model : AnomalyRestrictedSymmetryCalculationModel System Symmetry}
    (established : context.EstablishedAnomalyRestrictedSymmetryAt model) :
    model.CandidateSubgroupMeasureInvariant :=
  established.2.2.2.2.2.2.2.2.1

theorem established_anomaly_reduction_exposes_phase_maximality
    {model : AnomalyRestrictedSymmetryCalculationModel System Symmetry}
    (established : context.EstablishedAnomalyRestrictedSymmetryAt model) :
    model.LargerSubgroupsPhaseObstructed :=
  established.2.2.2.2.2.2.2.2.2.1

theorem established_anomaly_reduction_exposes_current_obstruction
    {model : AnomalyRestrictedSymmetryCalculationModel System Symmetry}
    (established : context.EstablishedAnomalyRestrictedSymmetryAt model) :
    model.currentAnomaly.QuantumCurrentObstruction :=
    context.currentAnomaly.established_anomaly_exposes_quantum_obstruction
      (context.established_anomaly_reduction_exposes_current_anomaly established)

theorem established_anomaly_reduction_exposes_residual_order
    {model : AnomalyRestrictedSymmetryCalculationModel System Symmetry}
    (established : context.EstablishedAnomalyRestrictedSymmetryAt model) :
    model.residualSubgroupOrder model.system model.symmetry = model.order :=
  established.2.2.2.2.2.2.1

theorem established_anomaly_reduction_exposes_exact_finite_symmetry
    {model : AnomalyRestrictedSymmetryCalculationModel System Symmetry}
    (established : context.EstablishedAnomalyRestrictedSymmetryAt model) :
    model.exactFiniteQuantumSymmetry
      model.system model.symmetry model.order :=
  established.2.2.2.2.2.2.2.2.2.2

theorem established_anomaly_reduction_exposes_complete_route
    {model : AnomalyRestrictedSymmetryCalculationModel System Symmetry}
    (established : context.EstablishedAnomalyRestrictedSymmetryAt model) :
    context.AnomalyReductionRouteApplicableAt model :=
  ⟨context.established_anomaly_reduction_exposes_selected_semantics established,
    context.established_anomaly_reduction_exposes_complete_setup established,
    context.established_anomaly_reduction_exposes_coefficient established,
    context.established_anomaly_reduction_exposes_nontrivial_sector established,
    context.established_anomaly_reduction_exposes_residual_order established,
    established.2.2.2.2.2.2.2.1,
    context.established_anomaly_reduction_exposes_measure_invariance established,
    context.established_anomaly_reduction_exposes_phase_maximality established,
    context.established_anomaly_reduction_exposes_residual_bridge established⟩

/--
An established anomaly reduction exhibits its same-system/current ties,
nonvacuous upstream anomaly, exercised coefficient and phase data, and exact
finite-law output directly on the proof-free model.
-/
theorem established_anomaly_reduction_exhibits_nonvacuous_restricted_symmetry
    {model : AnomalyRestrictedSymmetryCalculationModel System Symmetry}
    (established : context.EstablishedAnomalyRestrictedSymmetryAt model) :
    model.NonvacuousAnomalyRestrictedSymmetryAt :=
  established.2

/--
An established anomaly-restriction route realizes every proposition in the
shared coefficient, phase, maximality, and exact-law vocabulary.
-/
theorem established_anomaly_reduction_realizes_every_shared_claim
    {model : AnomalyRestrictedSymmetryCalculationModel System Symmetry}
    (established : context.EstablishedAnomalyRestrictedSymmetryAt model)
    (claim : AnomalyRestrictedSymmetryClaim) :
    context.AnomalyRestrictedSymmetryClaimHoldsAt model claim := by
  cases claim with
  | selectedAnomalyRestrictedSymmetrySemantics => exact established.1
  | currentAnomalyRouteApplicable =>
      exact context.established_anomaly_reduction_exposes_complete_setup established
  | establishedQuantumCurrentAnomaly =>
      exact context.established_anomaly_reduction_exposes_current_anomaly established
  | anomalyCoefficientCalculation => exact established.2.2.2.2.1
  | selectedNontrivialAnomalySector => exact established.2.2.2.2.2.1
  | residualOrderCalculation => exact established.2.2.2.2.2.2.1
  | positiveResidualOrder => exact established.2.2.2.2.2.2.2.1
  | candidateSubgroupPreservesQuantumMeasure =>
      exact established.2.2.2.2.2.2.2.2.1
  | largerSubgroupsObstructedByAnomalyPhase =>
      exact established.2.2.2.2.2.2.2.2.2.1
  | residualSymmetryBridge =>
      exact context.established_anomaly_reduction_exposes_residual_bridge established
  | anomalyReductionRouteApplicable =>
      exact context.established_anomaly_reduction_exposes_complete_route established
  | exactFiniteQuantumSymmetry =>
      exact established.2.2.2.2.2.2.2.2.2.2
  | nonvacuousAnomalyRestrictedSymmetry => exact established.2
  | establishedAnomalyRestrictedSymmetry => exact established

/--
Ground an exact selected anomaly-reduction model from the already grounded
upstream current model and explicit paper-local interpretation bridges. No
current-anomaly route, coefficient, sector, phase test, residual-order result,
or exact finite-law conclusion is used.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      AnomalyRestrictedSymmetryInterpretation
        Theory World System Symmetry)
    (theory : Theory) (world : World)
    (model : AnomalyRestrictedSymmetryCalculationModel System Symmetry)
    (selected :
      context.SelectedAnomalyRestrictedSymmetrySemanticsAt model)
    (currentGrounding :
      context.currentAnomaly.TheoryModelGroundingAt
        interpretation.currentAnomalyInterpretation
        theory world model.currentAnomaly)
    (theoryUses :
      interpretation.theoryUsesAnomalyRestrictedSymmetryModel
        theory model)
    (represents :
      interpretation.anomalyRestrictedSymmetryModelRepresentsWorld
        model world)
    (theoryTransfer :
      ∀ claim,
        context.AnomalyRestrictedSymmetryClaimHoldsAt model claim →
          interpretation.theoryClaim
            theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.AnomalyRestrictedSymmetryClaimHoldsAt model claim →
          interpretation.physicalClaim
            world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  let semantics :=
    context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model
        (anomalyRestrictedSymmetryTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model
        (anomalyRestrictedSymmetryWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selected, currentGrounding.1, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selected, currentGrounding.2, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion.2⟩

theorem established_restricted_symmetry_and_grounding_establish_grounded_symmetry
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      AnomalyRestrictedSymmetryInterpretation
        Theory World System Symmetry}
    {theory : Theory} {world : World}
    {model : AnomalyRestrictedSymmetryCalculationModel System Symmetry}
    (established :
      context.EstablishedAnomalyRestrictedSymmetryAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedAnomalyRestrictedSymmetryAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_restricted_symmetry_exposes_complete_technical_route
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      AnomalyRestrictedSymmetryInterpretation
        Theory World System Symmetry}
    {theory : Theory} {world : World}
    {model : AnomalyRestrictedSymmetryCalculationModel System Symmetry}
    (grounded :
      context.TheoryModelGroundedAnomalyRestrictedSymmetryAt
        interpretation theory world model) :
    context.AnomalyReductionRouteApplicableAt model :=
  context.established_anomaly_reduction_exposes_complete_route grounded.1

theorem grounded_restricted_symmetry_exposes_theory_and_world_bridges
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      AnomalyRestrictedSymmetryInterpretation
        Theory World System Symmetry}
    {theory : Theory} {world : World}
    {model : AnomalyRestrictedSymmetryCalculationModel System Symmetry}
    (grounded :
      context.TheoryModelGroundedAnomalyRestrictedSymmetryAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt
      interpretation theory world model :=
  grounded.2

theorem grounded_restricted_symmetry_exposes_grounded_current_anomaly
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      AnomalyRestrictedSymmetryInterpretation
        Theory World System Symmetry}
    {theory : Theory} {world : World}
    {model : AnomalyRestrictedSymmetryCalculationModel System Symmetry}
    (grounded :
      context.TheoryModelGroundedAnomalyRestrictedSymmetryAt
        interpretation theory world model) :
    context.currentAnomaly.TheoryModelGroundingAt
      interpretation.currentAnomalyInterpretation
      theory world model.currentAnomaly :=
  ⟨grounded.2.1.1.2.2.1, grounded.2.2.1.2.2.1⟩

theorem grounded_restricted_symmetry_exposes_exact_finite_symmetry
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      AnomalyRestrictedSymmetryInterpretation
        Theory World System Symmetry}
    {theory : Theory} {world : World}
    {model : AnomalyRestrictedSymmetryCalculationModel System Symmetry}
    (grounded :
      context.TheoryModelGroundedAnomalyRestrictedSymmetryAt
        interpretation theory world model) :
    model.exactFiniteQuantumSymmetry
      model.system model.symmetry model.order :=
  context.established_anomaly_reduction_exposes_exact_finite_symmetry grounded.1

theorem grounded_restricted_symmetry_transfers_all_claims
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      AnomalyRestrictedSymmetryInterpretation
        Theory World System Symmetry}
    {theory : Theory} {world : World}
    {model : AnomalyRestrictedSymmetryCalculationModel System Symmetry}
    (grounded :
      context.TheoryModelGroundedAnomalyRestrictedSymmetryAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails
          (anomalyRestrictedSymmetryTheoryAt theory model)
          claim ()) ∧
        (context.toTheoryModelContext interpretation
        |>.trueIn
          (anomalyRestrictedSymmetryWorldAt world model)
          claim ()) := by
  intro claim
  have modelConclusion :
      context.toTheoryModelContext interpretation
        |>.modelEntails model claim () :=
    ⟨context.established_anomaly_reduction_exposes_selected_semantics grounded.1,
      context.established_anomaly_reduction_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model
        (anomalyRestrictedSymmetryTheoryAt theory model)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model
        (anomalyRestrictedSymmetryWorldAt world model)
        claim () modelConclusion grounded.2.2⟩

namespace Countermodels

def classicalWithoutQuantumObstruction :
    AnomalyRestrictedSymmetryContext Unit Unit where
  currentAnomaly :=
    { selectedSystem := ()
      selectedSymmetry := ()
      foundation :=
        { classicalCurrentConserved := fun _ => True
          quantumCurrentConserved := fun _ => True
          hasQuantumCurrentAnomaly := fun _ => False }
      selectedPhysicalSystem := fun _ => True
      selectedCurrent := fun _ _ => True
      quantumCurrentCalculation := fun _ _ => True }
  selectedOrder := 4
  anomalyCoefficient := fun _ _ => 4
  selectedNontrivialAnomalySector := fun _ _ => True
  candidateSubgroupPreservesQuantumMeasure := fun _ _ _ => True
  largerSubgroupsObstructedByAnomalyPhase := fun _ _ _ => True
  residualSubgroupOrder := fun _ _ => 4
  exactFiniteQuantumSymmetry := fun _ _ _ => False

def classicalWithoutQuantumObstructionModel :
    AnomalyRestrictedSymmetryCalculationModel Unit Unit :=
  classicalWithoutQuantumObstruction.selectedModel

theorem classical_symmetry_does_not_supply_quantum_obstruction :
    classicalWithoutQuantumObstruction.currentAnomaly.selectedCurrent () () ∧
      classicalWithoutQuantumObstruction.currentAnomaly.foundation.classicalCurrentConserved () ∧
      ¬classicalWithoutQuantumObstruction.AnomalyReductionSetupAt
        classicalWithoutQuantumObstructionModel := by
  refine ⟨trivial, trivial, ?_⟩
  intro setup
  exact setup.2.2.2.1 setup.2.2.1 trivial

def anomalyWithoutOrderCalculation :
    AnomalyRestrictedSymmetryContext Unit Unit where
  currentAnomaly :=
    { selectedSystem := ()
      selectedSymmetry := ()
      foundation :=
        { classicalCurrentConserved := fun _ => True
          quantumCurrentConserved := fun _ => False
          hasQuantumCurrentAnomaly := fun _ => True }
      selectedPhysicalSystem := fun _ => True
      selectedCurrent := fun _ _ => True
      quantumCurrentCalculation := fun _ _ => True }
  selectedOrder := 4
  anomalyCoefficient := fun _ _ => 2
  selectedNontrivialAnomalySector := fun _ _ => True
  candidateSubgroupPreservesQuantumMeasure := fun _ _ _ => True
  largerSubgroupsObstructedByAnomalyPhase := fun _ _ _ => True
  residualSubgroupOrder := fun _ _ => 2
  exactFiniteQuantumSymmetry := fun _ _ order => order = 2

def anomalyWithoutOrderCalculationModel :
    AnomalyRestrictedSymmetryCalculationModel Unit Unit :=
  anomalyWithoutOrderCalculation.selectedModel

theorem identified_anomaly_does_not_fix_a_requested_residual_order :
    anomalyWithoutOrderCalculation.AnomalyReductionSetupAt
        anomalyWithoutOrderCalculationModel ∧
      anomalyWithoutOrderCalculation.currentAnomaly.foundation.hasQuantumCurrentAnomaly () ∧
      ¬anomalyWithoutOrderCalculationModel.ResidualOrderCalculation := by
  exact ⟨⟨rfl, ⟨⟨trivial, trivial, trivial⟩, trivial,
      (fun _ => id), fun _ => trivial⟩⟩,
    trivial, by norm_num
    [AnomalyRestrictedSymmetryCalculationModel.ResidualOrderCalculation,
      anomalyWithoutOrderCalculationModel, selectedModel, modelAt,
      anomalyWithoutOrderCalculation]⟩

def coefficientAndOrderWithoutSelectedSector :
    AnomalyRestrictedSymmetryContext Unit Unit where
  currentAnomaly := anomalyWithoutOrderCalculation.currentAnomaly
  selectedOrder := 4
  anomalyCoefficient := fun _ _ => 4
  selectedNontrivialAnomalySector := fun _ _ => False
  candidateSubgroupPreservesQuantumMeasure := fun _ _ _ => True
  largerSubgroupsObstructedByAnomalyPhase := fun _ _ _ => True
  residualSubgroupOrder := fun _ _ => 4
  exactFiniteQuantumSymmetry := fun _ _ order => order = 4

def coefficientAndOrderWithoutSelectedSectorModel :
    AnomalyRestrictedSymmetryCalculationModel Unit Unit :=
  coefficientAndOrderWithoutSelectedSector.selectedModel

theorem coefficient_and_order_do_not_select_a_nontrivial_anomaly_sector :
    coefficientAndOrderWithoutSelectedSector.AnomalyReductionSetupAt
        coefficientAndOrderWithoutSelectedSectorModel ∧
      coefficientAndOrderWithoutSelectedSectorModel.AnomalyCoefficientCalculation ∧
      coefficientAndOrderWithoutSelectedSectorModel.ResidualOrderCalculation ∧
      ¬coefficientAndOrderWithoutSelectedSectorModel.NontrivialAnomalySectorSelected ∧
      ¬coefficientAndOrderWithoutSelectedSector.AnomalyReductionRouteApplicableAt
        coefficientAndOrderWithoutSelectedSectorModel := by
  refine
    ⟨⟨rfl, ⟨⟨trivial, trivial, trivial⟩, trivial,
        (fun _ => id), fun _ => trivial⟩⟩,
      rfl, rfl, id, ?_⟩
  intro route
  exact route.2.2.2.1

def invariantCandidateWithoutPhaseMaximality :
    AnomalyRestrictedSymmetryContext Unit Unit where
  currentAnomaly := anomalyWithoutOrderCalculation.currentAnomaly
  selectedOrder := 4
  anomalyCoefficient := fun _ _ => 4
  selectedNontrivialAnomalySector := fun _ _ => True
  candidateSubgroupPreservesQuantumMeasure := fun _ _ _ => True
  largerSubgroupsObstructedByAnomalyPhase := fun _ _ _ => False
  residualSubgroupOrder := fun _ _ => 4
  exactFiniteQuantumSymmetry := fun _ _ _ => False

def invariantCandidateWithoutPhaseMaximalityModel :
    AnomalyRestrictedSymmetryCalculationModel Unit Unit :=
  invariantCandidateWithoutPhaseMaximality.selectedModel

theorem candidate_measure_invariance_does_not_exclude_larger_subgroups :
      invariantCandidateWithoutPhaseMaximalityModel.AnomalyCoefficientCalculation ∧
      invariantCandidateWithoutPhaseMaximalityModel.NontrivialAnomalySectorSelected ∧
      invariantCandidateWithoutPhaseMaximalityModel.ResidualOrderCalculation ∧
      invariantCandidateWithoutPhaseMaximalityModel.CandidateSubgroupMeasureInvariant ∧
      ¬invariantCandidateWithoutPhaseMaximalityModel.LargerSubgroupsPhaseObstructed ∧
      ¬invariantCandidateWithoutPhaseMaximality.AnomalyReductionRouteApplicableAt
        invariantCandidateWithoutPhaseMaximalityModel := by
  refine ⟨rfl, trivial, rfl, trivial, id, ?_⟩
  intro route
  exact route.2.2.2.2.2.2.2.1

def orderWithoutExactLawBridge :
    AnomalyRestrictedSymmetryContext Unit Unit where
  currentAnomaly := anomalyWithoutOrderCalculation.currentAnomaly
  selectedOrder := 4
  anomalyCoefficient := fun _ _ => 4
  selectedNontrivialAnomalySector := fun _ _ => True
  candidateSubgroupPreservesQuantumMeasure := fun _ _ _ => True
  largerSubgroupsObstructedByAnomalyPhase := fun _ _ _ => True
  residualSubgroupOrder := fun _ _ => 4
  exactFiniteQuantumSymmetry := fun _ _ _ => False

def orderWithoutExactLawBridgeModel :
    AnomalyRestrictedSymmetryCalculationModel Unit Unit :=
  orderWithoutExactLawBridge.selectedModel

theorem anomaly_and_order_do_not_supply_exact_finite_law :
    orderWithoutExactLawBridge.AnomalyReductionSetupAt
        orderWithoutExactLawBridgeModel ∧
      orderWithoutExactLawBridge.currentAnomaly.foundation.hasQuantumCurrentAnomaly () ∧
      orderWithoutExactLawBridgeModel.AnomalyCoefficientCalculation ∧
      orderWithoutExactLawBridgeModel.NontrivialAnomalySectorSelected ∧
      orderWithoutExactLawBridgeModel.ResidualOrderCalculation ∧
      orderWithoutExactLawBridgeModel.CandidateSubgroupMeasureInvariant ∧
      orderWithoutExactLawBridgeModel.LargerSubgroupsPhaseObstructed ∧
      ¬orderWithoutExactLawBridgeModel.exactFiniteQuantumSymmetry () () 4 ∧
      ¬orderWithoutExactLawBridge.ResidualSymmetryBridgeAt
        orderWithoutExactLawBridgeModel := by
  have establishedAnomaly :
      orderWithoutExactLawBridge.currentAnomaly
        |>.EstablishedQuantumCurrentAnomalyAt
          (orderWithoutExactLawBridge.currentAnomalyModelAt () ()) :=
    ⟨⟨rfl, ⟨trivial, trivial, trivial⟩⟩,
      trivial, ⟨trivial, id⟩, trivial⟩
  refine
    ⟨⟨rfl, ⟨⟨trivial, trivial, trivial⟩, trivial,
        (fun _ => id), fun _ => trivial⟩⟩,
      trivial, rfl, trivial, rfl, trivial, trivial, id, ?_⟩
  intro bridge
  exact bridge establishedAnomaly rfl trivial rfl
    (by norm_num [orderWithoutExactLawBridgeModel, selectedModel, modelAt,
      orderWithoutExactLawBridge])
    trivial trivial

def vacuousResidualBridgeWithoutAnomalySetup :
    AnomalyRestrictedSymmetryContext Unit Unit where
  currentAnomaly :=
    { selectedSystem := ()
      selectedSymmetry := ()
      foundation :=
        { classicalCurrentConserved := fun _ => False
          quantumCurrentConserved := fun _ => True
          hasQuantumCurrentAnomaly := fun _ => False }
      selectedPhysicalSystem := fun _ => False
      selectedCurrent := fun _ _ => False
      quantumCurrentCalculation := fun _ _ => False }
  selectedOrder := 4
  anomalyCoefficient := fun _ _ => 0
  selectedNontrivialAnomalySector := fun _ _ => False
  candidateSubgroupPreservesQuantumMeasure := fun _ _ _ => False
  largerSubgroupsObstructedByAnomalyPhase := fun _ _ _ => False
  residualSubgroupOrder := fun _ _ => 0
  exactFiniteQuantumSymmetry := fun _ _ _ => False

def vacuousResidualBridgeWithoutAnomalySetupModel :
    AnomalyRestrictedSymmetryCalculationModel Unit Unit :=
  vacuousResidualBridgeWithoutAnomalySetup.selectedModel

theorem implication_valued_residual_bridge_without_anomaly_setup_or_order_is_not_applicable :
    vacuousResidualBridgeWithoutAnomalySetup.ResidualSymmetryBridgeAt
        vacuousResidualBridgeWithoutAnomalySetupModel ∧
      ¬vacuousResidualBridgeWithoutAnomalySetup.AnomalyReductionSetupAt
        vacuousResidualBridgeWithoutAnomalySetupModel ∧
      ¬vacuousResidualBridgeWithoutAnomalySetupModel.ResidualOrderCalculation ∧
      ¬vacuousResidualBridgeWithoutAnomalySetup.AnomalyReductionRouteApplicableAt
        vacuousResidualBridgeWithoutAnomalySetupModel ∧
      ¬vacuousResidualBridgeWithoutAnomalySetup.EstablishedAnomalyRestrictedSymmetryAt
        vacuousResidualBridgeWithoutAnomalySetupModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro anomaly _coefficient _sector _order _positive _measure _larger
    exact False.elim anomaly.1.2.1
  · intro setup
    exact setup.2.1.1
  · norm_num [ResidualOrderCalculationAt,
      AnomalyRestrictedSymmetryCalculationModel.ResidualOrderCalculation,
      vacuousResidualBridgeWithoutAnomalySetupModel, selectedModel, modelAt,
      vacuousResidualBridgeWithoutAnomalySetup]
  · intro route
    exact route.2.1.2.1.1
  · intro established
    exact established.2.2.2.1.1.1

theorem implication_valued_residual_bridge_without_anomaly_setup_is_not_nonvacuous :
    ¬(vacuousResidualBridgeWithoutAnomalySetupModel
      |>.NonvacuousAnomalyRestrictedSymmetryAt) := by
  simp [
    AnomalyRestrictedSymmetryCalculationModel.NonvacuousAnomalyRestrictedSymmetryAt,
    QuantumCurrentAnomalyCalculationModel.NonvacuousQuantumCurrentAnomalyAt,
    QuantumCurrentAnomalyCalculationModel.ClassicalCurrentSetup,
    vacuousResidualBridgeWithoutAnomalySetupModel,
    selectedModel, modelAt, currentAnomalyModelAt,
    QuantumCurrentAnomalyContext.modelAt,
    vacuousResidualBridgeWithoutAnomalySetup]

def exactFiniteLawWithoutBrokenPhase :
    AnomalyRestrictedSymmetryContext Unit Unit where
  currentAnomaly := anomalyWithoutOrderCalculation.currentAnomaly
  selectedOrder := 4
  anomalyCoefficient := fun _ _ => 4
  selectedNontrivialAnomalySector := fun _ _ => True
  candidateSubgroupPreservesQuantumMeasure := fun _ _ _ => True
  largerSubgroupsObstructedByAnomalyPhase := fun _ _ _ => True
  residualSubgroupOrder := fun _ _ => 4
  exactFiniteQuantumSymmetry := fun _ _ order => order = 4

def exactFiniteLawWithoutBrokenPhaseModel :
    AnomalyRestrictedSymmetryCalculationModel Unit Unit :=
  exactFiniteLawWithoutBrokenPhase.selectedModel

theorem exact_finite_law_route_is_applicable :
    exactFiniteLawWithoutBrokenPhase.AnomalyReductionRouteApplicableAt
      exactFiniteLawWithoutBrokenPhaseModel := by
  refine
    ⟨rfl, ⟨rfl, ⟨⟨trivial, trivial, trivial⟩, trivial,
        (fun _ => id), fun _ => trivial⟩⟩,
      rfl, trivial, rfl,
      (by norm_num [exactFiniteLawWithoutBrokenPhaseModel, selectedModel,
        modelAt, exactFiniteLawWithoutBrokenPhase]),
      trivial, trivial,
      fun _ _ _ _ _ _ _ => rfl⟩

theorem
    exact_finite_law_route_realizes_structural_anomaly_restricted_symmetry_explanation :
    exactFiniteLawWithoutBrokenPhase
      |>.DirectStructuralAnomalyRestrictedSymmetryExplanationAt
        exactFiniteLawWithoutBrokenPhaseModel :=
  exactFiniteLawWithoutBrokenPhase
    |>.applicable_route_realizes_structural_anomaly_restricted_symmetry_explanation
      exact_finite_law_route_is_applicable

/--
The completed finite symmetry and ordinary explanation do not manufacture
paper provenance when the selected source relation is false.
-/
theorem
    completed_restricted_symmetry_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    exactFiniteLawWithoutBrokenPhase.AnomalyReductionRouteApplicableAt
        exactFiniteLawWithoutBrokenPhaseModel ∧
      exactFiniteLawWithoutBrokenPhase.EstablishedAnomalyRestrictedSymmetryAt
          exactFiniteLawWithoutBrokenPhaseModel ∧
        (exactFiniteLawWithoutBrokenPhase
          |>.DirectStructuralAnomalyRestrictedSymmetryExplanationAt
            exactFiniteLawWithoutBrokenPhaseModel) ∧
          ¬(exactFiniteLawWithoutBrokenPhase
            |>.DirectSourceStructuralAnomalyRestrictedSymmetryExplanationAt
              exactFiniteLawWithoutBrokenPhaseModel ()
                (fun _derivation : Unit => False)) := by
  have established :=
    exactFiniteLawWithoutBrokenPhase
      |>.applicable_route_establishes_exact_finite_quantum_symmetry
        exact_finite_law_route_is_applicable
  refine
    ⟨exact_finite_law_route_is_applicable, established,
      exact_finite_law_route_realizes_structural_anomaly_restricted_symmetry_explanation,
      ?_⟩
  intro sourced
  exact
    exactFiniteLawWithoutBrokenPhase
      |>.source_structural_anomaly_restricted_symmetry_explanation_exposes_derivation
        sourced

def unbrokenFiniteSymmetry :
    BreakingContext Unit Unit Unit Unit where
  continuousSymmetry := fun _ => False
  exactLawSymmetry := fun _ => True
  stateInPhase := fun _ _ => True
  symmetryActs := fun _ _ _ => True
  gaplessMode := fun _ _ _ => False

theorem exact_anomaly_free_subgroup_does_not_imply_spontaneous_breaking :
    exactFiniteLawWithoutBrokenPhaseModel.exactFiniteQuantumSymmetry () () 4 ∧
      unbrokenFiniteSymmetry.exactLawSymmetry () ∧
      ¬unbrokenFiniteSymmetry.SpontaneouslyBrokenIn () () := by
  refine ⟨rfl, trivial, ?_⟩
  intro broken
  exact broken.1

inductive TestTheory where
  | selected

inductive TestWorld where
  | selected

def allCurrentAnomalyClaimsTrue :
    QuantumCurrentAnomalyInterpretation
      TestTheory TestWorld Unit Unit where
  theoryUsesQuantumCurrentAnomalyModel := fun _ _ => True
  quantumCurrentAnomalyModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def theoryRejectsEstablishedRestrictedSymmetry :
    AnomalyRestrictedSymmetryInterpretation
      TestTheory TestWorld Unit Unit where
  currentAnomalyInterpretation := allCurrentAnomalyClaimsTrue
  theoryUsesAnomalyRestrictedSymmetryModel := fun _ _ => True
  anomalyRestrictedSymmetryModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    claim ≠ .establishedAnomalyRestrictedSymmetry
  physicalClaim := fun _ _ _ => True

theorem established_restricted_symmetry_does_not_supply_theory_model_grounding :
    exactFiniteLawWithoutBrokenPhase.EstablishedAnomalyRestrictedSymmetryAt
        exactFiniteLawWithoutBrokenPhaseModel ∧
      ¬exactFiniteLawWithoutBrokenPhase.TheoryModelGroundingAt
        theoryRejectsEstablishedRestrictedSymmetry
        .selected .selected exactFiniteLawWithoutBrokenPhaseModel := by
  have established :
      exactFiniteLawWithoutBrokenPhase.EstablishedAnomalyRestrictedSymmetryAt
        exactFiniteLawWithoutBrokenPhaseModel :=
    exactFiniteLawWithoutBrokenPhase
      |>.applicable_route_establishes_exact_finite_quantum_symmetry
        ⟨rfl, ⟨rfl, ⟨⟨trivial, trivial, trivial⟩, trivial,
            (fun _ => id), fun _ => trivial⟩⟩,
          rfl, trivial, rfl,
          (by norm_num [exactFiniteLawWithoutBrokenPhaseModel, selectedModel,
            modelAt, exactFiniteLawWithoutBrokenPhase]),
          trivial, trivial,
          fun _ _ _ _ _ _ _ => rfl⟩
  refine ⟨established, ?_⟩
  intro grounding
  have transferred :=
    grounding.1.2
      AnomalyRestrictedSymmetryClaim.establishedAnomalyRestrictedSymmetry
      ⟨established.1, established⟩
  exact transferred.2 rfl

def allRestrictedSymmetryClaimsTrue :
    AnomalyRestrictedSymmetryInterpretation
      TestTheory TestWorld Unit Unit where
  currentAnomalyInterpretation := allCurrentAnomalyClaimsTrue
  theoryUsesAnomalyRestrictedSymmetryModel := fun _ _ => True
  anomalyRestrictedSymmetryModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def groundedCurrentModelWithoutQuantumObstruction :
    classicalWithoutQuantumObstruction.currentAnomaly.TheoryModelGroundingAt
      allCurrentAnomalyClaimsTrue .selected .selected
      classicalWithoutQuantumObstructionModel.currentAnomaly := by
  apply
    classicalWithoutQuantumObstruction.currentAnomaly
      |>.theory_model_inputs_establish_grounding
        allCurrentAnomalyClaimsTrue .selected .selected
        classicalWithoutQuantumObstructionModel.currentAnomaly
  · exact ⟨rfl, ⟨trivial, trivial, trivial⟩⟩
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

def groundedResidualOrderModelWithoutAnomalyReduction :
    classicalWithoutQuantumObstruction.TheoryModelGroundingAt
      allRestrictedSymmetryClaimsTrue
      .selected .selected classicalWithoutQuantumObstructionModel := by
  apply
    classicalWithoutQuantumObstruction
      |>.theory_model_inputs_establish_grounding
        allRestrictedSymmetryClaimsTrue
        .selected .selected classicalWithoutQuantumObstructionModel
        rfl
        groundedCurrentModelWithoutQuantumObstruction
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_anomaly_reduction_route :
    classicalWithoutQuantumObstruction.TheoryModelGroundingAt
        allRestrictedSymmetryClaimsTrue
        .selected .selected classicalWithoutQuantumObstructionModel ∧
      ¬classicalWithoutQuantumObstruction.AnomalyReductionRouteApplicableAt
        classicalWithoutQuantumObstructionModel := by
  refine ⟨groundedResidualOrderModelWithoutAnomalyReduction, ?_⟩
  intro route
  exact
    classical_symmetry_does_not_supply_quantum_obstruction.2.2
      route.2.1

theorem theory_and_world_restricted_symmetry_claims_do_not_reconstruct_route :
    let calculation :=
      vacuousResidualBridgeWithoutAnomalySetupModel
    let semantic :=
      vacuousResidualBridgeWithoutAnomalySetup.toTheoryModelContext
        allRestrictedSymmetryClaimsTrue
    semantic.theoryEntails
        (anomalyRestrictedSymmetryTheoryAt
          TestTheory.selected calculation)
        .establishedAnomalyRestrictedSymmetry () ∧
      semantic.trueIn
          (anomalyRestrictedSymmetryWorldAt
            TestWorld.selected calculation)
          .establishedAnomalyRestrictedSymmetry () ∧
        ¬vacuousResidualBridgeWithoutAnomalySetup.EstablishedAnomalyRestrictedSymmetryAt
          calculation := by
  dsimp
  exact
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩,
      implication_valued_residual_bridge_without_anomaly_setup_or_order_is_not_applicable.2.2.2.2⟩

/-- Finite context auditing every component retained by exact equality. -/
def selectedSemanticsContext :
    AnomalyRestrictedSymmetryContext Bool Bool where
  currentAnomaly :=
    QuantumCurrentAnomalyContext.Countermodels.selectedSemanticsContext
  selectedOrder := 2
  anomalyCoefficient := fun _ _ => 0
  selectedNontrivialAnomalySector := fun _ _ => False
  candidateSubgroupPreservesQuantumMeasure := fun _ _ _ => False
  largerSubgroupsObstructedByAnomalyPhase := fun _ _ _ => False
  residualSubgroupOrder := fun _ _ => 0
  exactFiniteQuantumSymmetry := fun _ _ _ => False

def selectedSemanticsModel :
    AnomalyRestrictedSymmetryCalculationModel Bool Bool :=
  selectedSemanticsContext.selectedModel

def changedSystemModel :
    AnomalyRestrictedSymmetryCalculationModel Bool Bool :=
  { selectedSemanticsModel with system := true }

def changedSymmetryModel :
    AnomalyRestrictedSymmetryCalculationModel Bool Bool :=
  { selectedSemanticsModel with symmetry := true }

def changedOrderModel :
    AnomalyRestrictedSymmetryCalculationModel Bool Bool :=
  { selectedSemanticsModel with order := 3 }

def changedCurrentAnomalyModel :
    AnomalyRestrictedSymmetryCalculationModel Bool Bool :=
  { selectedSemanticsModel with
      currentAnomaly :=
        { selectedSemanticsModel.currentAnomaly with
          selectedPhysicalSystem := fun _ => True } }

def changedAnomalyCoefficientModel :
    AnomalyRestrictedSymmetryCalculationModel Bool Bool :=
  { selectedSemanticsModel with anomalyCoefficient := fun _ _ => 1 }

def changedNontrivialSectorModel :
    AnomalyRestrictedSymmetryCalculationModel Bool Bool :=
  { selectedSemanticsModel with
      selectedNontrivialAnomalySector := fun _ _ => True }

def changedMeasureInvarianceModel :
    AnomalyRestrictedSymmetryCalculationModel Bool Bool :=
  { selectedSemanticsModel with
      candidateSubgroupPreservesQuantumMeasure := fun _ _ _ => True }

def changedPhaseObstructionModel :
    AnomalyRestrictedSymmetryCalculationModel Bool Bool :=
  { selectedSemanticsModel with
      largerSubgroupsObstructedByAnomalyPhase := fun _ _ _ => True }

def changedResidualOrderModel :
    AnomalyRestrictedSymmetryCalculationModel Bool Bool :=
  { selectedSemanticsModel with residualSubgroupOrder := fun _ _ => 1 }

def changedExactFiniteSymmetryModel :
    AnomalyRestrictedSymmetryCalculationModel Bool Bool :=
  { selectedSemanticsModel with
      exactFiniteQuantumSymmetry := fun _ _ _ => True }

theorem all_three_selected_anomaly_reduction_indices_are_observable :
    selectedSemanticsContext.SelectedAnomalyRestrictedSymmetrySemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedAnomalyRestrictedSymmetrySemanticsAt
        changedSystemModel) ∧
      (¬selectedSemanticsContext.SelectedAnomalyRestrictedSymmetrySemanticsAt
        changedSymmetryModel) ∧
      ¬selectedSemanticsContext.SelectedAnomalyRestrictedSymmetrySemanticsAt
        changedOrderModel := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro equal
    have changed := congrArg (fun model => model.system) equal
    simp [changedSystemModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt,
      QuantumCurrentAnomalyContext.Countermodels.selectedSemanticsContext]
      at changed
  · intro equal
    have changed := congrArg (fun model => model.symmetry) equal
    simp [changedSymmetryModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt,
      QuantumCurrentAnomalyContext.Countermodels.selectedSemanticsContext]
      at changed
  · intro equal
    have changed := congrArg (fun model => model.order) equal
    norm_num [changedOrderModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed

theorem all_seven_anomaly_reduction_relation_families_are_observable :
    (¬selectedSemanticsContext.SelectedAnomalyRestrictedSymmetrySemanticsAt
        changedCurrentAnomalyModel) ∧
      (¬selectedSemanticsContext.SelectedAnomalyRestrictedSymmetrySemanticsAt
        changedAnomalyCoefficientModel) ∧
      (¬selectedSemanticsContext.SelectedAnomalyRestrictedSymmetrySemanticsAt
        changedNontrivialSectorModel) ∧
      (¬selectedSemanticsContext.SelectedAnomalyRestrictedSymmetrySemanticsAt
        changedMeasureInvarianceModel) ∧
      (¬selectedSemanticsContext.SelectedAnomalyRestrictedSymmetrySemanticsAt
        changedPhaseObstructionModel) ∧
      (¬selectedSemanticsContext.SelectedAnomalyRestrictedSymmetrySemanticsAt
        changedResidualOrderModel) ∧
      ¬selectedSemanticsContext.SelectedAnomalyRestrictedSymmetrySemanticsAt
        changedExactFiniteSymmetryModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed :=
      congrArg
        (fun model => model.currentAnomaly.selectedPhysicalSystem false)
        selected
    simp [changedCurrentAnomalyModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt, currentAnomalyModelAt,
      QuantumCurrentAnomalyContext.modelAt,
      QuantumCurrentAnomalyContext.Countermodels.selectedSemanticsContext]
      at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.anomalyCoefficient false false) selected
    norm_num [changedAnomalyCoefficientModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.selectedNontrivialAnomalySector false false)
        selected
    simp [changedNontrivialSectorModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model =>
          model.candidateSubgroupPreservesQuantumMeasure false false 2)
        selected
    simp [changedMeasureInvarianceModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model =>
          model.largerSubgroupsObstructedByAnomalyPhase false false 2)
        selected
    simp [changedPhaseObstructionModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.residualSubgroupOrder false false) selected
    norm_num [changedResidualOrderModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.exactFiniteQuantumSymmetry false false 2)
        selected
    simp [changedExactFiniteSymmetryModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed

theorem selected_anomaly_reduction_indices_and_relations_are_not_semantically_inert :
    (selectedSemanticsContext.SelectedAnomalyRestrictedSymmetrySemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedAnomalyRestrictedSymmetrySemanticsAt
        changedSystemModel) ∧
      (¬selectedSemanticsContext.SelectedAnomalyRestrictedSymmetrySemanticsAt
        changedSymmetryModel) ∧
      ¬selectedSemanticsContext.SelectedAnomalyRestrictedSymmetrySemanticsAt
        changedOrderModel) ∧
    ((¬selectedSemanticsContext.SelectedAnomalyRestrictedSymmetrySemanticsAt
        changedCurrentAnomalyModel) ∧
      (¬selectedSemanticsContext.SelectedAnomalyRestrictedSymmetrySemanticsAt
        changedAnomalyCoefficientModel) ∧
      (¬selectedSemanticsContext.SelectedAnomalyRestrictedSymmetrySemanticsAt
        changedNontrivialSectorModel) ∧
      (¬selectedSemanticsContext.SelectedAnomalyRestrictedSymmetrySemanticsAt
        changedMeasureInvarianceModel) ∧
      (¬selectedSemanticsContext.SelectedAnomalyRestrictedSymmetrySemanticsAt
        changedPhaseObstructionModel) ∧
      (¬selectedSemanticsContext.SelectedAnomalyRestrictedSymmetrySemanticsAt
        changedResidualOrderModel) ∧
      ¬selectedSemanticsContext.SelectedAnomalyRestrictedSymmetrySemanticsAt
        changedExactFiniteSymmetryModel) :=
  ⟨all_three_selected_anomaly_reduction_indices_are_observable,
    all_seven_anomaly_reduction_relation_families_are_observable⟩

/--
A finite route-active model used to audit the direct endpoint rather than
only exact context equality.
-/
def directActivityCurrentModel :
    QuantumCurrentAnomalyCalculationModel Bool Bool where
  system := false
  symmetry := false
  selectedPhysicalSystem := fun system => system = false
  selectedCurrent := fun system symmetry =>
    system = false ∧ symmetry = false
  classicalCurrentConserved := fun symmetry => symmetry = false
  quantumCurrentConserved := fun _ => False
  quantumCurrentCalculation := fun system symmetry =>
    system = false ∧ symmetry = false
  hasQuantumCurrentAnomaly := fun symmetry => symmetry = false

def directActivityModel :
    AnomalyRestrictedSymmetryCalculationModel Bool Bool where
  system := false
  symmetry := false
  order := 2
  currentAnomaly := directActivityCurrentModel
  anomalyCoefficient := fun system symmetry =>
    if system = false ∧ symmetry = false then 2 else 0
  selectedNontrivialAnomalySector := fun system symmetry =>
    system = false ∧ symmetry = false
  candidateSubgroupPreservesQuantumMeasure := fun system symmetry order =>
    system = false ∧ symmetry = false ∧ order = 2
  largerSubgroupsObstructedByAnomalyPhase := fun system symmetry order =>
    system = false ∧ symmetry = false ∧ order = 2
  residualSubgroupOrder := fun system symmetry =>
    if system = false ∧ symmetry = false then 2 else 0
  exactFiniteQuantumSymmetry := fun system symmetry order =>
    system = false ∧ symmetry = false ∧ order = 2

def changedDirectSystemModel :
    AnomalyRestrictedSymmetryCalculationModel Bool Bool :=
  { directActivityModel with system := true }

def changedDirectSymmetryModel :
    AnomalyRestrictedSymmetryCalculationModel Bool Bool :=
  { directActivityModel with symmetry := true }

def changedDirectOrderModel :
    AnomalyRestrictedSymmetryCalculationModel Bool Bool :=
  { directActivityModel with order := 3 }

def changedDirectCurrentAnomalyModel :
    AnomalyRestrictedSymmetryCalculationModel Bool Bool :=
  { directActivityModel with
      currentAnomaly :=
        { directActivityCurrentModel with
          quantumCurrentCalculation := fun _ _ => False } }

def changedDirectAnomalyCoefficientModel :
    AnomalyRestrictedSymmetryCalculationModel Bool Bool :=
  { directActivityModel with anomalyCoefficient := fun _ _ => 1 }

def changedDirectNontrivialSectorModel :
    AnomalyRestrictedSymmetryCalculationModel Bool Bool :=
  { directActivityModel with
      selectedNontrivialAnomalySector := fun _ _ => False }

def changedDirectMeasureInvarianceModel :
    AnomalyRestrictedSymmetryCalculationModel Bool Bool :=
  { directActivityModel with
      candidateSubgroupPreservesQuantumMeasure := fun _ _ _ => False }

def changedDirectPhaseObstructionModel :
    AnomalyRestrictedSymmetryCalculationModel Bool Bool :=
  { directActivityModel with
      largerSubgroupsObstructedByAnomalyPhase := fun _ _ _ => False }

def changedDirectResidualOrderModel :
    AnomalyRestrictedSymmetryCalculationModel Bool Bool :=
  { directActivityModel with residualSubgroupOrder := fun _ _ => 1 }

def changedDirectExactFiniteSymmetryModel :
    AnomalyRestrictedSymmetryCalculationModel Bool Bool :=
  { directActivityModel with
      exactFiniteQuantumSymmetry := fun _ _ _ => False }

theorem direct_activity_model_exhibits_nonvacuous_restricted_symmetry :
    directActivityModel.NonvacuousAnomalyRestrictedSymmetryAt := by
  simp [
    AnomalyRestrictedSymmetryCalculationModel.NonvacuousAnomalyRestrictedSymmetryAt,
    QuantumCurrentAnomalyCalculationModel.NonvacuousQuantumCurrentAnomalyAt,
    QuantumCurrentAnomalyCalculationModel.ClassicalCurrentSetup,
    QuantumCurrentAnomalyCalculationModel.QuantumCurrentObstruction,
    AnomalyRestrictedSymmetryCalculationModel.AnomalyCoefficientCalculation,
    AnomalyRestrictedSymmetryCalculationModel.NontrivialAnomalySectorSelected,
    AnomalyRestrictedSymmetryCalculationModel.ResidualOrderCalculation,
    AnomalyRestrictedSymmetryCalculationModel.CandidateSubgroupMeasureInvariant,
    AnomalyRestrictedSymmetryCalculationModel.LargerSubgroupsPhaseObstructed,
    directActivityModel, directActivityCurrentModel]

/--
Direct anomaly-restriction outputs do not establish a result in a context
whose exact selected model is different. This separates physical completion
of one calculation from applicability to an arbitrary paper selection.
-/
theorem direct_outputs_without_context_selection_do_not_establish_restricted_symmetry :
    directActivityModel.NonvacuousAnomalyRestrictedSymmetryAt ∧
      (¬selectedSemanticsContext.SelectedAnomalyRestrictedSymmetrySemanticsAt
        directActivityModel) ∧
        ¬selectedSemanticsContext.EstablishedAnomalyRestrictedSymmetryAt
          directActivityModel := by
  have unselected :
      ¬selectedSemanticsContext.SelectedAnomalyRestrictedSymmetrySemanticsAt
        directActivityModel := by
    intro selected
    have changed :=
      congrArg
        (fun model =>
          model.exactFiniteQuantumSymmetry false false 2)
        selected
    simp [directActivityModel, selectedSemanticsContext, selectedModel,
      modelAt, QuantumCurrentAnomalyContext.Countermodels.selectedSemanticsContext]
      at changed
  exact
    ⟨direct_activity_model_exhibits_nonvacuous_restricted_symmetry,
      unselected, fun established => unselected established.1⟩

theorem all_three_selected_anomaly_reduction_indices_directly_change_nonvacuous_result :
    directActivityModel.NonvacuousAnomalyRestrictedSymmetryAt ∧
      ¬changedDirectSystemModel.NonvacuousAnomalyRestrictedSymmetryAt ∧
        ¬changedDirectSymmetryModel.NonvacuousAnomalyRestrictedSymmetryAt ∧
          ¬changedDirectOrderModel.NonvacuousAnomalyRestrictedSymmetryAt := by
  simp [
    AnomalyRestrictedSymmetryCalculationModel.NonvacuousAnomalyRestrictedSymmetryAt,
    QuantumCurrentAnomalyCalculationModel.NonvacuousQuantumCurrentAnomalyAt,
    QuantumCurrentAnomalyCalculationModel.ClassicalCurrentSetup,
    QuantumCurrentAnomalyCalculationModel.QuantumCurrentObstruction,
    AnomalyRestrictedSymmetryCalculationModel.AnomalyCoefficientCalculation,
    AnomalyRestrictedSymmetryCalculationModel.NontrivialAnomalySectorSelected,
    AnomalyRestrictedSymmetryCalculationModel.ResidualOrderCalculation,
    AnomalyRestrictedSymmetryCalculationModel.CandidateSubgroupMeasureInvariant,
    AnomalyRestrictedSymmetryCalculationModel.LargerSubgroupsPhaseObstructed,
    changedDirectSystemModel, changedDirectSymmetryModel,
    changedDirectOrderModel, directActivityModel, directActivityCurrentModel]

theorem all_seven_anomaly_reduction_relation_families_directly_change_nonvacuous_result :
    directActivityModel.NonvacuousAnomalyRestrictedSymmetryAt ∧
      ¬changedDirectCurrentAnomalyModel.NonvacuousAnomalyRestrictedSymmetryAt ∧
        ¬changedDirectAnomalyCoefficientModel.NonvacuousAnomalyRestrictedSymmetryAt ∧
          ¬changedDirectNontrivialSectorModel.NonvacuousAnomalyRestrictedSymmetryAt ∧
            ¬changedDirectMeasureInvarianceModel.NonvacuousAnomalyRestrictedSymmetryAt ∧
              ¬changedDirectPhaseObstructionModel.NonvacuousAnomalyRestrictedSymmetryAt ∧
                ¬changedDirectResidualOrderModel.NonvacuousAnomalyRestrictedSymmetryAt ∧
                  ¬changedDirectExactFiniteSymmetryModel.NonvacuousAnomalyRestrictedSymmetryAt := by
  simp [
    AnomalyRestrictedSymmetryCalculationModel.NonvacuousAnomalyRestrictedSymmetryAt,
    QuantumCurrentAnomalyCalculationModel.NonvacuousQuantumCurrentAnomalyAt,
    QuantumCurrentAnomalyCalculationModel.ClassicalCurrentSetup,
    QuantumCurrentAnomalyCalculationModel.QuantumCurrentObstruction,
    AnomalyRestrictedSymmetryCalculationModel.AnomalyCoefficientCalculation,
    AnomalyRestrictedSymmetryCalculationModel.NontrivialAnomalySectorSelected,
    AnomalyRestrictedSymmetryCalculationModel.ResidualOrderCalculation,
    AnomalyRestrictedSymmetryCalculationModel.CandidateSubgroupMeasureInvariant,
    AnomalyRestrictedSymmetryCalculationModel.LargerSubgroupsPhaseObstructed,
    changedDirectCurrentAnomalyModel,
    changedDirectAnomalyCoefficientModel,
    changedDirectNontrivialSectorModel,
    changedDirectMeasureInvarianceModel,
    changedDirectPhaseObstructionModel,
    changedDirectResidualOrderModel,
    changedDirectExactFiniteSymmetryModel,
    directActivityModel, directActivityCurrentModel]

inductive PhysicalAnomalyRestrictionSource where
  | witten1982
  | seibergWitten1994
deriving DecidableEq, Repr

inductive PhysicalAnomalyRestrictionSystem where
  | pureNOneSUN
  | pureNTwoSUTwo
deriving DecidableEq, Repr

structure PhysicalAnomalyRestrictionReadout where
  source : PhysicalAnomalyRestrictionSource
  system : PhysicalAnomalyRestrictionSystem
  colors : Nat
  matterFlavors : Nat
  adjointWeylFields : Nat
  instantonNumber : Nat
  fermionZeroModes : Nat
  anomalyCoefficient : Nat
  survivingSubgroupOrder : Nat
  largerCandidateSubgroupOrder : Nat
  classicalCurrentConserved : Bool
  quantumCurrentConserved : Bool
  candidateMeasureInvariant : Bool
  largerCandidatePhaseObstructed : Bool
  massDeformationApplied : Bool
  condensateEstablished : Bool
  vacuumMultiplicityDerived : Bool

def physicalWitten1982AnomalyRestrictionReadout :
    PhysicalAnomalyRestrictionReadout where
  source := .witten1982
  system := .pureNOneSUN
  colors := 3
  matterFlavors := 0
  adjointWeylFields := 1
  instantonNumber := 1
  fermionZeroModes := 6
  anomalyCoefficient := 6
  survivingSubgroupOrder := 6
  largerCandidateSubgroupOrder := 12
  classicalCurrentConserved := true
  quantumCurrentConserved := false
  candidateMeasureInvariant := true
  largerCandidatePhaseObstructed := true
  massDeformationApplied := false
  condensateEstablished := false
  vacuumMultiplicityDerived := false

def physicalSeibergWitten1994AnomalyRestrictionReadout :
    PhysicalAnomalyRestrictionReadout where
  source := .seibergWitten1994
  system := .pureNTwoSUTwo
  colors := 2
  matterFlavors := 0
  adjointWeylFields := 2
  instantonNumber := 1
  fermionZeroModes := 8
  anomalyCoefficient := 8
  survivingSubgroupOrder := 8
  largerCandidateSubgroupOrder := 16
  classicalCurrentConserved := true
  quantumCurrentConserved := false
  candidateMeasureInvariant := true
  largerCandidatePhaseObstructed := true
  massDeformationApplied := false
  condensateEstablished := false
  vacuumMultiplicityDerived := false

def PhysicalWittenAnomalyRestrictionAt
    (readout : PhysicalAnomalyRestrictionReadout) : Prop :=
  readout.source = .witten1982 ∧
    readout.system = .pureNOneSUN ∧
      readout.adjointWeylFields = 1 ∧
        readout.instantonNumber = 1 ∧
          readout.fermionZeroModes = 2 * readout.colors ∧
            readout.anomalyCoefficient = readout.fermionZeroModes ∧
              readout.survivingSubgroupOrder = 2 * readout.colors ∧
                readout.fermionZeroModes %
                    readout.survivingSubgroupOrder = 0 ∧
                  readout.fermionZeroModes %
                      readout.largerCandidateSubgroupOrder ≠ 0 ∧
                    readout.classicalCurrentConserved = true ∧
                      readout.quantumCurrentConserved = false ∧
                        readout.candidateMeasureInvariant = true ∧
                          readout.largerCandidatePhaseObstructed = true ∧
                            readout.massDeformationApplied = false ∧
                              readout.condensateEstablished = false ∧
                                readout.vacuumMultiplicityDerived = false

def PhysicalSeibergWittenAnomalyRestrictionAt
    (readout : PhysicalAnomalyRestrictionReadout) : Prop :=
  readout.source = .seibergWitten1994 ∧
    readout.system = .pureNTwoSUTwo ∧
      readout.colors = 2 ∧
        readout.matterFlavors = 0 ∧
          readout.adjointWeylFields = 2 ∧
            readout.instantonNumber = 1 ∧
              readout.fermionZeroModes =
                  2 * readout.colors * readout.adjointWeylFields ∧
                readout.anomalyCoefficient =
                    4 * readout.colors - 2 * readout.matterFlavors ∧
                  readout.survivingSubgroupOrder =
                      readout.anomalyCoefficient ∧
                    readout.fermionZeroModes %
                        readout.survivingSubgroupOrder = 0 ∧
                      readout.fermionZeroModes %
                          readout.largerCandidateSubgroupOrder ≠ 0 ∧
                        readout.classicalCurrentConserved = true ∧
                          readout.quantumCurrentConserved = false ∧
                            readout.candidateMeasureInvariant = true ∧
                              readout.largerCandidatePhaseObstructed = true ∧
                                readout.massDeformationApplied = false ∧
                                  readout.vacuumMultiplicityDerived = false

theorem physical_witten_anomaly_restriction_is_nonvacuous :
    PhysicalWittenAnomalyRestrictionAt
      physicalWitten1982AnomalyRestrictionReadout := by
  norm_num [PhysicalWittenAnomalyRestrictionAt,
    physicalWitten1982AnomalyRestrictionReadout]

theorem physical_seiberg_witten_anomaly_restriction_is_nonvacuous :
    PhysicalSeibergWittenAnomalyRestrictionAt
      physicalSeibergWitten1994AnomalyRestrictionReadout := by
  norm_num [PhysicalSeibergWittenAnomalyRestrictionAt,
    physicalSeibergWitten1994AnomalyRestrictionReadout]

def physicalWittenWrongAnomalyFreeOrder :
    PhysicalAnomalyRestrictionReadout :=
  { physicalWitten1982AnomalyRestrictionReadout with
    survivingSubgroupOrder := 3 }

def physicalWittenUnobstructedLargerSubgroup :
    PhysicalAnomalyRestrictionReadout :=
  { physicalWitten1982AnomalyRestrictionReadout with
    largerCandidatePhaseObstructed := false }

def physicalSeibergWittenWrongAnomalyCoefficient :
    PhysicalAnomalyRestrictionReadout :=
  { physicalSeibergWitten1994AnomalyRestrictionReadout with
    anomalyCoefficient := 4 }

def physicalSeibergWittenPrematureMassDeformation :
    PhysicalAnomalyRestrictionReadout :=
  { physicalSeibergWitten1994AnomalyRestrictionReadout with
    massDeformationApplied := true }

theorem physical_anomaly_restrictions_reject_wrong_orders_and_larger_subgroups :
    ¬PhysicalWittenAnomalyRestrictionAt physicalWittenWrongAnomalyFreeOrder ∧
      ¬PhysicalWittenAnomalyRestrictionAt
        physicalWittenUnobstructedLargerSubgroup ∧
        ¬PhysicalSeibergWittenAnomalyRestrictionAt
          physicalSeibergWittenWrongAnomalyCoefficient ∧
          ¬PhysicalSeibergWittenAnomalyRestrictionAt
            physicalSeibergWittenPrematureMassDeformation := by
  norm_num [PhysicalWittenAnomalyRestrictionAt,
    PhysicalSeibergWittenAnomalyRestrictionAt,
    physicalWittenWrongAnomalyFreeOrder,
    physicalWittenUnobstructedLargerSubgroup,
    physicalSeibergWittenWrongAnomalyCoefficient,
    physicalSeibergWittenPrematureMassDeformation,
    physicalWitten1982AnomalyRestrictionReadout,
    physicalSeibergWitten1994AnomalyRestrictionReadout]

theorem
    anomaly_restrictions_distinguish_witten_chiral_subgroups_and_seiberg_witten_r_symmetry :
    PhysicalWittenAnomalyRestrictionAt
        physicalWitten1982AnomalyRestrictionReadout ∧
      PhysicalSeibergWittenAnomalyRestrictionAt
        physicalSeibergWitten1994AnomalyRestrictionReadout ∧
        physicalWitten1982AnomalyRestrictionReadout.survivingSubgroupOrder =
          6 ∧
          physicalSeibergWitten1994AnomalyRestrictionReadout.survivingSubgroupOrder =
              8 ∧
            physicalWitten1982AnomalyRestrictionReadout.largerCandidateSubgroupOrder =
                12 ∧
              physicalSeibergWitten1994AnomalyRestrictionReadout.largerCandidateSubgroupOrder =
                  16 ∧
                ¬PhysicalWittenAnomalyRestrictionAt
                  physicalWittenWrongAnomalyFreeOrder ∧
                  ¬PhysicalSeibergWittenAnomalyRestrictionAt
                    physicalSeibergWittenPrematureMassDeformation := by
  norm_num [PhysicalWittenAnomalyRestrictionAt,
    PhysicalSeibergWittenAnomalyRestrictionAt,
    physicalWittenWrongAnomalyFreeOrder,
    physicalSeibergWittenPrematureMassDeformation,
    physicalWitten1982AnomalyRestrictionReadout,
    physicalSeibergWitten1994AnomalyRestrictionReadout]

end Countermodels

end AnomalyRestrictedSymmetryContext

end PhysicsLogic.Framework
