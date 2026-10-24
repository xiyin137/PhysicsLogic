import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Framework.AnomalyRestrictedSymmetry
import PhysicsLogic.Framework.DiscreteSymmetryVacua
import PhysicsLogic.Paradigm.ExplanationModes

/-!
# Anomaly-Selected Finite Symmetry and Vacuum Multiplicity

Witten 1982 and Seiberg-Witten 1994 independently use the same composite
quantum-field-theory inference. A current anomaly leaves an exact finite
quantum symmetry. A separate paper-local selection or deformation restriction
identifies the finite parent symmetry relevant in the vacuum regime. That
parent symmetry then breaks to a residual subgroup, and a coset-to-vacuum
bridge fixes the vacuum multiplicity.

The selection step is explicit because the two papers use it differently.
Witten's vacuum parent is the anomaly-surviving group itself. In
Seiberg-Witten, the anomaly leaves `Z8`, while the `N = 1` mass deformation
selects exact `Z4` before the proposed `Z4 -> Z2` breaking.
The output-led established result retains exact child selections and direct
anomaly, parent-selection, and vacuum outputs. Checked theorems reconstruct
the complete composite route so the physically different selection
mechanisms remain inspectable after the vacuum multiplicity is derived.

This module defines no current, anomaly coefficient, condensate, mass
deformation, chiral transformation, or vacuum. Those meanings and all
calculations remain paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes

universe
  uAnomalySystem uVacuumSystem uSymmetry uRegime
  uAnomalyTheory uVacuumTheory uAnomalyWorld uVacuumWorld uDerivation

/--
Composition data linking an anomaly-restricted symmetry context to a finite
symmetry-breaking vacuum context.

`parentSymmetrySelection` is a paper-local physical calculation or regime
restriction. It relates the anomaly-surviving order to the exact finite parent
order that actually undergoes spontaneous breaking.
-/
structure AnomalySelectedVacuumContext
    (AnomalySystem : Type uAnomalySystem)
    (VacuumSystem : Type uVacuumSystem)
    (Symmetry : Type uSymmetry)
    (Regime : Type uRegime) where
  anomaly :
    AnomalyRestrictedSymmetryContext
      AnomalySystem Symmetry
  vacua : DiscreteSymmetryVacuumContext VacuumSystem Regime
  parentSymmetrySelection :
    AnomalySystem → VacuumSystem → Regime → Symmetry →
      Nat → Nat → Prop

/--
The composite calculation stores only the two selected systems, regime,
symmetry label, and the four finite integers. It contains no proof of anomaly,
selection, breaking, coset realization, or vacuum multiplicity.
-/
structure AnomalySelectedVacuumCalculationModel
    (AnomalySystem : Type uAnomalySystem)
    (VacuumSystem : Type uVacuumSystem)
    (Symmetry : Type uSymmetry) (Regime : Type uRegime) where
  anomalySystem : AnomalySystem
  vacuumSystem : VacuumSystem
  regime : Regime
  symmetry : Symmetry
  anomalyOrder : Nat
  parentOrder : Nat
  residualOrder : Nat
  predictedCount : Nat

/--
Proof-free constraint selecting one composite anomaly/vacuum calculation. It
stores no anomaly, parent-selection, breaking, coset, route, or endpoint proof.
-/
structure AnomalySelectedVacuumConstraint
    (AnomalySystem : Type uAnomalySystem)
    (VacuumSystem : Type uVacuumSystem)
    (Symmetry : Type uSymmetry) (Regime : Type uRegime) where
  calculation :
    AnomalySelectedVacuumCalculationModel
      AnomalySystem VacuumSystem Symmetry Regime

/--
The selected composite constraint together with one typed paper-local
anomaly-to-vacuum derivation. Its realization relation remains proposition
valued rather than storing proof evidence in the constraint.
-/
structure AnomalySelectedVacuumDerivationConstraint
    (AnomalySystem : Type uAnomalySystem)
    (VacuumSystem : Type uVacuumSystem)
    (Symmetry : Type uSymmetry) (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  compositeConstraint :
    AnomalySelectedVacuumConstraint
      AnomalySystem VacuumSystem Symmetry Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The situated anomaly-selected finite-vacuum phenomenon. It retains the two
systems, regime, symmetry label, and four finite orders/counts, but no proofs.
-/
structure AnomalySelectedVacuaPhenomenon
    (AnomalySystem : Type uAnomalySystem)
    (VacuumSystem : Type uVacuumSystem)
    (Symmetry : Type uSymmetry) (Regime : Type uRegime) where
  anomalySystem : AnomalySystem
  vacuumSystem : VacuumSystem
  regime : Regime
  symmetry : Symmetry
  anomalyOrder : Nat
  parentOrder : Nat
  residualOrder : Nat
  predictedCount : Nat

namespace AnomalySelectedVacuumCalculationModel

variable
  {AnomalySystem : Type uAnomalySystem}
  {VacuumSystem : Type uVacuumSystem}
  {Symmetry : Type uSymmetry}
  {Regime : Type uRegime}

/-- The proof-free exact-calculation constraint selected by one model. -/
def selectedAnomalySelectedVacuumConstraint
    (calculation :
      AnomalySelectedVacuumCalculationModel
        AnomalySystem VacuumSystem Symmetry Regime) :
    AnomalySelectedVacuumConstraint
      AnomalySystem VacuumSystem Symmetry Regime where
  calculation := calculation

/-- The selected composite constraint together with one typed paper source. -/
def selectedAnomalySelectedVacuumDerivationConstraint
    (calculation :
      AnomalySelectedVacuumCalculationModel
        AnomalySystem VacuumSystem Symmetry Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    AnomalySelectedVacuumDerivationConstraint
      AnomalySystem VacuumSystem Symmetry Regime Derivation where
  compositeConstraint := calculation.selectedAnomalySelectedVacuumConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The proof-free situated phenomenon selected by one composite model. -/
def selectedAnomalySelectedVacuaPhenomenon
    (calculation :
      AnomalySelectedVacuumCalculationModel
        AnomalySystem VacuumSystem Symmetry Regime) :
    AnomalySelectedVacuaPhenomenon
      AnomalySystem VacuumSystem Symmetry Regime where
  anomalySystem := calculation.anomalySystem
  vacuumSystem := calculation.vacuumSystem
  regime := calculation.regime
  symmetry := calculation.symmetry
  anomalyOrder := calculation.anomalyOrder
  parentOrder := calculation.parentOrder
  residualOrder := calculation.residualOrder
  predictedCount := calculation.predictedCount

end AnomalySelectedVacuumCalculationModel

/--
The anomaly source theory and vacuum-regime theory are separate fields.
Witten may choose the same paper-local theory for both; Seiberg-Witten does
not.
-/
structure AnomalySelectedVacuumTheory
    (AnomalyTheory : Type uAnomalyTheory)
    (VacuumTheory : Type uVacuumTheory)
    (AnomalySystem : Type uAnomalySystem)
    (VacuumSystem : Type uVacuumSystem)
    (Symmetry : Type uSymmetry) (Regime : Type uRegime) where
  anomalyTheory : AnomalyTheory
  vacuumTheory : VacuumTheory
  calculation :
    AnomalySelectedVacuumCalculationModel
      AnomalySystem VacuumSystem Symmetry Regime

/-- The represented anomaly and vacuum-regime worlds are likewise separate. -/
structure AnomalySelectedVacuumWorld
    (AnomalyWorld : Type uAnomalyWorld)
    (VacuumWorld : Type uVacuumWorld)
    (AnomalySystem : Type uAnomalySystem)
    (VacuumSystem : Type uVacuumSystem)
    (Symmetry : Type uSymmetry) (Regime : Type uRegime) where
  anomalyWorld : AnomalyWorld
  vacuumWorld : VacuumWorld
  calculation :
    AnomalySelectedVacuumCalculationModel
      AnomalySystem VacuumSystem Symmetry Regime

inductive AnomalySelectedVacuumClaim where
  | anomalyReductionRouteApplicable
  | establishedAnomalyRestrictedSymmetry
  | parentSymmetrySelectionCalculation
  | parentSymmetrySelectionBridge
  | exactSelectedParentSymmetry
  | parentSymmetryOrderCalculation
  | spontaneouslyBroken
  | residualSymmetryOrderCalculation
  | positiveResidualOrder
  | properResidualOrder
  | subgroupIndexCalculation
  | cosetsRealizeVacua
  | symmetryCountingRouteApplicable
  | anomalySelectedVacuumRouteApplicable
  | exactVacuumCount
  | multipleVacua
  | establishedAnomalySelectedVacua
  | nonvacuousSymmetryBreakingPrediction
  | nonvacuousAnomalySelectedVacua

/--
Paper-local interpretation of the composite route. The two embedded
interpretations retain the potentially different anomaly and vacuum theories
and worlds.
-/
structure AnomalySelectedVacuumInterpretation
    (AnomalyTheory : Type uAnomalyTheory)
    (VacuumTheory : Type uVacuumTheory)
    (AnomalyWorld : Type uAnomalyWorld)
    (VacuumWorld : Type uVacuumWorld)
    (AnomalySystem : Type uAnomalySystem)
    (VacuumSystem : Type uVacuumSystem)
    (Symmetry : Type uSymmetry) (Regime : Type uRegime) where
  anomalyInterpretation :
    AnomalyRestrictedSymmetryInterpretation
      AnomalyTheory AnomalyWorld AnomalySystem Symmetry
  vacuumInterpretation :
    DiscreteSymmetryVacuumInterpretation
      VacuumTheory VacuumWorld VacuumSystem Regime
  theoriesUseAnomalySelectedVacuumModel :
    AnomalyTheory → VacuumTheory →
      AnomalySelectedVacuumCalculationModel
        AnomalySystem VacuumSystem Symmetry Regime → Prop
  anomalySelectedVacuumModelRepresentsWorlds :
    AnomalySelectedVacuumCalculationModel
        AnomalySystem VacuumSystem Symmetry Regime →
      AnomalyWorld → VacuumWorld → Prop
  theoryClaim :
    AnomalyTheory → VacuumTheory →
      AnomalySelectedVacuumCalculationModel
        AnomalySystem VacuumSystem Symmetry Regime →
      AnomalySelectedVacuumClaim → Prop
  physicalClaim :
    AnomalyWorld → VacuumWorld →
      AnomalySelectedVacuumCalculationModel
        AnomalySystem VacuumSystem Symmetry Regime →
      AnomalySelectedVacuumClaim → Prop

def anomalySelectedVacuumCalculationModelAt
    {AnomalySystem : Type uAnomalySystem}
    {VacuumSystem : Type uVacuumSystem}
    {Symmetry : Type uSymmetry} {Regime : Type uRegime}
    (anomalySystem : AnomalySystem) (vacuumSystem : VacuumSystem)
    (regime : Regime) (symmetry : Symmetry)
    (anomalyOrder parentOrder residualOrder predictedCount : Nat) :
    AnomalySelectedVacuumCalculationModel
      AnomalySystem VacuumSystem Symmetry Regime :=
  ⟨anomalySystem, vacuumSystem, regime, symmetry,
    anomalyOrder, parentOrder, residualOrder, predictedCount⟩

def anomalySelectedVacuumTheoryAt
    {AnomalyTheory : Type uAnomalyTheory}
    {VacuumTheory : Type uVacuumTheory}
    {AnomalySystem : Type uAnomalySystem}
    {VacuumSystem : Type uVacuumSystem}
    {Symmetry : Type uSymmetry} {Regime : Type uRegime}
    (anomalyTheory : AnomalyTheory) (vacuumTheory : VacuumTheory)
    (calculation :
      AnomalySelectedVacuumCalculationModel
        AnomalySystem VacuumSystem Symmetry Regime) :
    AnomalySelectedVacuumTheory
      AnomalyTheory VacuumTheory AnomalySystem VacuumSystem Symmetry Regime :=
  ⟨anomalyTheory, vacuumTheory, calculation⟩

def anomalySelectedVacuumWorldAt
    {AnomalyWorld : Type uAnomalyWorld}
    {VacuumWorld : Type uVacuumWorld}
    {AnomalySystem : Type uAnomalySystem}
    {VacuumSystem : Type uVacuumSystem}
    {Symmetry : Type uSymmetry} {Regime : Type uRegime}
    (anomalyWorld : AnomalyWorld) (vacuumWorld : VacuumWorld)
    (calculation :
      AnomalySelectedVacuumCalculationModel
        AnomalySystem VacuumSystem Symmetry Regime) :
    AnomalySelectedVacuumWorld
      AnomalyWorld VacuumWorld AnomalySystem VacuumSystem Symmetry Regime :=
  ⟨anomalyWorld, vacuumWorld, calculation⟩

namespace AnomalySelectedVacuumContext

variable
  {AnomalySystem : Type uAnomalySystem}
  {VacuumSystem : Type uVacuumSystem}
  {Symmetry : Type uSymmetry}
  {Regime : Type uRegime}
  (context :
    AnomalySelectedVacuumContext
      AnomalySystem VacuumSystem Symmetry Regime)

/--
The exact anomaly-restricted-symmetry model induced by the embedded anomaly
context at the selected anomaly system, symmetry, and finite order.
-/
def anomalyModelAt
    (anomalySystem : AnomalySystem)
    (symmetry : Symmetry)
    (anomalyOrder : Nat) :
    AnomalyRestrictedSymmetryCalculationModel AnomalySystem Symmetry :=
  context.anomaly.modelAt anomalySystem symmetry anomalyOrder

/--
The exact finite-vacuum parent model induced by the embedded vacuum context
at the selected system, regime, and three counting integers.
-/
def vacuumModelAt
    (vacuumSystem : VacuumSystem)
    (regime : Regime)
    (parentOrder residualOrder predictedCount : Nat) :
    DiscreteSymmetryVacuumCalculationModel VacuumSystem Regime :=
  context.vacua.modelAt
    vacuumSystem regime parentOrder residualOrder predictedCount

/--
The paper-local calculation selecting the finite parent symmetry used in the
vacuum regime from the anomaly-surviving quantum symmetry.
-/
def ParentSymmetrySelectionCalculationAt
    (anomalySystem : AnomalySystem)
    (vacuumSystem : VacuumSystem)
    (regime : Regime)
    (symmetry : Symmetry)
    (anomalyOrder parentOrder : Nat) : Prop :=
  context.parentSymmetrySelection
    anomalySystem vacuumSystem regime symmetry anomalyOrder parentOrder

/--
Interpretation bridge from the established anomaly result and the paper-local
selection calculation to the exact finite law and parent order used by the
vacuum-counting context.
-/
def ParentSymmetrySelectionBridgeAt
    (anomalySystem : AnomalySystem)
    (vacuumSystem : VacuumSystem)
    (regime : Regime)
    (symmetry : Symmetry)
    (anomalyOrder parentOrder residualOrder predictedCount : Nat) : Prop :=
  context.anomaly.EstablishedAnomalyRestrictedSymmetryAt
      (context.anomalyModelAt anomalySystem symmetry anomalyOrder) →
    context.ParentSymmetrySelectionCalculationAt
        anomalySystem vacuumSystem regime symmetry
          anomalyOrder parentOrder →
      (context.vacuumModelAt
        vacuumSystem regime parentOrder residualOrder predictedCount).ExactLawSymmetry ∧
        (context.vacuumModelAt
          vacuumSystem regime parentOrder residualOrder predictedCount).ParentOrderCalculation

/--
Applicability exposes every logical stage. In particular, anomaly reduction,
parent-symmetry selection, spontaneous breaking, subgroup arithmetic, and the
coset-to-vacuum bridge are separate inputs. The final premise certifies that
the finite-vacuum model is the one selected by its child context; supplying a
different system, regime, or counting integer cannot select itself merely by
being passed to the composite route.
-/
def AnomalySelectedVacuumRouteApplicableAt
    (anomalySystem : AnomalySystem)
    (vacuumSystem : VacuumSystem)
    (regime : Regime)
    (symmetry : Symmetry)
    (anomalyOrder parentOrder residualOrder predictedCount : Nat) : Prop :=
  context.anomaly.AnomalyReductionRouteApplicableAt
      (context.anomalyModelAt anomalySystem symmetry anomalyOrder) ∧
    context.ParentSymmetrySelectionCalculationAt
        anomalySystem vacuumSystem regime symmetry
          anomalyOrder parentOrder ∧
      context.ParentSymmetrySelectionBridgeAt
          anomalySystem vacuumSystem regime symmetry
            anomalyOrder parentOrder residualOrder predictedCount ∧
        (context.vacuumModelAt
          vacuumSystem regime parentOrder residualOrder predictedCount).SpontaneouslyBroken ∧
          (context.vacuumModelAt
            vacuumSystem regime parentOrder residualOrder predictedCount).ResidualOrderCalculation ∧
            0 < residualOrder ∧
              (context.vacuumModelAt
                vacuumSystem regime parentOrder residualOrder
                  predictedCount).ProperResidualOrder ∧
                parentOrder = predictedCount * residualOrder ∧
                  (context.vacuumModelAt
                    vacuumSystem regime parentOrder residualOrder predictedCount).CosetsRealizeVacua ∧
                    context.vacua.SelectedDiscreteSymmetryVacuumSemanticsAt
                      (context.vacuumModelAt vacuumSystem regime
                        parentOrder residualOrder predictedCount)

/-- Exact selection of both child calculations used by the composite route. -/
def SelectedAnomalyVacuumSemanticsAt
    (anomalySystem : AnomalySystem)
    (vacuumSystem : VacuumSystem)
    (regime : Regime)
    (symmetry : Symmetry)
    (anomalyOrder parentOrder residualOrder predictedCount : Nat) : Prop :=
  context.anomaly.SelectedAnomalyRestrictedSymmetrySemanticsAt
      (context.anomalyModelAt anomalySystem symmetry anomalyOrder) ∧
    context.vacua.SelectedDiscreteSymmetryVacuumSemanticsAt
      (context.vacuumModelAt
        vacuumSystem regime parentOrder residualOrder predictedCount)

/--
Direct physical content of the completed composite inference.

Unlike the implication-valued parent-selection bridge used by the route, this
endpoint requires the anomaly-restricted symmetry, the paper-local selection
of the vacuum parent, and the proper-subgroup multiple-vacuum prediction to
hold together directly. It therefore cannot be obtained from a correct
vacuum count alone, nor from an anomaly result whose selected parent is never
connected to the vacuum regime.
-/
def NonvacuousAnomalySelectedVacuaAt
    (anomalySystem : AnomalySystem)
    (vacuumSystem : VacuumSystem)
    (regime : Regime)
    (symmetry : Symmetry)
    (anomalyOrder parentOrder residualOrder predictedCount : Nat) : Prop :=
  ((context.anomalyModelAt anomalySystem symmetry anomalyOrder)
      |>.NonvacuousAnomalyRestrictedSymmetryAt) ∧
    context.ParentSymmetrySelectionCalculationAt
        anomalySystem vacuumSystem regime symmetry
          anomalyOrder parentOrder ∧
      ((context.vacuumModelAt
        vacuumSystem regime parentOrder residualOrder predictedCount)
          |>.NonvacuousSymmetryBreakingPredictionAt)

/--
The output-led established result retains exact child selections together
with the direct completed composite endpoint. Both child routes and the
implication-valued parent-selection bridge are reconstructed from these facts.
-/
def EstablishedAnomalySelectedVacuaAt
    (anomalySystem : AnomalySystem)
    (vacuumSystem : VacuumSystem)
    (regime : Regime)
    (symmetry : Symmetry)
    (anomalyOrder parentOrder residualOrder predictedCount : Nat) : Prop :=
  context.SelectedAnomalyVacuumSemanticsAt
      anomalySystem vacuumSystem regime symmetry
        anomalyOrder parentOrder residualOrder predictedCount ∧
  context.NonvacuousAnomalySelectedVacuaAt
      anomalySystem vacuumSystem regime symmetry
        anomalyOrder parentOrder residualOrder predictedCount

/-!
Ordinary structural semantics for one complete anomaly-to-vacuum route. The
constraint is proof-free; satisfaction requires the raw anomaly reduction,
parent-selection, breaking, subgroup-index, and coset data at the candidate's
eight selected indices. The phenomenon retains those indices separately.
-/
def toStructuralExplanationContext
    (calculation :
      AnomalySelectedVacuumCalculationModel
        AnomalySystem VacuumSystem Symmetry Regime) :
    StructuralExplanationContext
      (AnomalySelectedVacuumCalculationModel
        AnomalySystem VacuumSystem Symmetry Regime)
      (AnomalySelectedVacuumConstraint
        AnomalySystem VacuumSystem Symmetry Regime)
      (AnomalySelectedVacuaPhenomenon
        AnomalySystem VacuumSystem Symmetry Regime)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = calculation ∧
      constraint = calculation.selectedAnomalySelectedVacuumConstraint ∧
        scope = () ∧
          context.AnomalySelectedVacuumRouteApplicableAt
            candidate.anomalySystem candidate.vacuumSystem
              candidate.regime candidate.symmetry
              candidate.anomalyOrder candidate.parentOrder
              candidate.residualOrder candidate.predictedCount
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = calculation ∧
      phenomenon = calculation.selectedAnomalySelectedVacuaPhenomenon ∧
        scope = () ∧
          context.NonvacuousAnomalySelectedVacuaAt
            candidate.anomalySystem candidate.vacuumSystem
              candidate.regime candidate.symmetry
              candidate.anomalyOrder candidate.parentOrder
              candidate.residualOrder candidate.predictedCount

/-- Ordinary structural explanation of one anomaly-selected vacuum count. -/
def DirectStructuralAnomalySelectedVacuaExplanationAt
    (calculation :
      AnomalySelectedVacuumCalculationModel
        AnomalySystem VacuumSystem Symmetry Regime) : Prop :=
  (context.toStructuralExplanationContext calculation).StructurallyExplains
    calculation calculation.selectedAnomalySelectedVacuaPhenomenon ()

/-!
Source-sensitive structural semantics adds one realized typed paper-local
anomaly-to-vacuum derivation while retaining the same route and phenomenon.
-/
def toSourceSensitiveStructuralExplanationContext
    (calculation :
      AnomalySelectedVacuumCalculationModel
        AnomalySystem VacuumSystem Symmetry Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (AnomalySelectedVacuumCalculationModel
        AnomalySystem VacuumSystem Symmetry Regime)
      (AnomalySelectedVacuumDerivationConstraint
        AnomalySystem VacuumSystem Symmetry Regime Derivation)
      (AnomalySelectedVacuaPhenomenon
        AnomalySystem VacuumSystem Symmetry Regime)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = calculation ∧
      constraint =
          calculation.selectedAnomalySelectedVacuumDerivationConstraint
            sourceDerivation derivationObtains ∧
        scope = () ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext calculation).satisfies
              candidate calculation.selectedAnomalySelectedVacuumConstraint
                scope
  phenomenonObtains :=
    (context.toStructuralExplanationContext calculation).phenomenonObtains

/-- Source-sensitive explanation of one anomaly-selected vacuum count. -/
def DirectSourceStructuralAnomalySelectedVacuaExplanationAt
    (calculation :
      AnomalySelectedVacuumCalculationModel
        AnomalySystem VacuumSystem Symmetry Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      calculation sourceDerivation derivationObtains).StructurallyExplains
    calculation calculation.selectedAnomalySelectedVacuaPhenomenon ()

theorem established_anomaly_selected_vacua_iff_selected_and_nonvacuous
    {anomalySystem : AnomalySystem}
    {vacuumSystem : VacuumSystem}
    {regime : Regime}
    {symmetry : Symmetry}
    {anomalyOrder parentOrder residualOrder predictedCount : Nat} :
    context.EstablishedAnomalySelectedVacuaAt
        anomalySystem vacuumSystem regime symmetry
          anomalyOrder parentOrder residualOrder predictedCount ↔
      context.SelectedAnomalyVacuumSemanticsAt
          anomalySystem vacuumSystem regime symmetry
            anomalyOrder parentOrder residualOrder predictedCount ∧
        context.NonvacuousAnomalySelectedVacuaAt
          anomalySystem vacuumSystem regime symmetry
            anomalyOrder parentOrder residualOrder predictedCount :=
  Iff.rfl

def AnomalySelectedVacuumClaimHoldsAt
    (calculation :
      AnomalySelectedVacuumCalculationModel
        AnomalySystem VacuumSystem Symmetry Regime)
    (claim : AnomalySelectedVacuumClaim) : Prop :=
  match claim with
  | .anomalyReductionRouteApplicable =>
      context.anomaly.AnomalyReductionRouteApplicableAt
        (context.anomalyModelAt
          calculation.anomalySystem calculation.symmetry
            calculation.anomalyOrder)
  | .establishedAnomalyRestrictedSymmetry =>
      context.anomaly.EstablishedAnomalyRestrictedSymmetryAt
        (context.anomalyModelAt
          calculation.anomalySystem calculation.symmetry
            calculation.anomalyOrder)
  | .parentSymmetrySelectionCalculation =>
      context.ParentSymmetrySelectionCalculationAt
        calculation.anomalySystem calculation.vacuumSystem
        calculation.regime calculation.symmetry
        calculation.anomalyOrder calculation.parentOrder
  | .parentSymmetrySelectionBridge =>
      context.ParentSymmetrySelectionBridgeAt
        calculation.anomalySystem calculation.vacuumSystem
        calculation.regime calculation.symmetry
        calculation.anomalyOrder calculation.parentOrder
        calculation.residualOrder calculation.predictedCount
  | .exactSelectedParentSymmetry =>
      (context.vacuumModelAt
        calculation.vacuumSystem calculation.regime
        calculation.parentOrder calculation.residualOrder
        calculation.predictedCount).ExactLawSymmetry
  | .parentSymmetryOrderCalculation =>
      (context.vacuumModelAt
        calculation.vacuumSystem calculation.regime
        calculation.parentOrder calculation.residualOrder
        calculation.predictedCount).ParentOrderCalculation
  | .spontaneouslyBroken =>
      (context.vacuumModelAt
        calculation.vacuumSystem calculation.regime
        calculation.parentOrder calculation.residualOrder
        calculation.predictedCount).SpontaneouslyBroken
  | .residualSymmetryOrderCalculation =>
      (context.vacuumModelAt
        calculation.vacuumSystem calculation.regime
        calculation.parentOrder calculation.residualOrder
        calculation.predictedCount).ResidualOrderCalculation
  | .positiveResidualOrder =>
      0 < calculation.residualOrder
  | .properResidualOrder =>
      (context.vacuumModelAt
        calculation.vacuumSystem calculation.regime
        calculation.parentOrder calculation.residualOrder
        calculation.predictedCount).ProperResidualOrder
  | .subgroupIndexCalculation =>
      calculation.parentOrder =
        calculation.predictedCount * calculation.residualOrder
  | .cosetsRealizeVacua =>
      (context.vacuumModelAt
        calculation.vacuumSystem calculation.regime
        calculation.parentOrder calculation.residualOrder
        calculation.predictedCount).CosetsRealizeVacua
  | .symmetryCountingRouteApplicable =>
      context.vacua.SymmetryCountingRouteApplicableAt
        (context.vacuumModelAt
          calculation.vacuumSystem calculation.regime
          calculation.parentOrder calculation.residualOrder
          calculation.predictedCount)
  | .anomalySelectedVacuumRouteApplicable =>
      context.AnomalySelectedVacuumRouteApplicableAt
        calculation.anomalySystem calculation.vacuumSystem
        calculation.regime calculation.symmetry
        calculation.anomalyOrder calculation.parentOrder
        calculation.residualOrder calculation.predictedCount
  | .exactVacuumCount =>
      (context.vacuumModelAt
        calculation.vacuumSystem calculation.regime
        calculation.parentOrder calculation.residualOrder
        calculation.predictedCount).HasExactlyVacua
  | .multipleVacua =>
      (context.vacuumModelAt
        calculation.vacuumSystem calculation.regime
        calculation.parentOrder calculation.residualOrder
        calculation.predictedCount).MultipleVacua
  | .establishedAnomalySelectedVacua =>
      context.EstablishedAnomalySelectedVacuaAt
        calculation.anomalySystem calculation.vacuumSystem
        calculation.regime calculation.symmetry
        calculation.anomalyOrder calculation.parentOrder
        calculation.residualOrder calculation.predictedCount
  | .nonvacuousSymmetryBreakingPrediction =>
      (context.vacuumModelAt
        calculation.vacuumSystem calculation.regime
        calculation.parentOrder calculation.residualOrder
        calculation.predictedCount).NonvacuousSymmetryBreakingPredictionAt
  | .nonvacuousAnomalySelectedVacua =>
      context.NonvacuousAnomalySelectedVacuaAt
        calculation.anomalySystem calculation.vacuumSystem
        calculation.regime calculation.symmetry
        calculation.anomalyOrder calculation.parentOrder
        calculation.residualOrder calculation.predictedCount

/--
The exact selected composite model before anomaly reduction, parent
selection, breaking, arithmetic, coset realization, or vacuum counting is
supplied.
-/
def SelectedAnomalyVacuumModelAt
    (calculation :
      AnomalySelectedVacuumCalculationModel
        AnomalySystem VacuumSystem Symmetry Regime)
    (anomalySystem : AnomalySystem) (vacuumSystem : VacuumSystem)
    (regime : Regime) (symmetry : Symmetry)
    (anomalyOrder parentOrder residualOrder predictedCount : Nat) : Prop :=
  calculation =
    anomalySelectedVacuumCalculationModelAt
      anomalySystem vacuumSystem regime symmetry
      anomalyOrder parentOrder residualOrder predictedCount

def AnomalyTheoryTransferAt
    {AnomalyTheory : Type uAnomalyTheory}
    {VacuumTheory : Type uVacuumTheory}
    {AnomalyWorld : Type uAnomalyWorld}
    {VacuumWorld : Type uVacuumWorld}
    (interpretation :
      AnomalySelectedVacuumInterpretation
        AnomalyTheory VacuumTheory AnomalyWorld VacuumWorld
        AnomalySystem VacuumSystem Symmetry Regime)
    (theory : AnomalyTheory)
    (anomalySystem : AnomalySystem) (symmetry : Symmetry)
    (anomalyOrder : Nat) : Prop :=
  let calculation :=
    context.anomalyModelAt anomalySystem symmetry anomalyOrder
  context.anomaly.toTheoryModelContext
    interpretation.anomalyInterpretation
      |>.ModelConclusionsTransferToTheory
        calculation
        (anomalyRestrictedSymmetryTheoryAt theory calculation)
        ()

def AnomalyWorldSoundnessAt
    {AnomalyTheory : Type uAnomalyTheory}
    {VacuumTheory : Type uVacuumTheory}
    {AnomalyWorld : Type uAnomalyWorld}
    {VacuumWorld : Type uVacuumWorld}
    (interpretation :
      AnomalySelectedVacuumInterpretation
        AnomalyTheory VacuumTheory AnomalyWorld VacuumWorld
        AnomalySystem VacuumSystem Symmetry Regime)
    (world : AnomalyWorld)
    (anomalySystem : AnomalySystem) (symmetry : Symmetry)
    (anomalyOrder : Nat) : Prop :=
  let calculation :=
    context.anomalyModelAt anomalySystem symmetry anomalyOrder
  context.anomaly.toTheoryModelContext
    interpretation.anomalyInterpretation
      |>.ModelConclusionsAreWorldSound
        calculation
        (anomalyRestrictedSymmetryWorldAt world calculation)
        ()

def VacuumTheoryTransferAt
    {AnomalyTheory : Type uAnomalyTheory}
    {VacuumTheory : Type uVacuumTheory}
    {AnomalyWorld : Type uAnomalyWorld}
    {VacuumWorld : Type uVacuumWorld}
    (interpretation :
      AnomalySelectedVacuumInterpretation
        AnomalyTheory VacuumTheory AnomalyWorld VacuumWorld
        AnomalySystem VacuumSystem Symmetry Regime)
    (theory : VacuumTheory)
    (vacuumSystem : VacuumSystem) (regime : Regime)
    (parentOrder residualOrder predictedCount : Nat) : Prop :=
  let calculation :=
    context.vacuumModelAt
      vacuumSystem regime parentOrder residualOrder predictedCount
  context.vacua.toTheoryModelContext
    interpretation.vacuumInterpretation
      |>.ModelConclusionsTransferToTheory
        calculation
        (discreteSymmetryVacuumTheoryAt theory calculation)
        ()

def VacuumWorldSoundnessAt
    {AnomalyTheory : Type uAnomalyTheory}
    {VacuumTheory : Type uVacuumTheory}
    {AnomalyWorld : Type uAnomalyWorld}
    {VacuumWorld : Type uVacuumWorld}
    (interpretation :
      AnomalySelectedVacuumInterpretation
        AnomalyTheory VacuumTheory AnomalyWorld VacuumWorld
        AnomalySystem VacuumSystem Symmetry Regime)
    (world : VacuumWorld)
    (vacuumSystem : VacuumSystem) (regime : Regime)
    (parentOrder residualOrder predictedCount : Nat) : Prop :=
  let calculation :=
    context.vacuumModelAt
      vacuumSystem regime parentOrder residualOrder predictedCount
  context.vacua.toTheoryModelContext
    interpretation.vacuumInterpretation
      |>.ModelConclusionsAreWorldSound
        calculation
        (discreteSymmetryVacuumWorldAt world calculation)
        ()

def toTheoryModelContext
    {AnomalyTheory : Type uAnomalyTheory}
    {VacuumTheory : Type uVacuumTheory}
    {AnomalyWorld : Type uAnomalyWorld}
    {VacuumWorld : Type uVacuumWorld}
    (interpretation :
      AnomalySelectedVacuumInterpretation
        AnomalyTheory VacuumTheory AnomalyWorld VacuumWorld
        AnomalySystem VacuumSystem Symmetry Regime)
    (anomalySystem : AnomalySystem) (vacuumSystem : VacuumSystem)
    (regime : Regime) (symmetry : Symmetry)
    (anomalyOrder parentOrder residualOrder predictedCount : Nat) :
    TheoryModelContext
      (AnomalySelectedVacuumWorld
        AnomalyWorld VacuumWorld
        AnomalySystem VacuumSystem Symmetry Regime)
      (AnomalySelectedVacuumTheory
        AnomalyTheory VacuumTheory
        AnomalySystem VacuumSystem Symmetry Regime)
      (AnomalySelectedVacuumCalculationModel
        AnomalySystem VacuumSystem Symmetry Regime)
      AnomalySelectedVacuumClaim
      Unit where
  modelOf calculation theory :=
    SelectedAnomalyVacuumModelAt calculation
        anomalySystem vacuumSystem regime symmetry
          anomalyOrder parentOrder residualOrder predictedCount ∧
      theory.calculation = calculation ∧
        context.AnomalyTheoryTransferAt interpretation
            theory.anomalyTheory anomalySystem symmetry anomalyOrder ∧
          context.VacuumTheoryTransferAt interpretation
              theory.vacuumTheory vacuumSystem regime
              parentOrder residualOrder predictedCount ∧
            interpretation.theoriesUseAnomalySelectedVacuumModel
              theory.anomalyTheory theory.vacuumTheory calculation
  represents calculation world _scope :=
    SelectedAnomalyVacuumModelAt calculation
        anomalySystem vacuumSystem regime symmetry
          anomalyOrder parentOrder residualOrder predictedCount ∧
      world.calculation = calculation ∧
        context.AnomalyWorldSoundnessAt interpretation
            world.anomalyWorld anomalySystem symmetry anomalyOrder ∧
          context.VacuumWorldSoundnessAt interpretation
              world.vacuumWorld vacuumSystem regime
              parentOrder residualOrder predictedCount ∧
            interpretation.anomalySelectedVacuumModelRepresentsWorlds
              calculation world.anomalyWorld world.vacuumWorld
  modelEntails calculation claim _scope :=
    context.AnomalySelectedVacuumClaimHoldsAt calculation claim
  theoryEntails theory claim _scope :=
    interpretation.theoriesUseAnomalySelectedVacuumModel
        theory.anomalyTheory theory.vacuumTheory theory.calculation ∧
      interpretation.theoryClaim
        theory.anomalyTheory theory.vacuumTheory theory.calculation claim
  trueIn world claim _scope :=
    interpretation.anomalySelectedVacuumModelRepresentsWorlds
        world.calculation world.anomalyWorld world.vacuumWorld ∧
      interpretation.physicalClaim
        world.anomalyWorld world.vacuumWorld world.calculation claim

def TheoryModelGroundingAt
    {AnomalyTheory : Type uAnomalyTheory}
    {VacuumTheory : Type uVacuumTheory}
    {AnomalyWorld : Type uAnomalyWorld}
    {VacuumWorld : Type uVacuumWorld}
    (interpretation :
      AnomalySelectedVacuumInterpretation
        AnomalyTheory VacuumTheory AnomalyWorld VacuumWorld
        AnomalySystem VacuumSystem Symmetry Regime)
    (anomalyTheory : AnomalyTheory) (vacuumTheory : VacuumTheory)
    (anomalyWorld : AnomalyWorld) (vacuumWorld : VacuumWorld)
    (anomalySystem : AnomalySystem) (vacuumSystem : VacuumSystem)
    (regime : Regime) (symmetry : Symmetry)
    (anomalyOrder parentOrder residualOrder predictedCount : Nat) : Prop :=
  let calculation :=
    anomalySelectedVacuumCalculationModelAt
      anomalySystem vacuumSystem regime symmetry
      anomalyOrder parentOrder residualOrder predictedCount
  (context.toTheoryModelContext interpretation
    anomalySystem vacuumSystem regime symmetry
    anomalyOrder parentOrder residualOrder predictedCount
    |>.ModelConclusionsTransferToTheory
      calculation
      (anomalySelectedVacuumTheoryAt
        anomalyTheory vacuumTheory calculation)
      ()) ∧
    (context.toTheoryModelContext interpretation
    anomalySystem vacuumSystem regime symmetry
    anomalyOrder parentOrder residualOrder predictedCount
    |>.ModelConclusionsAreWorldSound
      calculation
      (anomalySelectedVacuumWorldAt
        anomalyWorld vacuumWorld calculation)
      ())

def TheoryModelGroundedAnomalySelectedVacuaAt
    {AnomalyTheory : Type uAnomalyTheory}
    {VacuumTheory : Type uVacuumTheory}
    {AnomalyWorld : Type uAnomalyWorld}
    {VacuumWorld : Type uVacuumWorld}
    (interpretation :
      AnomalySelectedVacuumInterpretation
        AnomalyTheory VacuumTheory AnomalyWorld VacuumWorld
        AnomalySystem VacuumSystem Symmetry Regime)
    (anomalyTheory : AnomalyTheory) (vacuumTheory : VacuumTheory)
    (anomalyWorld : AnomalyWorld) (vacuumWorld : VacuumWorld)
    (anomalySystem : AnomalySystem) (vacuumSystem : VacuumSystem)
    (regime : Regime) (symmetry : Symmetry)
    (anomalyOrder parentOrder residualOrder predictedCount : Nat) : Prop :=
  context.EstablishedAnomalySelectedVacuaAt
      anomalySystem vacuumSystem regime symmetry
      anomalyOrder parentOrder residualOrder predictedCount ∧
    context.TheoryModelGroundingAt interpretation
      anomalyTheory vacuumTheory anomalyWorld vacuumWorld
      anomalySystem vacuumSystem regime symmetry
      anomalyOrder parentOrder residualOrder predictedCount

theorem inputs_make_anomaly_selected_vacuum_route_applicable
    {anomalySystem : AnomalySystem}
    {vacuumSystem : VacuumSystem}
    {regime : Regime}
    {symmetry : Symmetry}
    {anomalyOrder parentOrder residualOrder predictedCount : Nat}
    (anomaly :
      context.anomaly.AnomalyReductionRouteApplicableAt
        (context.anomalyModelAt anomalySystem symmetry anomalyOrder))
    (selection :
      context.ParentSymmetrySelectionCalculationAt
        anomalySystem vacuumSystem regime symmetry
          anomalyOrder parentOrder)
    (selectionBridge :
      context.ParentSymmetrySelectionBridgeAt
        anomalySystem vacuumSystem regime symmetry
          anomalyOrder parentOrder residualOrder predictedCount)
    (broken :
      (context.vacuumModelAt
        vacuumSystem regime parentOrder residualOrder predictedCount).SpontaneouslyBroken)
    (residualCalculation :
      (context.vacuumModelAt
        vacuumSystem regime parentOrder residualOrder predictedCount).ResidualOrderCalculation)
    (residualPositive : 0 < residualOrder)
    (properResidual :
      (context.vacuumModelAt
        vacuumSystem regime parentOrder residualOrder predictedCount).ProperResidualOrder)
    (indexCalculation :
      parentOrder = predictedCount * residualOrder)
    (cosetBridge :
      (context.vacuumModelAt
        vacuumSystem regime parentOrder residualOrder predictedCount).CosetsRealizeVacua)
    (selectedVacuum :
      context.vacua.SelectedDiscreteSymmetryVacuumSemanticsAt
        (context.vacuumModelAt
          vacuumSystem regime parentOrder residualOrder predictedCount)) :
    context.AnomalySelectedVacuumRouteApplicableAt
      anomalySystem vacuumSystem regime symmetry
        anomalyOrder parentOrder residualOrder predictedCount :=
  ⟨anomaly, selection, selectionBridge, broken, residualCalculation,
    residualPositive, properResidual, indexCalculation, cosetBridge,
    selectedVacuum⟩

theorem applicable_route_establishes_anomaly_selected_vacua
    {anomalySystem : AnomalySystem}
    {vacuumSystem : VacuumSystem}
    {regime : Regime}
    {symmetry : Symmetry}
    {anomalyOrder parentOrder residualOrder predictedCount : Nat}
    (applicable :
      context.AnomalySelectedVacuumRouteApplicableAt
        anomalySystem vacuumSystem regime symmetry
          anomalyOrder parentOrder residualOrder predictedCount) :
    context.EstablishedAnomalySelectedVacuaAt
      anomalySystem vacuumSystem regime symmetry
        anomalyOrder parentOrder residualOrder predictedCount := by
  rcases applicable with
    ⟨anomalyRoute, selection, selectionBridge, broken,
      residualCalculation, residualPositive, properResidual, indexCalculation,
      cosetBridge, selectedVacuum⟩
  have establishedAnomaly :=
    context.anomaly.applicable_route_establishes_exact_finite_quantum_symmetry
      anomalyRoute
  have selectedParent :=
    selectionBridge establishedAnomaly selection
  have pattern :
      (context.vacuumModelAt
        vacuumSystem regime parentOrder residualOrder predictedCount)
          |>.FiniteBreakingPattern :=
    ⟨selectedParent.1, broken, selectedParent.2, residualCalculation⟩
  have prediction :=
    context.vacua.finite_breaking_and_coset_bridge_establish_vacuum_prediction
      (model := context.vacuumModelAt
        vacuumSystem regime parentOrder residualOrder predictedCount)
      selectedVacuum pattern residualPositive properResidual indexCalculation
        cosetBridge
  exact
    ⟨⟨establishedAnomaly.1, prediction.1⟩,
      establishedAnomaly.2, selection, prediction.2⟩

/-!
The complete raw composite route exhibits its direct anomaly-selected vacuum
endpoint without consuming the established composite wrapper. It executes the
anomaly route, parent-selection bridge, and finite-vacuum counting route in
that order.
-/
theorem applicable_route_exhibits_nonvacuous_anomaly_selected_vacua
    {anomalySystem : AnomalySystem}
    {vacuumSystem : VacuumSystem}
    {regime : Regime}
    {symmetry : Symmetry}
    {anomalyOrder parentOrder residualOrder predictedCount : Nat}
    (applicable :
      context.AnomalySelectedVacuumRouteApplicableAt
        anomalySystem vacuumSystem regime symmetry
          anomalyOrder parentOrder residualOrder predictedCount) :
    context.NonvacuousAnomalySelectedVacuaAt
      anomalySystem vacuumSystem regime symmetry
        anomalyOrder parentOrder residualOrder predictedCount := by
  rcases applicable with
    ⟨anomalyRoute, selection, selectionBridge, broken,
      residualCalculation, residualPositive, properResidual, indexCalculation,
      cosetBridge, selectedVacuum⟩
  have establishedAnomaly :=
    context.anomaly.applicable_route_establishes_exact_finite_quantum_symmetry
      anomalyRoute
  have selectedParent :=
    selectionBridge establishedAnomaly selection
  have pattern :
      (context.vacuumModelAt
        vacuumSystem regime parentOrder residualOrder predictedCount)
          |>.FiniteBreakingPattern :=
    ⟨selectedParent.1, broken, selectedParent.2, residualCalculation⟩
  have prediction :=
    context.vacua.finite_breaking_and_coset_bridge_establish_vacuum_prediction
      (model := context.vacuumModelAt
        vacuumSystem regime parentOrder residualOrder predictedCount)
      selectedVacuum pattern residualPositive properResidual indexCalculation
        cosetBridge
  exact ⟨establishedAnomaly.2, selection, prediction.2⟩

/-!
The complete raw anomaly-to-vacuum route structurally explains the selected
composite multiplicity without consuming an established endpoint.
-/
theorem
    applicable_route_realizes_structural_anomaly_selected_vacua_explanation
    (calculation :
      AnomalySelectedVacuumCalculationModel
        AnomalySystem VacuumSystem Symmetry Regime)
    (applicable :
      context.AnomalySelectedVacuumRouteApplicableAt
        calculation.anomalySystem calculation.vacuumSystem
          calculation.regime calculation.symmetry
          calculation.anomalyOrder calculation.parentOrder
          calculation.residualOrder calculation.predictedCount) :
    context.DirectStructuralAnomalySelectedVacuaExplanationAt calculation := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext calculation)
    calculation calculation.selectedAnomalySelectedVacuumConstraint
      calculation.selectedAnomalySelectedVacuaPhenomenon ()
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedScope, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context.applicable_route_exhibits_nonvacuous_anomaly_selected_vacua
          candidateRoute⟩

/-!
A realized typed paper-local anomaly-to-vacuum derivation and complete raw
route source-sensitively explain the selected multiplicity without consuming
an established endpoint or ordinary explanation wrapper.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_anomaly_selected_vacua_explanation
    (calculation :
      AnomalySelectedVacuumCalculationModel
        AnomalySystem VacuumSystem Symmetry Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.AnomalySelectedVacuumRouteApplicableAt
        calculation.anomalySystem calculation.vacuumSystem
          calculation.regime calculation.symmetry
          calculation.anomalyOrder calculation.parentOrder
          calculation.residualOrder calculation.predictedCount) :
    context.DirectSourceStructuralAnomalySelectedVacuaExplanationAt
      calculation sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      calculation sourceDerivation derivationObtains)
    calculation
      (calculation.selectedAnomalySelectedVacuumDerivationConstraint
        sourceDerivation derivationObtains)
      calculation.selectedAnomalySelectedVacuaPhenomenon ()
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, applicable⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceScope, _sourceRealized,
        _sameCandidate, _ordinaryConstraint, _ordinaryScope, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context.applicable_route_exhibits_nonvacuous_anomaly_selected_vacua
          candidateRoute⟩

/-- Source-sensitive composite explanation exposes its paper derivation. -/
theorem
    source_structural_anomaly_selected_vacua_explanation_exposes_derivation
    (calculation :
      AnomalySelectedVacuumCalculationModel
        AnomalySystem VacuumSystem Symmetry Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralAnomalySelectedVacuaExplanationAt
        calculation sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary composite explanation. -/
theorem
    source_structural_anomaly_selected_vacua_explanation_entails_ordinary_explanation
    (calculation :
      AnomalySelectedVacuumCalculationModel
        AnomalySystem VacuumSystem Symmetry Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralAnomalySelectedVacuaExplanationAt
        calculation sourceDerivation derivationObtains) :
    context.DirectStructuralAnomalySelectedVacuaExplanationAt calculation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context
      |>.applicable_route_realizes_structural_anomaly_selected_vacua_explanation
        calculation satisfies.2.2.2.2.2.2.2

/-- Structural explanation exposes the direct composite endpoint. -/
theorem
    structural_anomaly_selected_vacua_explanation_exposes_nonvacuous_vacua
    (calculation :
      AnomalySelectedVacuumCalculationModel
        AnomalySystem VacuumSystem Symmetry Regime)
    (explanation :
      context.DirectStructuralAnomalySelectedVacuaExplanationAt calculation) :
    context.NonvacuousAnomalySelectedVacuaAt
      calculation.anomalySystem calculation.vacuumSystem
        calculation.regime calculation.symmetry
        calculation.anomalyOrder calculation.parentOrder
        calculation.residualOrder calculation.predictedCount := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext calculation)
      calculation calculation.selectedAnomalySelectedVacuaPhenomenon ()
        explanation
  exact obtains.2.2.2

/-- Structural explanation retains enough raw route data to establish it. -/
theorem
    structural_anomaly_selected_vacua_explanation_entails_established_vacua
    (calculation :
      AnomalySelectedVacuumCalculationModel
        AnomalySystem VacuumSystem Symmetry Regime)
    (explanation :
      context.DirectStructuralAnomalySelectedVacuaExplanationAt calculation) :
    context.EstablishedAnomalySelectedVacuaAt
      calculation.anomalySystem calculation.vacuumSystem
        calculation.regime calculation.symmetry
        calculation.anomalyOrder calculation.parentOrder
        calculation.residualOrder calculation.predictedCount := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context.applicable_route_establishes_anomaly_selected_vacua
      satisfies.2.2.2

theorem established_route_exposes_anomaly_restriction
    {anomalySystem : AnomalySystem}
    {vacuumSystem : VacuumSystem}
    {regime : Regime}
    {symmetry : Symmetry}
    {anomalyOrder parentOrder residualOrder predictedCount : Nat}
    (established :
      context.EstablishedAnomalySelectedVacuaAt
        anomalySystem vacuumSystem regime symmetry
          anomalyOrder parentOrder residualOrder predictedCount) :
    context.anomaly.EstablishedAnomalyRestrictedSymmetryAt
      (context.anomalyModelAt anomalySystem symmetry anomalyOrder) :=
  ⟨established.1.1, established.2.1⟩

theorem established_route_exposes_anomaly_route
    {anomalySystem : AnomalySystem}
    {vacuumSystem : VacuumSystem}
    {regime : Regime}
    {symmetry : Symmetry}
    {anomalyOrder parentOrder residualOrder predictedCount : Nat}
    (established :
      context.EstablishedAnomalySelectedVacuaAt
        anomalySystem vacuumSystem regime symmetry
          anomalyOrder parentOrder residualOrder predictedCount) :
    context.anomaly.AnomalyReductionRouteApplicableAt
      (context.anomalyModelAt anomalySystem symmetry anomalyOrder) :=
  context.anomaly.established_anomaly_reduction_exposes_complete_route
    (context.established_route_exposes_anomaly_restriction established)

theorem established_route_exposes_parent_selection
    {anomalySystem : AnomalySystem}
    {vacuumSystem : VacuumSystem}
    {regime : Regime}
    {symmetry : Symmetry}
    {anomalyOrder parentOrder residualOrder predictedCount : Nat}
    (established :
      context.EstablishedAnomalySelectedVacuaAt
        anomalySystem vacuumSystem regime symmetry
          anomalyOrder parentOrder residualOrder predictedCount) :
    context.ParentSymmetrySelectionCalculationAt
      anomalySystem vacuumSystem regime symmetry
        anomalyOrder parentOrder :=
  established.2.2.1

theorem established_route_exposes_parent_selection_bridge
    {anomalySystem : AnomalySystem}
    {vacuumSystem : VacuumSystem}
    {regime : Regime}
    {symmetry : Symmetry}
    {anomalyOrder parentOrder residualOrder predictedCount : Nat}
    (established :
      context.EstablishedAnomalySelectedVacuaAt
        anomalySystem vacuumSystem regime symmetry
          anomalyOrder parentOrder residualOrder predictedCount) :
    context.ParentSymmetrySelectionBridgeAt
      anomalySystem vacuumSystem regime symmetry
        anomalyOrder parentOrder residualOrder predictedCount := by
  have vacuumResult :
      context.vacua.EstablishedSymmetryBreakingPredictionAt
        (context.vacuumModelAt
          vacuumSystem regime parentOrder residualOrder predictedCount) :=
    ⟨established.1.2, established.2.2.2⟩
  have vacuumRoute :=
    context.vacua.established_prediction_exposes_complete_route vacuumResult
  intro _establishedAnomaly _selection
  exact ⟨vacuumRoute.2.1.1, vacuumRoute.2.1.2.2.1⟩

theorem established_route_exposes_selected_vacuum_semantics
    {anomalySystem : AnomalySystem}
    {vacuumSystem : VacuumSystem}
    {regime : Regime}
    {symmetry : Symmetry}
    {anomalyOrder parentOrder residualOrder predictedCount : Nat}
    (established :
      context.EstablishedAnomalySelectedVacuaAt
        anomalySystem vacuumSystem regime symmetry
          anomalyOrder parentOrder residualOrder predictedCount) :
    context.vacua.SelectedDiscreteSymmetryVacuumSemanticsAt
      (context.vacuumModelAt
        vacuumSystem regime parentOrder residualOrder predictedCount) :=
  established.1.2

theorem established_route_exposes_symmetry_counting_route
    {anomalySystem : AnomalySystem}
    {vacuumSystem : VacuumSystem}
    {regime : Regime}
    {symmetry : Symmetry}
    {anomalyOrder parentOrder residualOrder predictedCount : Nat}
    (established :
      context.EstablishedAnomalySelectedVacuaAt
        anomalySystem vacuumSystem regime symmetry
          anomalyOrder parentOrder residualOrder predictedCount) :
    context.vacua.SymmetryCountingRouteApplicableAt
      (context.vacuumModelAt
        vacuumSystem regime parentOrder residualOrder predictedCount) :=
  context.vacua.established_prediction_exposes_complete_route
    ⟨established.1.2, established.2.2.2⟩

theorem established_route_exposes_vacuum_prediction
    {anomalySystem : AnomalySystem}
    {vacuumSystem : VacuumSystem}
    {regime : Regime}
    {symmetry : Symmetry}
    {anomalyOrder parentOrder residualOrder predictedCount : Nat}
    (established :
      context.EstablishedAnomalySelectedVacuaAt
        anomalySystem vacuumSystem regime symmetry
          anomalyOrder parentOrder residualOrder predictedCount) :
    context.vacua.EstablishedSymmetryBreakingPredictionAt
      (context.vacuumModelAt
        vacuumSystem regime parentOrder residualOrder predictedCount) :=
  ⟨established.1.2, established.2.2.2⟩

theorem established_route_predicts_vacuum_multiplicity
    {anomalySystem : AnomalySystem}
    {vacuumSystem : VacuumSystem}
    {regime : Regime}
    {symmetry : Symmetry}
    {anomalyOrder parentOrder residualOrder predictedCount : Nat}
    (established :
      context.EstablishedAnomalySelectedVacuaAt
        anomalySystem vacuumSystem regime symmetry
          anomalyOrder parentOrder residualOrder predictedCount) :
    (context.vacuumModelAt
      vacuumSystem regime parentOrder residualOrder predictedCount).HasExactlyVacua :=
  context.vacua.established_prediction_predicts_vacuum_count
    (context.established_route_exposes_vacuum_prediction established)

/--
The composite route exposes the direct proper-subgroup, multiple-vacuum
content of its finite-symmetry child after exact model selection has been
consumed.
-/
theorem
    established_route_exhibits_nonvacuous_symmetry_breaking_prediction
    {anomalySystem : AnomalySystem}
    {vacuumSystem : VacuumSystem}
    {regime : Regime}
    {symmetry : Symmetry}
    {anomalyOrder parentOrder residualOrder predictedCount : Nat}
    (established :
      context.EstablishedAnomalySelectedVacuaAt
        anomalySystem vacuumSystem regime symmetry
          anomalyOrder parentOrder residualOrder predictedCount) :
    (context.vacuumModelAt
      vacuumSystem regime parentOrder residualOrder predictedCount)
        |>.NonvacuousSymmetryBreakingPredictionAt :=
  established.2.2.2

/--
The completed route has a direct composite endpoint, not merely the direct
endpoint of its finite-vacuum child. The anomaly child and selection
calculation remain visible in the proposition after the count is derived.
-/
theorem
    established_route_exhibits_nonvacuous_anomaly_selected_vacua
    {anomalySystem : AnomalySystem}
    {vacuumSystem : VacuumSystem}
    {regime : Regime}
    {symmetry : Symmetry}
    {anomalyOrder parentOrder residualOrder predictedCount : Nat}
    (established :
      context.EstablishedAnomalySelectedVacuaAt
        anomalySystem vacuumSystem regime symmetry
          anomalyOrder parentOrder residualOrder predictedCount) :
    context.NonvacuousAnomalySelectedVacuaAt
      anomalySystem vacuumSystem regime symmetry
        anomalyOrder parentOrder residualOrder predictedCount :=
  established.2

theorem established_route_exposes_complete_route
    {anomalySystem : AnomalySystem}
    {vacuumSystem : VacuumSystem}
    {regime : Regime}
    {symmetry : Symmetry}
    {anomalyOrder parentOrder residualOrder predictedCount : Nat}
    (established :
      context.EstablishedAnomalySelectedVacuaAt
        anomalySystem vacuumSystem regime symmetry
          anomalyOrder parentOrder residualOrder predictedCount) :
    context.AnomalySelectedVacuumRouteApplicableAt
      anomalySystem vacuumSystem regime symmetry
        anomalyOrder parentOrder residualOrder predictedCount := by
  have anomalyRoute :=
    context.established_route_exposes_anomaly_route established
  have selection :=
    context.established_route_exposes_parent_selection established
  have selectionBridge :=
    context.established_route_exposes_parent_selection_bridge established
  have vacuumRoute :=
    context.established_route_exposes_symmetry_counting_route established
  exact
    ⟨anomalyRoute, selection, selectionBridge,
      vacuumRoute.2.1.2.1, vacuumRoute.2.1.2.2.2,
      vacuumRoute.2.2.1, vacuumRoute.2.2.2.1,
      vacuumRoute.2.2.2.2.1, vacuumRoute.2.2.2.2.2,
      vacuumRoute.1⟩

theorem established_vacua_realize_every_shared_claim
    {anomalySystem : AnomalySystem}
    {vacuumSystem : VacuumSystem}
    {regime : Regime}
    {symmetry : Symmetry}
    {anomalyOrder parentOrder residualOrder predictedCount : Nat}
    (established :
      context.EstablishedAnomalySelectedVacuaAt
        anomalySystem vacuumSystem regime symmetry
          anomalyOrder parentOrder residualOrder predictedCount) :
    let calculation :=
      anomalySelectedVacuumCalculationModelAt
        anomalySystem vacuumSystem regime symmetry
        anomalyOrder parentOrder residualOrder predictedCount
    ∀ claim,
      context.AnomalySelectedVacuumClaimHoldsAt calculation claim := by
  dsimp only
  intro claim
  have anomalyResult :=
    context.established_route_exposes_anomaly_restriction established
  have anomalyClaims :=
    context.anomaly.established_anomaly_reduction_realizes_every_shared_claim
      anomalyResult
  have vacuumResult :=
    context.established_route_exposes_vacuum_prediction established
  have vacuumClaims :=
    context.vacua.established_prediction_realizes_every_shared_claim
      vacuumResult
  have compositeRoute :=
    context.established_route_exposes_complete_route established
  cases claim with
  | anomalyReductionRouteApplicable =>
      exact anomalyClaims .anomalyReductionRouteApplicable
  | establishedAnomalyRestrictedSymmetry => exact anomalyResult
  | parentSymmetrySelectionCalculation => exact compositeRoute.2.1
  | parentSymmetrySelectionBridge => exact compositeRoute.2.2.1
  | exactSelectedParentSymmetry =>
      exact vacuumClaims .exactLawSymmetry
  | parentSymmetryOrderCalculation =>
      exact vacuumClaims .parentSymmetryOrderCalculation
  | spontaneouslyBroken =>
      exact vacuumClaims .spontaneouslyBroken
  | residualSymmetryOrderCalculation =>
      exact vacuumClaims .residualSymmetryOrderCalculation
  | positiveResidualOrder =>
      exact vacuumClaims .positiveResidualOrder
  | properResidualOrder =>
      exact vacuumClaims .properResidualOrder
  | subgroupIndexCalculation =>
      exact vacuumClaims .subgroupIndexCalculation
  | cosetsRealizeVacua =>
      exact vacuumClaims .cosetsRealizeVacua
  | symmetryCountingRouteApplicable =>
      exact vacuumClaims .symmetryCountingRouteApplicable
  | anomalySelectedVacuumRouteApplicable => exact compositeRoute
  | exactVacuumCount => exact vacuumClaims .exactVacuumCount
  | multipleVacua => exact vacuumClaims .multipleVacua
  | establishedAnomalySelectedVacua => exact established
  | nonvacuousSymmetryBreakingPrediction =>
      exact established.2.2.2
  | nonvacuousAnomalySelectedVacua =>
      exact established.2

/--
Ground the selected composite model from the two already grounded parent
models and explicit paper-local composite interpretation. No anomaly,
selection, breaking, order, coset, or vacuum-count route premise is used.
-/
theorem theory_model_inputs_establish_grounding
    {AnomalyTheory : Type uAnomalyTheory}
    {VacuumTheory : Type uVacuumTheory}
    {AnomalyWorld : Type uAnomalyWorld}
    {VacuumWorld : Type uVacuumWorld}
    (interpretation :
      AnomalySelectedVacuumInterpretation
        AnomalyTheory VacuumTheory AnomalyWorld VacuumWorld
        AnomalySystem VacuumSystem Symmetry Regime)
    (anomalyTheory : AnomalyTheory) (vacuumTheory : VacuumTheory)
    (anomalyWorld : AnomalyWorld) (vacuumWorld : VacuumWorld)
    (anomalySystem : AnomalySystem) (vacuumSystem : VacuumSystem)
    (regime : Regime) (symmetry : Symmetry)
    (anomalyOrder parentOrder residualOrder predictedCount : Nat)
    (anomalyGrounding :
      context.anomaly.TheoryModelGroundingAt
        interpretation.anomalyInterpretation
        anomalyTheory anomalyWorld
        (context.anomalyModelAt anomalySystem symmetry anomalyOrder))
    (vacuumGrounding :
      context.vacua.TheoryModelGroundingAt
        interpretation.vacuumInterpretation
        vacuumTheory vacuumWorld
        (context.vacuumModelAt
          vacuumSystem regime parentOrder residualOrder predictedCount))
    (theoryUses :
      interpretation.theoriesUseAnomalySelectedVacuumModel
        anomalyTheory vacuumTheory
        (anomalySelectedVacuumCalculationModelAt
          anomalySystem vacuumSystem regime symmetry
          anomalyOrder parentOrder residualOrder predictedCount))
    (represents :
      interpretation.anomalySelectedVacuumModelRepresentsWorlds
        (anomalySelectedVacuumCalculationModelAt
          anomalySystem vacuumSystem regime symmetry
          anomalyOrder parentOrder residualOrder predictedCount)
        anomalyWorld vacuumWorld)
    (theoryTransfer :
      ∀ claim,
        context.AnomalySelectedVacuumClaimHoldsAt
            (anomalySelectedVacuumCalculationModelAt
              anomalySystem vacuumSystem regime symmetry
              anomalyOrder parentOrder residualOrder predictedCount)
            claim →
          interpretation.theoryClaim
            anomalyTheory vacuumTheory
            (anomalySelectedVacuumCalculationModelAt
              anomalySystem vacuumSystem regime symmetry
              anomalyOrder parentOrder residualOrder predictedCount)
            claim)
    (physicalTransfer :
      ∀ claim,
        context.AnomalySelectedVacuumClaimHoldsAt
            (anomalySelectedVacuumCalculationModelAt
              anomalySystem vacuumSystem regime symmetry
              anomalyOrder parentOrder residualOrder predictedCount)
            claim →
          interpretation.physicalClaim
            anomalyWorld vacuumWorld
            (anomalySelectedVacuumCalculationModelAt
              anomalySystem vacuumSystem regime symmetry
              anomalyOrder parentOrder residualOrder predictedCount)
            claim) :
    context.TheoryModelGroundingAt interpretation
      anomalyTheory vacuumTheory anomalyWorld vacuumWorld
      anomalySystem vacuumSystem regime symmetry
      anomalyOrder parentOrder residualOrder predictedCount := by
  let calculation :=
    anomalySelectedVacuumCalculationModelAt
      anomalySystem vacuumSystem regime symmetry
      anomalyOrder parentOrder residualOrder predictedCount
  let semantics :=
    context.toTheoryModelContext interpretation
      anomalySystem vacuumSystem regime symmetry
      anomalyOrder parentOrder residualOrder predictedCount
  change
    semantics.ModelConclusionsTransferToTheory
        calculation
        (anomalySelectedVacuumTheoryAt
          anomalyTheory vacuumTheory calculation) () ∧
      semantics.ModelConclusionsAreWorldSound
        calculation
        (anomalySelectedVacuumWorldAt
          anomalyWorld vacuumWorld calculation) ()
  constructor
  · constructor
    · exact
        ⟨rfl, rfl, anomalyGrounding.1, vacuumGrounding.1, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion⟩
  · constructor
    · exact
        ⟨rfl, rfl, anomalyGrounding.2, vacuumGrounding.2, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion⟩

theorem theory_model_grounding_exposes_selected_child_semantics
    {AnomalyTheory : Type uAnomalyTheory}
    {VacuumTheory : Type uVacuumTheory}
    {AnomalyWorld : Type uAnomalyWorld}
    {VacuumWorld : Type uVacuumWorld}
    {interpretation :
      AnomalySelectedVacuumInterpretation
        AnomalyTheory VacuumTheory AnomalyWorld VacuumWorld
        AnomalySystem VacuumSystem Symmetry Regime}
    {anomalyTheory : AnomalyTheory} {vacuumTheory : VacuumTheory}
    {anomalyWorld : AnomalyWorld} {vacuumWorld : VacuumWorld}
    {anomalySystem : AnomalySystem} {vacuumSystem : VacuumSystem}
    {regime : Regime} {symmetry : Symmetry}
    {anomalyOrder parentOrder residualOrder predictedCount : Nat}
    (grounding :
      context.TheoryModelGroundingAt interpretation
        anomalyTheory vacuumTheory anomalyWorld vacuumWorld
        anomalySystem vacuumSystem regime symmetry
        anomalyOrder parentOrder residualOrder predictedCount) :
    context.SelectedAnomalyVacuumSemanticsAt
      anomalySystem vacuumSystem regime symmetry
        anomalyOrder parentOrder residualOrder predictedCount := by
  have anomalyTransfer := grounding.1.1.2.2.1
  have vacuumTransfer := grounding.1.1.2.2.2.1
  exact ⟨anomalyTransfer.1.2.1, vacuumTransfer.1.2.1⟩

theorem established_vacua_and_grounding_establish_grounded_vacua
    {AnomalyTheory : Type uAnomalyTheory}
    {VacuumTheory : Type uVacuumTheory}
    {AnomalyWorld : Type uAnomalyWorld}
    {VacuumWorld : Type uVacuumWorld}
    {interpretation :
      AnomalySelectedVacuumInterpretation
        AnomalyTheory VacuumTheory AnomalyWorld VacuumWorld
        AnomalySystem VacuumSystem Symmetry Regime}
    {anomalyTheory : AnomalyTheory} {vacuumTheory : VacuumTheory}
    {anomalyWorld : AnomalyWorld} {vacuumWorld : VacuumWorld}
    {anomalySystem : AnomalySystem} {vacuumSystem : VacuumSystem}
    {regime : Regime} {symmetry : Symmetry}
    {anomalyOrder parentOrder residualOrder predictedCount : Nat}
    (established :
      context.EstablishedAnomalySelectedVacuaAt
        anomalySystem vacuumSystem regime symmetry
        anomalyOrder parentOrder residualOrder predictedCount)
    (grounding :
      context.TheoryModelGroundingAt interpretation
        anomalyTheory vacuumTheory anomalyWorld vacuumWorld
        anomalySystem vacuumSystem regime symmetry
        anomalyOrder parentOrder residualOrder predictedCount) :
    context.TheoryModelGroundedAnomalySelectedVacuaAt interpretation
      anomalyTheory vacuumTheory anomalyWorld vacuumWorld
      anomalySystem vacuumSystem regime symmetry
      anomalyOrder parentOrder residualOrder predictedCount :=
  ⟨established, grounding⟩

theorem grounded_vacua_expose_complete_technical_route
    {AnomalyTheory : Type uAnomalyTheory}
    {VacuumTheory : Type uVacuumTheory}
    {AnomalyWorld : Type uAnomalyWorld}
    {VacuumWorld : Type uVacuumWorld}
    {interpretation :
      AnomalySelectedVacuumInterpretation
        AnomalyTheory VacuumTheory AnomalyWorld VacuumWorld
        AnomalySystem VacuumSystem Symmetry Regime}
    {anomalyTheory : AnomalyTheory} {vacuumTheory : VacuumTheory}
    {anomalyWorld : AnomalyWorld} {vacuumWorld : VacuumWorld}
    {anomalySystem : AnomalySystem} {vacuumSystem : VacuumSystem}
    {regime : Regime} {symmetry : Symmetry}
    {anomalyOrder parentOrder residualOrder predictedCount : Nat}
    (grounded :
      context.TheoryModelGroundedAnomalySelectedVacuaAt interpretation
        anomalyTheory vacuumTheory anomalyWorld vacuumWorld
        anomalySystem vacuumSystem regime symmetry
        anomalyOrder parentOrder residualOrder predictedCount) :
    context.AnomalySelectedVacuumRouteApplicableAt
      anomalySystem vacuumSystem regime symmetry
      anomalyOrder parentOrder residualOrder predictedCount :=
  context.established_route_exposes_complete_route grounded.1

theorem grounded_vacua_expose_theory_and_world_bridges
    {AnomalyTheory : Type uAnomalyTheory}
    {VacuumTheory : Type uVacuumTheory}
    {AnomalyWorld : Type uAnomalyWorld}
    {VacuumWorld : Type uVacuumWorld}
    {interpretation :
      AnomalySelectedVacuumInterpretation
        AnomalyTheory VacuumTheory AnomalyWorld VacuumWorld
        AnomalySystem VacuumSystem Symmetry Regime}
    {anomalyTheory : AnomalyTheory} {vacuumTheory : VacuumTheory}
    {anomalyWorld : AnomalyWorld} {vacuumWorld : VacuumWorld}
    {anomalySystem : AnomalySystem} {vacuumSystem : VacuumSystem}
    {regime : Regime} {symmetry : Symmetry}
    {anomalyOrder parentOrder residualOrder predictedCount : Nat}
    (grounded :
      context.TheoryModelGroundedAnomalySelectedVacuaAt interpretation
        anomalyTheory vacuumTheory anomalyWorld vacuumWorld
        anomalySystem vacuumSystem regime symmetry
        anomalyOrder parentOrder residualOrder predictedCount) :
    context.TheoryModelGroundingAt interpretation
      anomalyTheory vacuumTheory anomalyWorld vacuumWorld
      anomalySystem vacuumSystem regime symmetry
      anomalyOrder parentOrder residualOrder predictedCount :=
  grounded.2

theorem grounded_vacua_expose_grounded_anomaly_restriction
    {AnomalyTheory : Type uAnomalyTheory}
    {VacuumTheory : Type uVacuumTheory}
    {AnomalyWorld : Type uAnomalyWorld}
    {VacuumWorld : Type uVacuumWorld}
    {interpretation :
      AnomalySelectedVacuumInterpretation
        AnomalyTheory VacuumTheory AnomalyWorld VacuumWorld
        AnomalySystem VacuumSystem Symmetry Regime}
    {anomalyTheory : AnomalyTheory} {vacuumTheory : VacuumTheory}
    {anomalyWorld : AnomalyWorld} {vacuumWorld : VacuumWorld}
    {anomalySystem : AnomalySystem} {vacuumSystem : VacuumSystem}
    {regime : Regime} {symmetry : Symmetry}
    {anomalyOrder parentOrder residualOrder predictedCount : Nat}
    (grounded :
      context.TheoryModelGroundedAnomalySelectedVacuaAt interpretation
        anomalyTheory vacuumTheory anomalyWorld vacuumWorld
        anomalySystem vacuumSystem regime symmetry
        anomalyOrder parentOrder residualOrder predictedCount) :
    context.anomaly.TheoryModelGroundedAnomalyRestrictedSymmetryAt
      interpretation.anomalyInterpretation
      anomalyTheory anomalyWorld
      (context.anomalyModelAt anomalySystem symmetry anomalyOrder) :=
  ⟨context.established_route_exposes_anomaly_restriction grounded.1,
    ⟨grounded.2.1.1.2.2.1, grounded.2.2.1.2.2.1⟩⟩

theorem grounded_vacua_expose_grounded_vacuum_prediction
    {AnomalyTheory : Type uAnomalyTheory}
    {VacuumTheory : Type uVacuumTheory}
    {AnomalyWorld : Type uAnomalyWorld}
    {VacuumWorld : Type uVacuumWorld}
    {interpretation :
      AnomalySelectedVacuumInterpretation
        AnomalyTheory VacuumTheory AnomalyWorld VacuumWorld
        AnomalySystem VacuumSystem Symmetry Regime}
    {anomalyTheory : AnomalyTheory} {vacuumTheory : VacuumTheory}
    {anomalyWorld : AnomalyWorld} {vacuumWorld : VacuumWorld}
    {anomalySystem : AnomalySystem} {vacuumSystem : VacuumSystem}
    {regime : Regime} {symmetry : Symmetry}
    {anomalyOrder parentOrder residualOrder predictedCount : Nat}
    (grounded :
      context.TheoryModelGroundedAnomalySelectedVacuaAt interpretation
        anomalyTheory vacuumTheory anomalyWorld vacuumWorld
        anomalySystem vacuumSystem regime symmetry
        anomalyOrder parentOrder residualOrder predictedCount) :
    context.vacua.TheoryModelGroundedSymmetryBreakingPredictionAt
      interpretation.vacuumInterpretation
      vacuumTheory vacuumWorld
      (context.vacuumModelAt
        vacuumSystem regime parentOrder residualOrder predictedCount) :=
  ⟨context.established_route_exposes_vacuum_prediction grounded.1,
    ⟨grounded.2.1.1.2.2.2.1, grounded.2.2.1.2.2.2.1⟩⟩

theorem grounded_vacua_expose_exact_vacuum_count
    {AnomalyTheory : Type uAnomalyTheory}
    {VacuumTheory : Type uVacuumTheory}
    {AnomalyWorld : Type uAnomalyWorld}
    {VacuumWorld : Type uVacuumWorld}
    {interpretation :
      AnomalySelectedVacuumInterpretation
        AnomalyTheory VacuumTheory AnomalyWorld VacuumWorld
        AnomalySystem VacuumSystem Symmetry Regime}
    {anomalyTheory : AnomalyTheory} {vacuumTheory : VacuumTheory}
    {anomalyWorld : AnomalyWorld} {vacuumWorld : VacuumWorld}
    {anomalySystem : AnomalySystem} {vacuumSystem : VacuumSystem}
    {regime : Regime} {symmetry : Symmetry}
    {anomalyOrder parentOrder residualOrder predictedCount : Nat}
    (grounded :
      context.TheoryModelGroundedAnomalySelectedVacuaAt interpretation
        anomalyTheory vacuumTheory anomalyWorld vacuumWorld
        anomalySystem vacuumSystem regime symmetry
        anomalyOrder parentOrder residualOrder predictedCount) :
    (context.vacuumModelAt
      vacuumSystem regime parentOrder residualOrder predictedCount).HasExactlyVacua :=
  context.established_route_predicts_vacuum_multiplicity grounded.1

theorem grounded_vacua_transfer_all_claims
    {AnomalyTheory : Type uAnomalyTheory}
    {VacuumTheory : Type uVacuumTheory}
    {AnomalyWorld : Type uAnomalyWorld}
    {VacuumWorld : Type uVacuumWorld}
    {interpretation :
      AnomalySelectedVacuumInterpretation
        AnomalyTheory VacuumTheory AnomalyWorld VacuumWorld
        AnomalySystem VacuumSystem Symmetry Regime}
    {anomalyTheory : AnomalyTheory} {vacuumTheory : VacuumTheory}
    {anomalyWorld : AnomalyWorld} {vacuumWorld : VacuumWorld}
    {anomalySystem : AnomalySystem} {vacuumSystem : VacuumSystem}
    {regime : Regime} {symmetry : Symmetry}
    {anomalyOrder parentOrder residualOrder predictedCount : Nat}
    (grounded :
      context.TheoryModelGroundedAnomalySelectedVacuaAt interpretation
        anomalyTheory vacuumTheory anomalyWorld vacuumWorld
        anomalySystem vacuumSystem regime symmetry
        anomalyOrder parentOrder residualOrder predictedCount) :
    let calculation :=
      anomalySelectedVacuumCalculationModelAt
        anomalySystem vacuumSystem regime symmetry
        anomalyOrder parentOrder residualOrder predictedCount
    ∀ claim,
      (context.toTheoryModelContext interpretation
        anomalySystem vacuumSystem regime symmetry
        anomalyOrder parentOrder residualOrder predictedCount
        |>.theoryEntails
          (anomalySelectedVacuumTheoryAt
            anomalyTheory vacuumTheory calculation)
          claim ()) ∧
        (context.toTheoryModelContext interpretation
        anomalySystem vacuumSystem regime symmetry
        anomalyOrder parentOrder residualOrder predictedCount
        |>.trueIn
          (anomalySelectedVacuumWorldAt
            anomalyWorld vacuumWorld calculation)
          claim ()) := by
  dsimp only
  intro claim
  let calculation :=
    anomalySelectedVacuumCalculationModelAt
      anomalySystem vacuumSystem regime symmetry
      anomalyOrder parentOrder residualOrder predictedCount
  have modelConclusion :
      context.toTheoryModelContext interpretation
        anomalySystem vacuumSystem regime symmetry
        anomalyOrder parentOrder residualOrder predictedCount
        |>.modelEntails calculation claim () :=
    context.established_vacua_realize_every_shared_claim
      grounded.1 claim
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation
          anomalySystem vacuumSystem regime symmetry
          anomalyOrder parentOrder residualOrder predictedCount)
        calculation
        (anomalySelectedVacuumTheoryAt
          anomalyTheory vacuumTheory calculation)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation
          anomalySystem vacuumSystem regime symmetry
          anomalyOrder parentOrder residualOrder predictedCount)
        calculation
        (anomalySelectedVacuumWorldAt
          anomalyWorld vacuumWorld calculation)
        claim () modelConclusion grounded.2.2⟩

/--
Source-sensitive composition retains independently selected anomaly and vacuum
models, their exact identity with the models used by the composite
calculation, the directly inhabited composite result, three separately sourced
explanations, and a further paper-local joining derivation.

The extra derivation is essential: an instanton-restricted chiral symmetry and
a finite vacuum count do not determine whether the parent symmetry is reused
unchanged under a conjectural gluino condensate, or restricted by a mass
deformation whose isolated vacua arise at monopole and dyon singularities.
-/
def SourceSensitiveAnomalySupportedVacuumSelectionAt
    (anomalyModel :
      AnomalyRestrictedSymmetryCalculationModel AnomalySystem Symmetry)
    (vacuumModel :
      DiscreteSymmetryVacuumCalculationModel VacuumSystem Regime)
    (calculation :
      AnomalySelectedVacuumCalculationModel
        AnomalySystem VacuumSystem Symmetry Regime)
    {AnomalyDerivation VacuumDerivation CompositeDerivation
      HandoffDerivation : Type uDerivation}
    (anomalySource : AnomalyDerivation)
    (anomalyObtains : AnomalyDerivation → Prop)
    (vacuumSource : VacuumDerivation)
    (vacuumObtains : VacuumDerivation → Prop)
    (compositeSource : CompositeDerivation)
    (compositeObtains : CompositeDerivation → Prop)
    (handoffSource : HandoffDerivation)
    (handoffObtains : HandoffDerivation → Prop) : Prop :=
  context.anomaly.SelectedAnomalyRestrictedSymmetrySemanticsAt
      anomalyModel ∧
    context.vacua.SelectedDiscreteSymmetryVacuumSemanticsAt vacuumModel ∧
      context.SelectedAnomalyVacuumSemanticsAt
          calculation.anomalySystem calculation.vacuumSystem
          calculation.regime calculation.symmetry
          calculation.anomalyOrder calculation.parentOrder
          calculation.residualOrder calculation.predictedCount ∧
        anomalyModel =
            context.anomalyModelAt
              calculation.anomalySystem calculation.symmetry
              calculation.anomalyOrder ∧
          vacuumModel =
              context.vacuumModelAt
                calculation.vacuumSystem calculation.regime
                calculation.parentOrder calculation.residualOrder
                calculation.predictedCount ∧
            context.NonvacuousAnomalySelectedVacuaAt
                calculation.anomalySystem calculation.vacuumSystem
                calculation.regime calculation.symmetry
                calculation.anomalyOrder calculation.parentOrder
                calculation.residualOrder calculation.predictedCount ∧
              (context.anomaly
                |>.DirectSourceStructuralAnomalyRestrictedSymmetryExplanationAt
                  anomalyModel anomalySource anomalyObtains) ∧
                (context.vacua
                  |>.DirectSourceStructuralFiniteVacuumMultiplicityExplanationAt
                    vacuumModel vacuumSource vacuumObtains) ∧
                  context.DirectSourceStructuralAnomalySelectedVacuaExplanationAt
                    calculation compositeSource compositeObtains ∧
                    handoffObtains handoffSource

/-- Three independent explanations require their additional source-local join. -/
theorem
    source_explanations_and_handoff_derivation_realize_source_sensitive_anomaly_selected_vacua
    {anomalyModel :
      AnomalyRestrictedSymmetryCalculationModel AnomalySystem Symmetry}
    {vacuumModel :
      DiscreteSymmetryVacuumCalculationModel VacuumSystem Regime}
    {calculation :
      AnomalySelectedVacuumCalculationModel
        AnomalySystem VacuumSystem Symmetry Regime}
    {AnomalyDerivation VacuumDerivation CompositeDerivation
      HandoffDerivation : Type uDerivation}
    (anomalySource : AnomalyDerivation)
    (anomalyObtains : AnomalyDerivation → Prop)
    (vacuumSource : VacuumDerivation)
    (vacuumObtains : VacuumDerivation → Prop)
    (compositeSource : CompositeDerivation)
    (compositeObtains : CompositeDerivation → Prop)
    (handoffSource : HandoffDerivation)
    (handoffObtains : HandoffDerivation → Prop)
    (selectedAnomaly :
      context.anomaly.SelectedAnomalyRestrictedSymmetrySemanticsAt
        anomalyModel)
    (selectedVacuum :
      context.vacua.SelectedDiscreteSymmetryVacuumSemanticsAt vacuumModel)
    (selectedComposite :
      context.SelectedAnomalyVacuumSemanticsAt
        calculation.anomalySystem calculation.vacuumSystem
        calculation.regime calculation.symmetry
        calculation.anomalyOrder calculation.parentOrder
        calculation.residualOrder calculation.predictedCount)
    (sameAnomaly :
      anomalyModel =
        context.anomalyModelAt
          calculation.anomalySystem calculation.symmetry
          calculation.anomalyOrder)
    (sameVacuum :
      vacuumModel =
        context.vacuumModelAt
          calculation.vacuumSystem calculation.regime
          calculation.parentOrder calculation.residualOrder
          calculation.predictedCount)
    (nonvacuous :
      context.NonvacuousAnomalySelectedVacuaAt
        calculation.anomalySystem calculation.vacuumSystem
        calculation.regime calculation.symmetry
        calculation.anomalyOrder calculation.parentOrder
        calculation.residualOrder calculation.predictedCount)
    (anomalyExplanation :
      context.anomaly
        |>.DirectSourceStructuralAnomalyRestrictedSymmetryExplanationAt
          anomalyModel anomalySource anomalyObtains)
    (vacuumExplanation :
      context.vacua
        |>.DirectSourceStructuralFiniteVacuumMultiplicityExplanationAt
          vacuumModel vacuumSource vacuumObtains)
    (compositeExplanation :
      context.DirectSourceStructuralAnomalySelectedVacuaExplanationAt
        calculation compositeSource compositeObtains)
    (handoff : handoffObtains handoffSource) :
    context.SourceSensitiveAnomalySupportedVacuumSelectionAt
      anomalyModel vacuumModel calculation
      anomalySource anomalyObtains vacuumSource vacuumObtains
      compositeSource compositeObtains handoffSource handoffObtains :=
  ⟨selectedAnomaly, selectedVacuum, selectedComposite,
    sameAnomaly, sameVacuum, nonvacuous, anomalyExplanation,
    vacuumExplanation, compositeExplanation, handoff⟩

/-- The quantum anomaly restriction retains its own original derivation. -/
theorem source_sensitive_anomaly_selected_vacua_exposes_anomaly_derivation
    {anomalyModel :
      AnomalyRestrictedSymmetryCalculationModel AnomalySystem Symmetry}
    {vacuumModel :
      DiscreteSymmetryVacuumCalculationModel VacuumSystem Regime}
    {calculation :
      AnomalySelectedVacuumCalculationModel
        AnomalySystem VacuumSystem Symmetry Regime}
    {AnomalyDerivation VacuumDerivation CompositeDerivation
      HandoffDerivation : Type uDerivation}
    {anomalySource : AnomalyDerivation}
    {anomalyObtains : AnomalyDerivation → Prop}
    {vacuumSource : VacuumDerivation}
    {vacuumObtains : VacuumDerivation → Prop}
    {compositeSource : CompositeDerivation}
    {compositeObtains : CompositeDerivation → Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation → Prop}
    (composition :
      context.SourceSensitiveAnomalySupportedVacuumSelectionAt
        anomalyModel vacuumModel calculation
        anomalySource anomalyObtains vacuumSource vacuumObtains
        compositeSource compositeObtains handoffSource handoffObtains) :
    anomalyObtains anomalySource := by
  rcases composition with
    ⟨_selectedAnomaly, _selectedVacuum, _selectedComposite,
      _sameAnomaly, _sameVacuum, _nonvacuous, explanation,
      _vacuumExplanation, _compositeExplanation, _handoff⟩
  exact
    context.anomaly
      |>.source_structural_anomaly_restricted_symmetry_explanation_exposes_derivation
        explanation

/-- The spontaneous breaking and vacuum count retain their own derivation. -/
theorem source_sensitive_anomaly_selected_vacua_exposes_vacuum_derivation
    {anomalyModel :
      AnomalyRestrictedSymmetryCalculationModel AnomalySystem Symmetry}
    {vacuumModel :
      DiscreteSymmetryVacuumCalculationModel VacuumSystem Regime}
    {calculation :
      AnomalySelectedVacuumCalculationModel
        AnomalySystem VacuumSystem Symmetry Regime}
    {AnomalyDerivation VacuumDerivation CompositeDerivation
      HandoffDerivation : Type uDerivation}
    {anomalySource : AnomalyDerivation}
    {anomalyObtains : AnomalyDerivation → Prop}
    {vacuumSource : VacuumDerivation}
    {vacuumObtains : VacuumDerivation → Prop}
    {compositeSource : CompositeDerivation}
    {compositeObtains : CompositeDerivation → Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation → Prop}
    (composition :
      context.SourceSensitiveAnomalySupportedVacuumSelectionAt
        anomalyModel vacuumModel calculation
        anomalySource anomalyObtains vacuumSource vacuumObtains
        compositeSource compositeObtains handoffSource handoffObtains) :
    vacuumObtains vacuumSource := by
  rcases composition with
    ⟨_selectedAnomaly, _selectedVacuum, _selectedComposite,
      _sameAnomaly, _sameVacuum, _nonvacuous, _anomalyExplanation,
      explanation, _compositeExplanation, _handoff⟩
  exact
    context.vacua
      |>.source_structural_finite_vacuum_multiplicity_explanation_exposes_derivation
        vacuumModel explanation

/-- The complete anomaly-to-vacuum route retains its own derivation. -/
theorem source_sensitive_anomaly_selected_vacua_exposes_composite_derivation
    {anomalyModel :
      AnomalyRestrictedSymmetryCalculationModel AnomalySystem Symmetry}
    {vacuumModel :
      DiscreteSymmetryVacuumCalculationModel VacuumSystem Regime}
    {calculation :
      AnomalySelectedVacuumCalculationModel
        AnomalySystem VacuumSystem Symmetry Regime}
    {AnomalyDerivation VacuumDerivation CompositeDerivation
      HandoffDerivation : Type uDerivation}
    {anomalySource : AnomalyDerivation}
    {anomalyObtains : AnomalyDerivation → Prop}
    {vacuumSource : VacuumDerivation}
    {vacuumObtains : VacuumDerivation → Prop}
    {compositeSource : CompositeDerivation}
    {compositeObtains : CompositeDerivation → Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation → Prop}
    (composition :
      context.SourceSensitiveAnomalySupportedVacuumSelectionAt
        anomalyModel vacuumModel calculation
        anomalySource anomalyObtains vacuumSource vacuumObtains
        compositeSource compositeObtains handoffSource handoffObtains) :
    compositeObtains compositeSource := by
  rcases composition with
    ⟨_selectedAnomaly, _selectedVacuum, _selectedComposite,
      _sameAnomaly, _sameVacuum, _nonvacuous, _anomalyExplanation,
      _vacuumExplanation, explanation, _handoff⟩
  exact
    context
      |>.source_structural_anomaly_selected_vacua_explanation_exposes_derivation
        calculation explanation

/-- Neither completed child nor the full route manufactures the missing join. -/
theorem source_sensitive_anomaly_selected_vacua_exposes_handoff_derivation
    {anomalyModel :
      AnomalyRestrictedSymmetryCalculationModel AnomalySystem Symmetry}
    {vacuumModel :
      DiscreteSymmetryVacuumCalculationModel VacuumSystem Regime}
    {calculation :
      AnomalySelectedVacuumCalculationModel
        AnomalySystem VacuumSystem Symmetry Regime}
    {AnomalyDerivation VacuumDerivation CompositeDerivation
      HandoffDerivation : Type uDerivation}
    {anomalySource : AnomalyDerivation}
    {anomalyObtains : AnomalyDerivation → Prop}
    {vacuumSource : VacuumDerivation}
    {vacuumObtains : VacuumDerivation → Prop}
    {compositeSource : CompositeDerivation}
    {compositeObtains : CompositeDerivation → Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation → Prop}
    (composition :
      context.SourceSensitiveAnomalySupportedVacuumSelectionAt
        anomalyModel vacuumModel calculation
        anomalySource anomalyObtains vacuumSource vacuumObtains
        compositeSource compositeObtains handoffSource handoffObtains) :
    handoffObtains handoffSource := by
  rcases composition with
    ⟨_selectedAnomaly, _selectedVacuum, _selectedComposite,
      _sameAnomaly, _sameVacuum, _nonvacuous, _anomalyExplanation,
      _vacuumExplanation, _compositeExplanation, handoff⟩
  exact handoff

/-- Historical provenance strengthens the directly inhabited composite result. -/
theorem source_sensitive_anomaly_selected_vacua_entails_nonvacuous_composition
    {anomalyModel :
      AnomalyRestrictedSymmetryCalculationModel AnomalySystem Symmetry}
    {vacuumModel :
      DiscreteSymmetryVacuumCalculationModel VacuumSystem Regime}
    {calculation :
      AnomalySelectedVacuumCalculationModel
        AnomalySystem VacuumSystem Symmetry Regime}
    {AnomalyDerivation VacuumDerivation CompositeDerivation
      HandoffDerivation : Type uDerivation}
    {anomalySource : AnomalyDerivation}
    {anomalyObtains : AnomalyDerivation → Prop}
    {vacuumSource : VacuumDerivation}
    {vacuumObtains : VacuumDerivation → Prop}
    {compositeSource : CompositeDerivation}
    {compositeObtains : CompositeDerivation → Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation → Prop}
    (composition :
      context.SourceSensitiveAnomalySupportedVacuumSelectionAt
        anomalyModel vacuumModel calculation
        anomalySource anomalyObtains vacuumSource vacuumObtains
        compositeSource compositeObtains handoffSource handoffObtains) :
    context.NonvacuousAnomalySelectedVacuaAt
      calculation.anomalySystem calculation.vacuumSystem
      calculation.regime calculation.symmetry
      calculation.anomalyOrder calculation.parentOrder
      calculation.residualOrder calculation.predictedCount := by
  rcases composition with
    ⟨_selectedAnomaly, _selectedVacuum, _selectedComposite,
      _sameAnomaly, _sameVacuum, nonvacuous, _anomalyExplanation,
      _vacuumExplanation, _compositeExplanation, _handoff⟩
  exact nonvacuous

/-- Both source-selected children retain their directly inhabited physics. -/
theorem source_sensitive_anomaly_selected_vacua_exposes_nonvacuous_children
    {anomalyModel :
      AnomalyRestrictedSymmetryCalculationModel AnomalySystem Symmetry}
    {vacuumModel :
      DiscreteSymmetryVacuumCalculationModel VacuumSystem Regime}
    {calculation :
      AnomalySelectedVacuumCalculationModel
        AnomalySystem VacuumSystem Symmetry Regime}
    {AnomalyDerivation VacuumDerivation CompositeDerivation
      HandoffDerivation : Type uDerivation}
    {anomalySource : AnomalyDerivation}
    {anomalyObtains : AnomalyDerivation → Prop}
    {vacuumSource : VacuumDerivation}
    {vacuumObtains : VacuumDerivation → Prop}
    {compositeSource : CompositeDerivation}
    {compositeObtains : CompositeDerivation → Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation → Prop}
    (composition :
      context.SourceSensitiveAnomalySupportedVacuumSelectionAt
        anomalyModel vacuumModel calculation
        anomalySource anomalyObtains vacuumSource vacuumObtains
        compositeSource compositeObtains handoffSource handoffObtains) :
    anomalyModel.NonvacuousAnomalyRestrictedSymmetryAt ∧
      vacuumModel.NonvacuousSymmetryBreakingPredictionAt := by
  rcases composition with
    ⟨_selectedAnomaly, _selectedVacuum, _selectedComposite,
      rfl, rfl, nonvacuous, _anomalyExplanation,
      _vacuumExplanation, _compositeExplanation, _handoff⟩
  exact ⟨nonvacuous.1, nonvacuous.2.2⟩

/-- Source-sensitive composition preserves the actual systems and finite orders. -/
theorem
    source_sensitive_anomaly_selected_vacua_retains_systems_orders_and_parent_selection
    {anomalyModel :
      AnomalyRestrictedSymmetryCalculationModel AnomalySystem Symmetry}
    {vacuumModel :
      DiscreteSymmetryVacuumCalculationModel VacuumSystem Regime}
    {calculation :
      AnomalySelectedVacuumCalculationModel
        AnomalySystem VacuumSystem Symmetry Regime}
    {AnomalyDerivation VacuumDerivation CompositeDerivation
      HandoffDerivation : Type uDerivation}
    {anomalySource : AnomalyDerivation}
    {anomalyObtains : AnomalyDerivation → Prop}
    {vacuumSource : VacuumDerivation}
    {vacuumObtains : VacuumDerivation → Prop}
    {compositeSource : CompositeDerivation}
    {compositeObtains : CompositeDerivation → Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation → Prop}
    (composition :
      context.SourceSensitiveAnomalySupportedVacuumSelectionAt
        anomalyModel vacuumModel calculation
        anomalySource anomalyObtains vacuumSource vacuumObtains
        compositeSource compositeObtains handoffSource handoffObtains) :
    anomalyModel.system = calculation.anomalySystem ∧
      anomalyModel.symmetry = calculation.symmetry ∧
        anomalyModel.order = calculation.anomalyOrder ∧
          vacuumModel.system = calculation.vacuumSystem ∧
            vacuumModel.regime = calculation.regime ∧
              vacuumModel.parentOrder = calculation.parentOrder ∧
                vacuumModel.residualOrder = calculation.residualOrder ∧
                  vacuumModel.predictedCount = calculation.predictedCount ∧
                    context.ParentSymmetrySelectionCalculationAt
                      calculation.anomalySystem calculation.vacuumSystem
                      calculation.regime calculation.symmetry
                      calculation.anomalyOrder calculation.parentOrder := by
  rcases composition with
    ⟨_selectedAnomaly, _selectedVacuum, _selectedComposite,
      rfl, rfl, nonvacuous, _anomalyExplanation,
      _vacuumExplanation, _compositeExplanation, _handoff⟩
  exact
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, nonvacuous.2.1⟩

namespace Countermodels

def exactAnomalyWithoutParentBridge :
    AnomalySelectedVacuumContext Unit Unit Unit Unit where
  anomaly :=
    { currentAnomaly :=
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
      anomalyCoefficient := fun _ _ => 4
      selectedNontrivialAnomalySector := fun _ _ => True
      candidateSubgroupPreservesQuantumMeasure := fun _ _ _ => True
      largerSubgroupsObstructedByAnomalyPhase := fun _ _ _ => True
      residualSubgroupOrder := fun _ _ => 4
      exactFiniteQuantumSymmetry := fun _ _ order => order = 4 }
  vacua :=
    { selectedSystem := ()
      selectedRegime := ()
      selectedParentOrder := 4
      selectedResidualOrder := 2
      selectedPredictedCount := 2
      exactLawSymmetry := fun _ _ => False
      spontaneouslyBroken := fun _ _ => False
      parentSymmetryOrder := fun _ _ => 4
      residualSymmetryOrder := fun _ _ => 2
      vacuumCount := fun _ _ => 2
      independentlyCalculatedVacuumCount := fun _ _ _ => False }
  parentSymmetrySelection := fun _ _ _ _ _ _ => True

theorem exact_anomaly_and_selection_do_not_supply_parent_bridge :
    exactAnomalyWithoutParentBridge.anomaly.EstablishedAnomalyRestrictedSymmetryAt
        (exactAnomalyWithoutParentBridge.anomalyModelAt () () 4) ∧
      exactAnomalyWithoutParentBridge.ParentSymmetrySelectionCalculationAt
        () () () () 4 4 ∧
      ¬exactAnomalyWithoutParentBridge.ParentSymmetrySelectionBridgeAt
        () () () () 4 4 2 2 := by
  have establishedAnomaly :
      exactAnomalyWithoutParentBridge.anomaly
        |>.EstablishedAnomalyRestrictedSymmetryAt
          (exactAnomalyWithoutParentBridge.anomalyModelAt () () 4) :=
    let currentRoute :
        exactAnomalyWithoutParentBridge.anomaly.currentAnomaly
          |>.CurrentAnomalyRouteApplicableAt
            (exactAnomalyWithoutParentBridge.anomaly.currentAnomalyModelAt
              () ()) :=
      ⟨rfl, ⟨⟨trivial, trivial, trivial⟩, trivial,
        (fun _ => id), fun _ => trivial⟩⟩
    exactAnomalyWithoutParentBridge.anomaly
      |>.applicable_route_establishes_exact_finite_quantum_symmetry
        ⟨rfl, currentRoute, rfl, trivial, rfl,
          by norm_num [anomalyModelAt, AnomalyRestrictedSymmetryContext.modelAt],
          trivial, trivial,
          fun _ _ _ _ _ _ _ => rfl⟩
  refine
    ⟨establishedAnomaly, trivial, ?_⟩
  intro bridge
  exact (bridge establishedAnomaly trivial).1

def selectedParentWithoutBreaking :
    AnomalySelectedVacuumContext Unit Unit Unit Unit where
  anomaly := exactAnomalyWithoutParentBridge.anomaly
  vacua :=
    { selectedSystem := ()
      selectedRegime := ()
      selectedParentOrder := 4
      selectedResidualOrder := 2
      selectedPredictedCount := 2
      exactLawSymmetry := fun _ _ => True
      spontaneouslyBroken := fun _ _ => False
      parentSymmetryOrder := fun _ _ => 4
      residualSymmetryOrder := fun _ _ => 2
      vacuumCount := fun _ _ => 2
      independentlyCalculatedVacuumCount := fun _ _ _ => False }
  parentSymmetrySelection := fun _ _ _ _ anomalyOrder parentOrder =>
    anomalyOrder = 4 ∧ parentOrder = 4

theorem selected_exact_parent_does_not_imply_spontaneous_breaking :
    selectedParentWithoutBreaking.vacua.exactLawSymmetry () () ∧
      selectedParentWithoutBreaking.vacua.parentSymmetryOrder () () = 4 ∧
      ¬selectedParentWithoutBreaking.vacua.spontaneouslyBroken () () :=
  ⟨trivial, rfl, id⟩

def brokenWithoutCosetBridge :
    AnomalySelectedVacuumContext Unit Unit Unit Unit where
  anomaly := exactAnomalyWithoutParentBridge.anomaly
  vacua :=
    { selectedSystem := ()
      selectedRegime := ()
      selectedParentOrder := 4
      selectedResidualOrder := 2
      selectedPredictedCount := 2
      exactLawSymmetry := fun _ _ => True
      spontaneouslyBroken := fun _ _ => True
      parentSymmetryOrder := fun _ _ => 4
      residualSymmetryOrder := fun _ _ => 2
      vacuumCount := fun _ _ => 1
      independentlyCalculatedVacuumCount := fun _ _ _ => False }
  parentSymmetrySelection := fun _ _ _ _ anomalyOrder parentOrder =>
    anomalyOrder = 4 ∧ parentOrder = 4

theorem anomaly_parent_and_breaking_do_not_supply_vacuum_count :
    brokenWithoutCosetBridge.vacua.FiniteBreakingPatternAt
        (brokenWithoutCosetBridge.vacuumModelAt () () 4 2 2) ∧
      ¬brokenWithoutCosetBridge.vacua.CosetsRealizeVacuaAt
        (brokenWithoutCosetBridge.vacuumModelAt () () 4 2 2) ∧
      ¬brokenWithoutCosetBridge.vacua.HasExactlyVacuaAt
        (brokenWithoutCosetBridge.vacuumModelAt () () 4 2 2) :=
  ⟨⟨trivial, trivial, rfl, rfl⟩,
    by norm_num [
      DiscreteSymmetryVacuumContext.CosetsRealizeVacuaAt,
      DiscreteSymmetryVacuumCalculationModel.CosetsRealizeVacua,
      vacuumModelAt, DiscreteSymmetryVacuumContext.modelAt,
      brokenWithoutCosetBridge],
    by norm_num [
      DiscreteSymmetryVacuumContext.HasExactlyVacuaAt,
      DiscreteSymmetryVacuumCalculationModel.HasExactlyVacua,
      vacuumModelAt, DiscreteSymmetryVacuumContext.modelAt,
      brokenWithoutCosetBridge]⟩

def countedVacuaWithoutAnomaly :
    AnomalySelectedVacuumContext Unit Unit Unit Unit where
  anomaly :=
    { exactAnomalyWithoutParentBridge.anomaly with
      currentAnomaly :=
        { exactAnomalyWithoutParentBridge.anomaly.currentAnomaly with
          selectedPhysicalSystem := fun _ => False } }
  vacua :=
    { selectedSystem := ()
      selectedRegime := ()
      selectedParentOrder := 4
      selectedResidualOrder := 2
      selectedPredictedCount := 2
      exactLawSymmetry := fun _ _ => True
      spontaneouslyBroken := fun _ _ => True
      parentSymmetryOrder := fun _ _ => 4
      residualSymmetryOrder := fun _ _ => 2
      vacuumCount := fun _ _ => 2
      independentlyCalculatedVacuumCount := fun _ _ _ => False }
  parentSymmetrySelection := fun _ _ _ _ _ _ => False

theorem correct_vacuum_count_does_not_reconstruct_anomaly_route :
    countedVacuaWithoutAnomaly.vacua.HasExactlyVacuaAt
        (countedVacuaWithoutAnomaly.vacuumModelAt () () 4 2 2) ∧
      ¬countedVacuaWithoutAnomaly.AnomalySelectedVacuumRouteApplicableAt
        () () () () 4 4 2 2 := by
  refine ⟨rfl, ?_⟩
  intro applicable
  exact applicable.1.2.1.2.1.1

/--
A proper two-vacuum prediction can hold while the anomaly child is physically
inactive. The new direct composite endpoint therefore cannot collapse to the
finite-vacuum child endpoint.
-/
theorem
    nonvacuous_vacuum_prediction_without_anomaly_is_not_anomaly_selected :
    ((countedVacuaWithoutAnomaly.vacuumModelAt () () 4 2 2)
        |>.NonvacuousSymmetryBreakingPredictionAt) ∧
      ¬countedVacuaWithoutAnomaly.NonvacuousAnomalySelectedVacuaAt
        () () () () 4 4 2 2 := by
  constructor
  · norm_num [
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
      vacuumModelAt, DiscreteSymmetryVacuumContext.modelAt,
      countedVacuaWithoutAnomaly]
  · intro direct
    have anomaly := direct.1
    have selectedPhysical :=
      anomaly.2.2.1.1.1
    simp [
      anomalyModelAt, AnomalyRestrictedSymmetryContext.modelAt,
      AnomalyRestrictedSymmetryContext.currentAnomalyModelAt,
      QuantumCurrentAnomalyContext.modelAt,
      countedVacuaWithoutAnomaly, exactAnomalyWithoutParentBridge] at selectedPhysical

theorem vacuous_parent_bridge_without_anomaly_or_selection_is_not_applicable :
    countedVacuaWithoutAnomaly.ParentSymmetrySelectionBridgeAt
        () () () () 4 4 2 2 ∧
      ¬countedVacuaWithoutAnomaly.ParentSymmetrySelectionCalculationAt
          () () () () 4 4 ∧
        ¬(countedVacuaWithoutAnomaly.anomaly
          |>.AnomalyReductionRouteApplicableAt
            (countedVacuaWithoutAnomaly.anomalyModelAt () () 4)) ∧
          ¬countedVacuaWithoutAnomaly.AnomalySelectedVacuumRouteApplicableAt
              () () () () 4 4 2 2 ∧
            ¬countedVacuaWithoutAnomaly.EstablishedAnomalySelectedVacuaAt
              () () () () 4 4 2 2 := by
  have bridge :
      countedVacuaWithoutAnomaly.ParentSymmetrySelectionBridgeAt
        () () () () 4 4 2 2 := by
    intro _established selection
    exact False.elim selection
  have noSelection :
      ¬countedVacuaWithoutAnomaly.ParentSymmetrySelectionCalculationAt
        () () () () 4 4 :=
    id
  have noAnomalyRoute :
      ¬(countedVacuaWithoutAnomaly.anomaly
        |>.AnomalyReductionRouteApplicableAt
          (countedVacuaWithoutAnomaly.anomalyModelAt () () 4)) := by
    intro anomalyRoute
    exact anomalyRoute.2.1.2.1.1
  have noCompositeRoute :
      ¬countedVacuaWithoutAnomaly.AnomalySelectedVacuumRouteApplicableAt
        () () () () 4 4 2 2 := by
    intro applicable
    exact noAnomalyRoute applicable.1
  exact
    ⟨bridge, noSelection, noAnomalyRoute, noCompositeRoute,
      fun established => noSelection established.2.2.1⟩

inductive CompositeAnomalyTheory where
  | selected

inductive CompositeVacuumTheory where
  | selected

inductive CompositeAnomalyWorld where
  | selected

inductive CompositeVacuumWorld where
  | selected

def allCompositeCurrentAnomalyClaimsTrue :
    QuantumCurrentAnomalyInterpretation
      CompositeAnomalyTheory CompositeAnomalyWorld Unit Unit where
  theoryUsesQuantumCurrentAnomalyModel := fun _ _ => True
  quantumCurrentAnomalyModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def allCompositeRestrictedAnomalyClaimsTrue :
    AnomalyRestrictedSymmetryInterpretation
      CompositeAnomalyTheory CompositeAnomalyWorld Unit Unit where
  currentAnomalyInterpretation := allCompositeCurrentAnomalyClaimsTrue
  theoryUsesAnomalyRestrictedSymmetryModel := fun _ _ => True
  anomalyRestrictedSymmetryModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def allCompositeVacuumClaimsTrue :
    DiscreteSymmetryVacuumInterpretation
      CompositeVacuumTheory CompositeVacuumWorld Unit Unit where
  theoryUsesDiscreteSymmetryVacuumModel := fun _ _ => True
  discreteSymmetryVacuumModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def validCompositeVacuumRoute :
    AnomalySelectedVacuumContext Unit Unit Unit Unit where
  anomaly := exactAnomalyWithoutParentBridge.anomaly
  vacua :=
    { selectedSystem := ()
      selectedRegime := ()
      selectedParentOrder := 4
      selectedResidualOrder := 2
      selectedPredictedCount := 2
      exactLawSymmetry := fun _ _ => True
      spontaneouslyBroken := fun _ _ => True
      parentSymmetryOrder := fun _ _ => 4
      residualSymmetryOrder := fun _ _ => 2
      vacuumCount := fun _ _ => 2
      independentlyCalculatedVacuumCount := fun _ _ _ => False }
  parentSymmetrySelection := fun _ _ _ _ anomalyOrder parentOrder =>
    anomalyOrder = 4 ∧ parentOrder = 4

def theoryRejectsEstablishedComposite :
    AnomalySelectedVacuumInterpretation
      CompositeAnomalyTheory CompositeVacuumTheory
      CompositeAnomalyWorld CompositeVacuumWorld
      Unit Unit Unit Unit where
  anomalyInterpretation := allCompositeRestrictedAnomalyClaimsTrue
  vacuumInterpretation := allCompositeVacuumClaimsTrue
  theoriesUseAnomalySelectedVacuumModel := fun _ _ _ => True
  anomalySelectedVacuumModelRepresentsWorlds := fun _ _ _ => True
  theoryClaim := fun _ _ _ claim =>
    claim ≠ .establishedAnomalySelectedVacua
  physicalClaim := fun _ _ _ _ => True

theorem established_composite_vacua_do_not_supply_theory_model_grounding :
    validCompositeVacuumRoute.EstablishedAnomalySelectedVacuaAt
        () () () () 4 4 2 2 ∧
      ¬validCompositeVacuumRoute.TheoryModelGroundingAt
        theoryRejectsEstablishedComposite
        .selected .selected .selected .selected
        () () () () 4 4 2 2 := by
  have currentRoute :
      validCompositeVacuumRoute.anomaly.currentAnomaly
        |>.CurrentAnomalyRouteApplicableAt
          (validCompositeVacuumRoute.anomaly.currentAnomalyModelAt () ()) :=
    ⟨rfl, ⟨⟨trivial, trivial, trivial⟩, trivial,
      (fun _ => id), fun _ => trivial⟩⟩
  have anomalyRoute :
      validCompositeVacuumRoute.anomaly
        |>.AnomalyReductionRouteApplicableAt
          (validCompositeVacuumRoute.anomalyModelAt () () 4) :=
    ⟨rfl, currentRoute, rfl, trivial, rfl,
      by norm_num [anomalyModelAt, AnomalyRestrictedSymmetryContext.modelAt],
      trivial, trivial,
      fun _ _ _ _ _ _ _ => rfl⟩
  have selection :
      validCompositeVacuumRoute.ParentSymmetrySelectionCalculationAt
        () () () () 4 4 :=
    ⟨rfl, rfl⟩
  have selectionBridge :
      validCompositeVacuumRoute.ParentSymmetrySelectionBridgeAt
        () () () () 4 4 2 2 := by
    intro _ _
    exact ⟨trivial, rfl⟩
  have applicable :
      validCompositeVacuumRoute.AnomalySelectedVacuumRouteApplicableAt
        () () () () 4 4 2 2 :=
    ⟨anomalyRoute, selection, selectionBridge, trivial, rfl,
      by norm_num,
      by norm_num [
        DiscreteSymmetryVacuumCalculationModel.ProperResidualOrder,
        vacuumModelAt, DiscreteSymmetryVacuumContext.modelAt,
        validCompositeVacuumRoute],
      by norm_num,
      by norm_num [
        DiscreteSymmetryVacuumContext.CosetsRealizeVacuaAt,
        DiscreteSymmetryVacuumCalculationModel.CosetsRealizeVacua,
        vacuumModelAt, DiscreteSymmetryVacuumContext.modelAt,
        validCompositeVacuumRoute], rfl⟩
  have established :=
    validCompositeVacuumRoute
      |>.applicable_route_establishes_anomaly_selected_vacua applicable
  refine ⟨established, ?_⟩
  intro grounding
  have transferred :=
    grounding.1.2
      AnomalySelectedVacuumClaim.establishedAnomalySelectedVacua
      established
  exact transferred.2 rfl

/--
The finite complete route is also a direct witness for the composite
nonvacuous endpoint, not only for its child vacuum-counting endpoint.
-/
theorem valid_composite_route_exhibits_nonvacuous_anomaly_selected_vacua :
    validCompositeVacuumRoute.NonvacuousAnomalySelectedVacuaAt
      () () () () 4 4 2 2 :=
  validCompositeVacuumRoute
    |>.established_route_exhibits_nonvacuous_anomaly_selected_vacua
      established_composite_vacua_do_not_supply_theory_model_grounding.1

/-- The proof-free selected calculation for the finite composite witness. -/
def validCompositeCalculation :
    AnomalySelectedVacuumCalculationModel Unit Unit Unit Unit :=
  anomalySelectedVacuumCalculationModelAt () () () () 4 4 2 2

theorem valid_composite_route_realizes_structural_explanation :
    validCompositeVacuumRoute
      |>.DirectStructuralAnomalySelectedVacuaExplanationAt
        validCompositeCalculation := by
  apply
    validCompositeVacuumRoute
      |>.applicable_route_realizes_structural_anomaly_selected_vacua_explanation
        validCompositeCalculation
  exact
    validCompositeVacuumRoute
      |>.established_route_exposes_complete_route
        established_composite_vacua_do_not_supply_theory_model_grounding.1

/-!
An established composite route and ordinary explanation do not manufacture
the paper-local anomaly-to-vacuum derivation that produced them.
-/
theorem
    valid_composite_route_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    validCompositeVacuumRoute.EstablishedAnomalySelectedVacuaAt
        () () () () 4 4 2 2 ∧
      validCompositeVacuumRoute.AnomalySelectedVacuumRouteApplicableAt
        () () () () 4 4 2 2 ∧
        (validCompositeVacuumRoute
          |>.DirectStructuralAnomalySelectedVacuaExplanationAt
            validCompositeCalculation) ∧
          ¬(validCompositeVacuumRoute
            |>.DirectSourceStructuralAnomalySelectedVacuaExplanationAt
              validCompositeCalculation () (fun _ : Unit => False)) := by
  have established :=
    established_composite_vacua_do_not_supply_theory_model_grounding.1
  have route :=
    validCompositeVacuumRoute
      |>.established_route_exposes_complete_route established
  have ordinary :=
    validCompositeVacuumRoute
      |>.applicable_route_realizes_structural_anomaly_selected_vacua_explanation
        validCompositeCalculation route
  refine ⟨established, route, ordinary, ?_⟩
  intro sourced
  exact
    validCompositeVacuumRoute
      |>.source_structural_anomaly_selected_vacua_explanation_exposes_derivation
        validCompositeCalculation sourced

def directOutputsAtUnselectedAnomalyOrderContext :
    AnomalySelectedVacuumContext Unit Unit Unit Unit :=
  { validCompositeVacuumRoute with
      anomaly := { validCompositeVacuumRoute.anomaly with selectedOrder := 5 } }

def allCompositeClaimsTrue :
    AnomalySelectedVacuumInterpretation
      CompositeAnomalyTheory CompositeVacuumTheory
      CompositeAnomalyWorld CompositeVacuumWorld
      Unit Unit Unit Unit where
  anomalyInterpretation := allCompositeRestrictedAnomalyClaimsTrue
  vacuumInterpretation := allCompositeVacuumClaimsTrue
  theoriesUseAnomalySelectedVacuumModel := fun _ _ _ => True
  anomalySelectedVacuumModelRepresentsWorlds := fun _ _ _ => True
  theoryClaim := fun _ _ _ _ => True
  physicalClaim := fun _ _ _ _ => True

theorem direct_composite_outputs_without_child_selection_cannot_ground :
    (directOutputsAtUnselectedAnomalyOrderContext
        |>.NonvacuousAnomalySelectedVacuaAt
          () () () () 4 4 2 2) ∧
      (¬(directOutputsAtUnselectedAnomalyOrderContext
        |>.SelectedAnomalyVacuumSemanticsAt
          () () () () 4 4 2 2)) ∧
      (¬(directOutputsAtUnselectedAnomalyOrderContext
        |>.EstablishedAnomalySelectedVacuaAt
          () () () () 4 4 2 2)) ∧
        ¬directOutputsAtUnselectedAnomalyOrderContext.TheoryModelGroundingAt
          allCompositeClaimsTrue
          .selected .selected .selected .selected
          () () () () 4 4 2 2 := by
  have direct :
      directOutputsAtUnselectedAnomalyOrderContext
        |>.NonvacuousAnomalySelectedVacuaAt
          () () () () 4 4 2 2 := by
    simpa [directOutputsAtUnselectedAnomalyOrderContext] using
      valid_composite_route_exhibits_nonvacuous_anomaly_selected_vacua
  have unselected :
      ¬(directOutputsAtUnselectedAnomalyOrderContext
        |>.SelectedAnomalyVacuumSemanticsAt
          () () () () 4 4 2 2) := by
    intro selected
    have orderEquality :=
      congrArg
        (fun model :
          AnomalyRestrictedSymmetryCalculationModel Unit Unit => model.order)
        selected.1
    norm_num [SelectedAnomalyVacuumSemanticsAt,
      AnomalyRestrictedSymmetryContext.SelectedAnomalyRestrictedSymmetrySemanticsAt,
      AnomalyRestrictedSymmetryContext.selectedModel,
      anomalyModelAt, AnomalyRestrictedSymmetryContext.modelAt,
      directOutputsAtUnselectedAnomalyOrderContext] at orderEquality
  refine ⟨direct, unselected, (fun established => unselected established.1), ?_⟩
  intro grounding
  exact unselected
    (directOutputsAtUnselectedAnomalyOrderContext
      |>.theory_model_grounding_exposes_selected_child_semantics grounding)

def selectedParentCurrentModelGrounding :
    selectedParentWithoutBreaking.anomaly.currentAnomaly
      |>.TheoryModelGroundingAt
        allCompositeCurrentAnomalyClaimsTrue
        .selected .selected
        (selectedParentWithoutBreaking.anomaly.currentAnomalyModelAt () ()) := by
  apply
    selectedParentWithoutBreaking.anomaly.currentAnomaly
      |>.theory_model_inputs_establish_grounding
        allCompositeCurrentAnomalyClaimsTrue
        .selected .selected
        (selectedParentWithoutBreaking.anomaly.currentAnomalyModelAt () ())
  · exact ⟨rfl, ⟨trivial, trivial, trivial⟩⟩
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

def selectedParentAnomalyModelGrounding :
    selectedParentWithoutBreaking.anomaly.TheoryModelGroundingAt
      allCompositeRestrictedAnomalyClaimsTrue
      .selected .selected
      (selectedParentWithoutBreaking.anomalyModelAt () () 4) := by
  apply
    selectedParentWithoutBreaking.anomaly
      |>.theory_model_inputs_establish_grounding
        allCompositeRestrictedAnomalyClaimsTrue
        .selected .selected
        (selectedParentWithoutBreaking.anomalyModelAt () () 4)
        rfl selectedParentCurrentModelGrounding
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

def selectedParentVacuumModelGrounding :
    selectedParentWithoutBreaking.vacua.TheoryModelGroundingAt
      allCompositeVacuumClaimsTrue
      .selected .selected
      (selectedParentWithoutBreaking.vacuumModelAt () () 4 2 2) := by
  apply
    selectedParentWithoutBreaking.vacua
      |>.theory_model_inputs_establish_grounding
        allCompositeVacuumClaimsTrue .selected .selected
        (selectedParentWithoutBreaking.vacuumModelAt () () 4 2 2)
        rfl
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

def selectedCompositeModelGroundingWithoutVacuumRoute :
    selectedParentWithoutBreaking.TheoryModelGroundingAt
      allCompositeClaimsTrue
      .selected .selected .selected .selected
      () () () () 4 4 2 2 := by
  apply
    selectedParentWithoutBreaking.theory_model_inputs_establish_grounding
      allCompositeClaimsTrue
      .selected .selected .selected .selected
      () () () () 4 4 2 2
      selectedParentAnomalyModelGrounding
      selectedParentVacuumModelGrounding
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_anomaly_selected_vacuum_route :
    selectedParentWithoutBreaking.TheoryModelGroundingAt
        allCompositeClaimsTrue
        .selected .selected .selected .selected
        () () () () 4 4 2 2 ∧
      ¬selectedParentWithoutBreaking.AnomalySelectedVacuumRouteApplicableAt
        () () () () 4 4 2 2 := by
  refine ⟨selectedCompositeModelGroundingWithoutVacuumRoute, ?_⟩
  intro route
  exact selected_exact_parent_does_not_imply_spontaneous_breaking.2.2
    route.2.2.2.1

theorem theory_and_world_composite_claims_do_not_reconstruct_route :
    let calculation :=
      anomalySelectedVacuumCalculationModelAt
        () () () () 4 4 2 2
    let semantic :=
      countedVacuaWithoutAnomaly.toTheoryModelContext
        allCompositeClaimsTrue () () () () 4 4 2 2
    semantic.theoryEntails
        (anomalySelectedVacuumTheoryAt
          CompositeAnomalyTheory.selected
          CompositeVacuumTheory.selected calculation)
        .establishedAnomalySelectedVacua () ∧
      semantic.trueIn
          (anomalySelectedVacuumWorldAt
            CompositeAnomalyWorld.selected
            CompositeVacuumWorld.selected calculation)
          .establishedAnomalySelectedVacua () ∧
        ¬countedVacuaWithoutAnomaly.AnomalySelectedVacuumRouteApplicableAt
          () () () () 4 4 2 2 := by
  dsimp
  exact
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩,
      correct_vacuum_count_does_not_reconstruct_anomaly_route.2⟩

/-!
The two parent components already audit every relation family stored in their
own exact models. The composite adds eight selected indices and one new
paper-local relation: selection of the finite parent symmetry used in the
vacuum regime. The following finite models check both parts of that added
semantic surface.
-/

def selectedSemanticsModel :
    AnomalySelectedVacuumCalculationModel Bool Bool Bool Bool :=
  anomalySelectedVacuumCalculationModelAt
    false false false false 4 4 2 2

def changedAnomalySystemModel :
    AnomalySelectedVacuumCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with anomalySystem := true }

def changedVacuumSystemModel :
    AnomalySelectedVacuumCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with vacuumSystem := true }

def changedRegimeModel :
    AnomalySelectedVacuumCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with regime := true }

def changedSymmetryModel :
    AnomalySelectedVacuumCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with symmetry := true }

def changedAnomalyOrderModel :
    AnomalySelectedVacuumCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with anomalyOrder := 5 }

def changedParentOrderModel :
    AnomalySelectedVacuumCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with parentOrder := 5 }

def changedResidualOrderModel :
    AnomalySelectedVacuumCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with residualOrder := 3 }

def changedPredictedCountModel :
    AnomalySelectedVacuumCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with predictedCount := 3 }

theorem all_eight_anomaly_vacuum_model_indices_are_observable :
    SelectedAnomalyVacuumModelAt
        selectedSemanticsModel false false false false 4 4 2 2 ∧
      (¬SelectedAnomalyVacuumModelAt
        changedAnomalySystemModel false false false false 4 4 2 2) ∧
      (¬SelectedAnomalyVacuumModelAt
        changedVacuumSystemModel false false false false 4 4 2 2) ∧
      (¬SelectedAnomalyVacuumModelAt
        changedRegimeModel false false false false 4 4 2 2) ∧
      (¬SelectedAnomalyVacuumModelAt
        changedSymmetryModel false false false false 4 4 2 2) ∧
      (¬SelectedAnomalyVacuumModelAt
        changedAnomalyOrderModel false false false false 4 4 2 2) ∧
      (¬SelectedAnomalyVacuumModelAt
        changedParentOrderModel false false false false 4 4 2 2) ∧
      (¬SelectedAnomalyVacuumModelAt
        changedResidualOrderModel false false false false 4 4 2 2) ∧
      ¬SelectedAnomalyVacuumModelAt
        changedPredictedCountModel false false false false 4 4 2 2 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed :=
      congrArg
        (fun model :
          AnomalySelectedVacuumCalculationModel Bool Bool Bool Bool =>
            model.anomalySystem)
        selected
    simp [changedAnomalySystemModel, selectedSemanticsModel,
      anomalySelectedVacuumCalculationModelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model :
          AnomalySelectedVacuumCalculationModel Bool Bool Bool Bool =>
            model.vacuumSystem)
        selected
    simp [changedVacuumSystemModel, selectedSemanticsModel,
      anomalySelectedVacuumCalculationModelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model :
          AnomalySelectedVacuumCalculationModel Bool Bool Bool Bool =>
            model.regime)
        selected
    simp [changedRegimeModel, selectedSemanticsModel,
      anomalySelectedVacuumCalculationModelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model :
          AnomalySelectedVacuumCalculationModel Bool Bool Bool Bool =>
            model.symmetry)
        selected
    simp [changedSymmetryModel, selectedSemanticsModel,
      anomalySelectedVacuumCalculationModelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model :
          AnomalySelectedVacuumCalculationModel Bool Bool Bool Bool =>
            model.anomalyOrder)
        selected
    norm_num [changedAnomalyOrderModel, selectedSemanticsModel,
      SelectedAnomalyVacuumModelAt,
      anomalySelectedVacuumCalculationModelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model :
          AnomalySelectedVacuumCalculationModel Bool Bool Bool Bool =>
            model.parentOrder)
        selected
    norm_num [changedParentOrderModel, selectedSemanticsModel,
      SelectedAnomalyVacuumModelAt,
      anomalySelectedVacuumCalculationModelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model :
          AnomalySelectedVacuumCalculationModel Bool Bool Bool Bool =>
            model.residualOrder)
        selected
    norm_num [changedResidualOrderModel, selectedSemanticsModel,
      SelectedAnomalyVacuumModelAt,
      anomalySelectedVacuumCalculationModelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model :
          AnomalySelectedVacuumCalculationModel Bool Bool Bool Bool =>
            model.predictedCount)
        selected
    norm_num [changedPredictedCountModel, selectedSemanticsModel,
      SelectedAnomalyVacuumModelAt,
      anomalySelectedVacuumCalculationModelAt] at changed

def withoutParentSymmetrySelection :
    AnomalySelectedVacuumContext Unit Unit Unit Unit :=
  { validCompositeVacuumRoute with
      parentSymmetrySelection := fun _ _ _ _ _ _ => False }

theorem parent_symmetry_selection_is_route_semantically_observable :
    let calculation :=
      anomalySelectedVacuumCalculationModelAt
        () () () () 4 4 2 2
    SelectedAnomalyVacuumModelAt
        calculation () () () () 4 4 2 2 ∧
      validCompositeVacuumRoute.anomaly =
          withoutParentSymmetrySelection.anomaly ∧
        validCompositeVacuumRoute.vacua =
            withoutParentSymmetrySelection.vacua ∧
          validCompositeVacuumRoute.ParentSymmetrySelectionCalculationAt
              () () () () 4 4 ∧
            (¬withoutParentSymmetrySelection.ParentSymmetrySelectionCalculationAt
              () () () () 4 4) ∧
            validCompositeVacuumRoute.AnomalySelectedVacuumRouteApplicableAt
            () () () () 4 4 2 2 ∧
              ¬withoutParentSymmetrySelection.AnomalySelectedVacuumRouteApplicableAt
                () () () () 4 4 2 2 := by
  dsimp only
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · exact ⟨rfl, rfl⟩
  · exact id
  · exact
      validCompositeVacuumRoute.established_route_exposes_complete_route
        established_composite_vacua_do_not_supply_theory_model_grounding.1
  · intro route
    exact route.2.1

/--
Keeping the anomaly and vacuum children fixed while deleting only the
paper-local parent-selection relation destroys the direct composite endpoint.
-/
theorem
    parent_symmetry_selection_directly_changes_nonvacuous_anomaly_selected_vacua :
    validCompositeVacuumRoute.NonvacuousAnomalySelectedVacuaAt
        () () () () 4 4 2 2 ∧
      ¬withoutParentSymmetrySelection.NonvacuousAnomalySelectedVacuaAt
        () () () () 4 4 2 2 := by
  refine
    ⟨valid_composite_route_exhibits_nonvacuous_anomaly_selected_vacua, ?_⟩
  intro direct
  simpa [NonvacuousAnomalySelectedVacuaAt,
    ParentSymmetrySelectionCalculationAt, withoutParentSymmetrySelection] using
    direct.2.1

/-- Original-paper identity retained independently of a finite vacuum count. -/
inductive PhysicalAnomalyVacuumSource where
  | witten1982
  | seibergWitten1994
deriving DecidableEq, Repr

/-- The anomaly and vacuum systems need not be the same physical theory. -/
inductive PhysicalAnomalyVacuumTheory where
  | pureNOneSUN
  | microscopicNTwoSUTwo
  | massDeformedNOneSUTwo
deriving DecidableEq, Repr

/-- Equal coset arithmetic can arise from physically different mechanisms. -/
inductive PhysicalAnomalyVacuumMechanism where
  | conditionalGluinoCondensate
  | massDeformedMonopoleAndDyonCondensation
deriving DecidableEq, Repr

/--
Small concrete source readout retaining scope, symmetry orders, the status of
Witten's finite-volume argument, and the actual charged-field data appearing
in Seiberg-Witten's local monopole calculation.
-/
structure PhysicalAnomalyVacuumReadout where
  source : PhysicalAnomalyVacuumSource
  anomalyTheory : PhysicalAnomalyVacuumTheory
  vacuumTheory : PhysicalAnomalyVacuumTheory
  mechanism : PhysicalAnomalyVacuumMechanism
  colors : Nat
  matterHypermultiplets : Nat
  currentAnomalyCoefficient : Nat
  anomalySurvivingOrder : Nat
  genericCoulombBranchResidualOrder : Nat
  effectiveCoulombBranchSymmetryOrder : Nat
  vacuumParentOrder : Nat
  residualVacuumOrder : Nat
  predictedVacuumCount : Nat
  finiteVolumeIndexMagnitude : Nat
  finiteVolumeGroundStateCount : Nat
  finiteVolumeIndexEstablished : Bool
  gluinoCondensateHypothesized : Bool
  gluinoCondensateEstablished : Bool
  finiteVolumeVacuumIdentificationEstablished : Bool
  massDeformationApplied : Bool
  sqrtTwoCoefficient : Real
  massParameter : Real
  dualScalar : Real
  monopoleField : Real
  antimonopoleField : Real
  modulusDerivative : Real
  monopoleMagneticCharge : Int
  monopoleElectricCharge : Int
  dyonMagneticCharge : Int
  dyonElectricCharge : Int
  monopoleSingularity : Real
  dyonSingularity : Real
  dyonCondensateEstablished : Bool
  isolatedVacuaIndependentlyRealized : Bool
  magneticHiggsAndConfinementEstablished : Bool
  semiclassicalMonodromyCoefficient : Nat
  monodromyCoefficientDerivedFromChargeMultiplicity : Bool
  monodromyCoefficientDerivedFromDiscreteZTwo : Bool

/-- Witten's illustrative SU(3) specialization keeps the condensate conditional. -/
noncomputable def physicalWitten1982ConditionalSUNReadout :
    PhysicalAnomalyVacuumReadout where
  source := .witten1982
  anomalyTheory := .pureNOneSUN
  vacuumTheory := .pureNOneSUN
  mechanism := .conditionalGluinoCondensate
  colors := 3
  matterHypermultiplets := 0
  currentAnomalyCoefficient := 6
  anomalySurvivingOrder := 6
  genericCoulombBranchResidualOrder := 0
  effectiveCoulombBranchSymmetryOrder := 0
  vacuumParentOrder := 6
  residualVacuumOrder := 2
  predictedVacuumCount := 3
  finiteVolumeIndexMagnitude := 3
  finiteVolumeGroundStateCount := 3
  finiteVolumeIndexEstablished := true
  gluinoCondensateHypothesized := true
  gluinoCondensateEstablished := false
  finiteVolumeVacuumIdentificationEstablished := false
  massDeformationApplied := false
  sqrtTwoCoefficient := 0
  massParameter := 0
  dualScalar := 0
  monopoleField := 0
  antimonopoleField := 0
  modulusDerivative := 0
  monopoleMagneticCharge := 0
  monopoleElectricCharge := 0
  dyonMagneticCharge := 0
  dyonElectricCharge := 0
  monopoleSingularity := 0
  dyonSingularity := 0
  dyonCondensateEstablished := false
  isolatedVacuaIndependentlyRealized := false
  magneticHiggsAndConfinementEstablished := false
  semiclassicalMonodromyCoefficient := 0
  monodromyCoefficientDerivedFromChargeMultiplicity := false
  monodromyCoefficientDerivedFromDiscreteZTwo := false

/--
The mass-deformed SU(2) witness retains both mutually nonlocal charge
sectors, distinct singularities, the actual local F-term equation, and the
independent physical origin of the semiclassical monodromy coefficient.
-/
noncomputable def physicalSeibergWitten1994MonopoleDyonReadout :
    PhysicalAnomalyVacuumReadout where
  source := .seibergWitten1994
  anomalyTheory := .microscopicNTwoSUTwo
  vacuumTheory := .massDeformedNOneSUTwo
  mechanism := .massDeformedMonopoleAndDyonCondensation
  colors := 2
  matterHypermultiplets := 0
  currentAnomalyCoefficient := 8
  anomalySurvivingOrder := 8
  genericCoulombBranchResidualOrder := 4
  effectiveCoulombBranchSymmetryOrder := 2
  vacuumParentOrder := 4
  residualVacuumOrder := 2
  predictedVacuumCount := 2
  finiteVolumeIndexMagnitude := 0
  finiteVolumeGroundStateCount := 0
  finiteVolumeIndexEstablished := false
  gluinoCondensateHypothesized := false
  gluinoCondensateEstablished := false
  finiteVolumeVacuumIdentificationEstablished := false
  massDeformationApplied := true
  sqrtTwoCoefficient := Real.sqrt 2
  massParameter := 1
  dualScalar := 0
  monopoleField := 1
  antimonopoleField := 1
  modulusDerivative := -(Real.sqrt 2)
  monopoleMagneticCharge := 1
  monopoleElectricCharge := 0
  dyonMagneticCharge := 1
  dyonElectricCharge := -1
  monopoleSingularity := 1
  dyonSingularity := -1
  dyonCondensateEstablished := true
  isolatedVacuaIndependentlyRealized := true
  magneticHiggsAndConfinementEstablished := true
  semiclassicalMonodromyCoefficient := 2
  monodromyCoefficientDerivedFromChargeMultiplicity := true
  monodromyCoefficientDerivedFromDiscreteZTwo := false

/-- The finite-volume index does not establish the conjectural condensate. -/
def PhysicalWittenConditionalChiralVacuumRouteAt
    (readout : PhysicalAnomalyVacuumReadout) : Prop :=
  readout.source = .witten1982 ∧
    readout.anomalyTheory = .pureNOneSUN ∧
      readout.vacuumTheory = .pureNOneSUN ∧
        readout.mechanism = .conditionalGluinoCondensate ∧
          readout.currentAnomalyCoefficient = 2 * readout.colors ∧
            readout.anomalySurvivingOrder = 2 * readout.colors ∧
              readout.vacuumParentOrder = readout.anomalySurvivingOrder ∧
                readout.residualVacuumOrder = 2 ∧
                  readout.predictedVacuumCount = readout.colors ∧
                    readout.finiteVolumeIndexMagnitude = readout.colors ∧
                      readout.finiteVolumeGroundStateCount = readout.colors ∧
                        readout.finiteVolumeIndexEstablished = true ∧
                          readout.gluinoCondensateHypothesized = true ∧
                            readout.gluinoCondensateEstablished = false ∧
                              readout.finiteVolumeVacuumIdentificationEstablished =
                                  false ∧
                                readout.massDeformationApplied = false ∧
                                  readout.isolatedVacuaIndependentlyRealized =
                                    false

/--
The Seiberg-Witten count retains the source's Z8-to-Z4-to-Z2 sequence,
distinct monopole/dyon singularities, nonzero deformation and modulus
derivative, D-flat fields, all local F-term equations, and nonlocal charges.
-/
def PhysicalSeibergWittenMonopoleDyonVacuumRouteAt
    (readout : PhysicalAnomalyVacuumReadout) : Prop :=
  readout.source = .seibergWitten1994 ∧
    readout.anomalyTheory = .microscopicNTwoSUTwo ∧
      readout.vacuumTheory = .massDeformedNOneSUTwo ∧
        readout.mechanism = .massDeformedMonopoleAndDyonCondensation ∧
          readout.currentAnomalyCoefficient = 8 ∧
            readout.anomalySurvivingOrder = 8 ∧
              readout.genericCoulombBranchResidualOrder = 4 ∧
                readout.effectiveCoulombBranchSymmetryOrder = 2 ∧
                  readout.vacuumParentOrder = 4 ∧
                    readout.residualVacuumOrder = 2 ∧
                      readout.predictedVacuumCount = 2 ∧
                        readout.massDeformationApplied = true ∧
                          readout.sqrtTwoCoefficient ^ 2 = 2 ∧
                            readout.massParameter ≠ 0 ∧
                              readout.modulusDerivative ≠ 0 ∧
                                readout.sqrtTwoCoefficient *
                                    readout.monopoleField *
                                    readout.antimonopoleField +
                                  readout.massParameter *
                                      readout.modulusDerivative = 0 ∧
                                  readout.dualScalar *
                                      readout.monopoleField = 0 ∧
                                    readout.dualScalar *
                                        readout.antimonopoleField = 0 ∧
                                      readout.monopoleField =
                                          readout.antimonopoleField ∧
                                        readout.monopoleField ≠ 0 ∧
                                          readout.antimonopoleField ≠ 0 ∧
                                            readout.monopoleMagneticCharge = 1 ∧
                                              readout.monopoleElectricCharge = 0 ∧
                                                readout.dyonMagneticCharge = 1 ∧
                                                  readout.dyonElectricCharge = -1 ∧
                                                    readout.monopoleSingularity ≠
                                                        readout.dyonSingularity ∧
                                                      readout.dyonCondensateEstablished =
                                                          true ∧
                                                        readout.isolatedVacuaIndependentlyRealized =
                                                            true ∧
                                                          readout.magneticHiggsAndConfinementEstablished =
                                                              true ∧
                                                            readout.semiclassicalMonodromyCoefficient =
                                                                2 ∧
                                                              readout.monodromyCoefficientDerivedFromChargeMultiplicity =
                                                                  true ∧
                                                                readout.monodromyCoefficientDerivedFromDiscreteZTwo =
                                                                  false

theorem physical_witten_conditional_chiral_vacuum_route_is_nonvacuous :
    PhysicalWittenConditionalChiralVacuumRouteAt
      physicalWitten1982ConditionalSUNReadout := by
  norm_num [PhysicalWittenConditionalChiralVacuumRouteAt,
    physicalWitten1982ConditionalSUNReadout]

theorem physical_seiberg_witten_monopole_dyon_vacuum_route_is_nonvacuous :
    PhysicalSeibergWittenMonopoleDyonVacuumRouteAt
      physicalSeibergWitten1994MonopoleDyonReadout := by
  norm_num [PhysicalSeibergWittenMonopoleDyonVacuumRouteAt,
    physicalSeibergWitten1994MonopoleDyonReadout]

/--
Witten's actual established finite-volume index coexists with an unproved
gluino condensate and an unproved identification of finite-volume states with
infinite-volume symmetry-breaking vacua.
-/
theorem
    witten_finite_volume_index_does_not_establish_condensate_or_infinite_volume_identification :
    PhysicalWittenConditionalChiralVacuumRouteAt
        physicalWitten1982ConditionalSUNReadout ∧
      physicalWitten1982ConditionalSUNReadout.finiteVolumeIndexEstablished =
          true ∧
        physicalWitten1982ConditionalSUNReadout.gluinoCondensateHypothesized =
            true ∧
          physicalWitten1982ConditionalSUNReadout.gluinoCondensateEstablished =
              false ∧
            physicalWitten1982ConditionalSUNReadout.finiteVolumeVacuumIdentificationEstablished =
              false :=
  ⟨physical_witten_conditional_chiral_vacuum_route_is_nonvacuous,
    rfl, rfl, rfl, rfl⟩

/-- The two isolated Seiberg-Witten vacua carry mutually nonlocal charges. -/
theorem
    seiberg_witten_monopole_and_dyon_vacua_retain_distinct_nonlocal_charge_sectors :
    PhysicalSeibergWittenMonopoleDyonVacuumRouteAt
        physicalSeibergWitten1994MonopoleDyonReadout ∧
      physicalSeibergWitten1994MonopoleDyonReadout.monopoleSingularity ≠
          physicalSeibergWitten1994MonopoleDyonReadout.dyonSingularity ∧
        physicalSeibergWitten1994MonopoleDyonReadout.monopoleMagneticCharge *
              physicalSeibergWitten1994MonopoleDyonReadout.dyonElectricCharge -
            physicalSeibergWitten1994MonopoleDyonReadout.monopoleElectricCharge *
              physicalSeibergWitten1994MonopoleDyonReadout.dyonMagneticCharge ≠
          0 := by
  refine
    ⟨physical_seiberg_witten_monopole_dyon_vacuum_route_is_nonvacuous,
      ?_, ?_⟩
  · norm_num [physicalSeibergWitten1994MonopoleDyonReadout]
  · norm_num [physicalSeibergWitten1994MonopoleDyonReadout]

/--
The two physically inhabited paper readouts preserve their different anomaly
systems, vacuum systems, parent selections, epistemic status, and charged
vacuum mechanisms. Even a complete nonvacuous route and all three realized
source explanations cannot provide an absent paper-local joining derivation.
-/
theorem
    completed_anomaly_selected_vacua_and_all_sources_without_handoff_derivation_have_no_source_sensitive_composition :
    physicalWitten1982ConditionalSUNReadout.source ≠
        physicalSeibergWitten1994MonopoleDyonReadout.source ∧
      physicalWitten1982ConditionalSUNReadout.anomalyTheory ≠
          physicalSeibergWitten1994MonopoleDyonReadout.anomalyTheory ∧
        physicalSeibergWitten1994MonopoleDyonReadout.anomalyTheory ≠
            physicalSeibergWitten1994MonopoleDyonReadout.vacuumTheory ∧
          physicalWitten1982ConditionalSUNReadout.anomalySurvivingOrder = 6 ∧
            physicalWitten1982ConditionalSUNReadout.vacuumParentOrder = 6 ∧
              physicalWitten1982ConditionalSUNReadout.predictedVacuumCount = 3 ∧
                physicalWitten1982ConditionalSUNReadout.finiteVolumeIndexEstablished =
                    true ∧
                  physicalWitten1982ConditionalSUNReadout.gluinoCondensateEstablished =
                      false ∧
                    physicalWitten1982ConditionalSUNReadout.finiteVolumeVacuumIdentificationEstablished =
                        false ∧
                      physicalSeibergWitten1994MonopoleDyonReadout.anomalySurvivingOrder =
                          8 ∧
                        physicalSeibergWitten1994MonopoleDyonReadout.vacuumParentOrder =
                            4 ∧
                          physicalSeibergWitten1994MonopoleDyonReadout.residualVacuumOrder =
                              2 ∧
                            physicalSeibergWitten1994MonopoleDyonReadout.predictedVacuumCount =
                                2 ∧
                              physicalSeibergWitten1994MonopoleDyonReadout.monopoleMagneticCharge =
                                  1 ∧
                                physicalSeibergWitten1994MonopoleDyonReadout.dyonElectricCharge =
                                    -1 ∧
                                  physicalSeibergWitten1994MonopoleDyonReadout.monopoleSingularity ≠
                                      physicalSeibergWitten1994MonopoleDyonReadout.dyonSingularity ∧
                                    physicalSeibergWitten1994MonopoleDyonReadout.monodromyCoefficientDerivedFromDiscreteZTwo =
                                        false ∧
                                      (validCompositeVacuumRoute
                                        |>.NonvacuousAnomalySelectedVacuaAt
                                          () () () () 4 4 2 2) ∧
                                        (validCompositeVacuumRoute.anomaly
                                          |>.DirectSourceStructuralAnomalyRestrictedSymmetryExplanationAt
                                            (validCompositeVacuumRoute.anomalyModelAt
                                              () () 4)
                                            () (fun _ : Unit => True)) ∧
                                          (validCompositeVacuumRoute.vacua
                                            |>.DirectSourceStructuralFiniteVacuumMultiplicityExplanationAt
                                              (validCompositeVacuumRoute.vacuumModelAt
                                                () () 4 2 2)
                                              () (fun _ : Unit => True)) ∧
                                            (validCompositeVacuumRoute
                                              |>.DirectSourceStructuralAnomalySelectedVacuaExplanationAt
                                                validCompositeCalculation
                                                  () (fun _ : Unit => True)) ∧
                                              ¬(validCompositeVacuumRoute
                                                |>.SourceSensitiveAnomalySupportedVacuumSelectionAt
                                                  (validCompositeVacuumRoute.anomalyModelAt
                                                    () () 4)
                                                  (validCompositeVacuumRoute.vacuumModelAt
                                                    () () 4 2 2)
                                                  validCompositeCalculation
                                                  () (fun _ : Unit => True)
                                                  () (fun _ : Unit => True)
                                                  () (fun _ : Unit => True)
                                                  () (fun _ : Unit => False)) := by
  have established :=
    established_composite_vacua_do_not_supply_theory_model_grounding.1
  have anomalyRoute :=
    validCompositeVacuumRoute.established_route_exposes_anomaly_route
      established
  have vacuumRoute :=
    validCompositeVacuumRoute.established_route_exposes_symmetry_counting_route
      established
  have compositeRoute :=
    validCompositeVacuumRoute.established_route_exposes_complete_route
      established
  have anomalyExplanation :=
    validCompositeVacuumRoute.anomaly
      |>.source_derivation_and_applicable_route_realize_source_structural_anomaly_restricted_symmetry_explanation
        () (fun _ : Unit => True) trivial anomalyRoute
  have vacuumExplanation :=
    validCompositeVacuumRoute.vacua
      |>.source_derivation_and_applicable_counting_route_realize_source_structural_finite_vacuum_multiplicity_explanation
        (validCompositeVacuumRoute.vacuumModelAt () () 4 2 2)
          () (fun _ : Unit => True) trivial vacuumRoute
  have compositeExplanation :=
    validCompositeVacuumRoute
      |>.source_derivation_and_applicable_route_realize_source_structural_anomaly_selected_vacua_explanation
        validCompositeCalculation
          () (fun _ : Unit => True) trivial compositeRoute
  refine
    ⟨by decide, by decide, by decide,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, ?_, rfl,
      valid_composite_route_exhibits_nonvacuous_anomaly_selected_vacua,
      anomalyExplanation, vacuumExplanation, compositeExplanation, ?_⟩
  · norm_num [physicalSeibergWitten1994MonopoleDyonReadout]
  · intro composition
    exact
      validCompositeVacuumRoute
        |>.source_sensitive_anomaly_selected_vacua_exposes_handoff_derivation
          composition

noncomputable def physicalWittenWrongFiniteVolumeIndex :
    PhysicalAnomalyVacuumReadout :=
  { physicalWitten1982ConditionalSUNReadout with
    finiteVolumeIndexMagnitude := 2 }

noncomputable def physicalWittenCondensatePresentedAsEstablished :
    PhysicalAnomalyVacuumReadout :=
  { physicalWitten1982ConditionalSUNReadout with
    gluinoCondensateEstablished := true }

noncomputable def physicalWittenInfiniteVolumeIdentificationOverclaim :
    PhysicalAnomalyVacuumReadout :=
  { physicalWitten1982ConditionalSUNReadout with
    finiteVolumeVacuumIdentificationEstablished := true }

noncomputable def physicalSeibergWittenWrongMicroscopicAnomalyOrder :
    PhysicalAnomalyVacuumReadout :=
  { physicalSeibergWitten1994MonopoleDyonReadout with
    anomalySurvivingOrder := 4 }

noncomputable def physicalSeibergWittenCoincidentChargedSingularities :
    PhysicalAnomalyVacuumReadout :=
  { physicalSeibergWitten1994MonopoleDyonReadout with
    dyonSingularity := 1 }

noncomputable def physicalSeibergWittenWrongDyonElectricCharge :
    PhysicalAnomalyVacuumReadout :=
  { physicalSeibergWitten1994MonopoleDyonReadout with
    dyonElectricCharge := 0 }

noncomputable def physicalSeibergWittenIncorrectDiscreteMonodromyOrigin :
    PhysicalAnomalyVacuumReadout :=
  { physicalSeibergWitten1994MonopoleDyonReadout with
    monodromyCoefficientDerivedFromDiscreteZTwo := true }

theorem physical_witten_selected_vacua_reject_index_and_epistemic_overclaims :
    ¬PhysicalWittenConditionalChiralVacuumRouteAt
        physicalWittenWrongFiniteVolumeIndex ∧
      ¬PhysicalWittenConditionalChiralVacuumRouteAt
        physicalWittenCondensatePresentedAsEstablished ∧
        ¬PhysicalWittenConditionalChiralVacuumRouteAt
          physicalWittenInfiniteVolumeIdentificationOverclaim := by
  norm_num [PhysicalWittenConditionalChiralVacuumRouteAt,
    physicalWittenWrongFiniteVolumeIndex,
    physicalWittenCondensatePresentedAsEstablished,
    physicalWittenInfiniteVolumeIdentificationOverclaim,
    physicalWitten1982ConditionalSUNReadout]

theorem
    physical_seiberg_witten_selected_vacua_reject_wrong_anomalies_charges_and_monodromy :
    ¬PhysicalSeibergWittenMonopoleDyonVacuumRouteAt
        physicalSeibergWittenWrongMicroscopicAnomalyOrder ∧
      ¬PhysicalSeibergWittenMonopoleDyonVacuumRouteAt
        physicalSeibergWittenCoincidentChargedSingularities ∧
        ¬PhysicalSeibergWittenMonopoleDyonVacuumRouteAt
          physicalSeibergWittenWrongDyonElectricCharge ∧
          ¬PhysicalSeibergWittenMonopoleDyonVacuumRouteAt
            physicalSeibergWittenIncorrectDiscreteMonodromyOrigin := by
  norm_num [PhysicalSeibergWittenMonopoleDyonVacuumRouteAt,
    physicalSeibergWittenWrongMicroscopicAnomalyOrder,
    physicalSeibergWittenCoincidentChargedSingularities,
    physicalSeibergWittenWrongDyonElectricCharge,
    physicalSeibergWittenIncorrectDiscreteMonodromyOrigin,
    physicalSeibergWitten1994MonopoleDyonReadout]

end Countermodels

end AnomalySelectedVacuumContext

end PhysicsLogic.Framework
