import PhysicsLogic.Framework.Charge
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fractional Hall Quasihole Charge

Laughlin 1983, Haldane 1983, and Arovas-Schrieffer-Wilczek 1984 independently
calculate the charge magnitude of a localized Laughlin quasihole. Each selects
a Hall fluid at filling nu, establishes a functional charge assignment, and
supplies a paper-local calculation whose exact output is the filling times the
electron charge magnitude.

The exact proof-free model retains all five selected values and all five
relation or function families consumed by this route. For a proper fractional
filling and positive electron-charge magnitude, the checked conclusion gives
a positive quasihole charge strictly smaller than the electron charge.

The neutral charge route does not define general Laughlin wavefunctions,
plasma dynamics, flux-insertion operators, Berry transport, electromagnetic
phase matching, fractional statistics, Hall conductance, or topological
order. Separate source-valued audit readouts preserve planar Jastrow/screening
and orbital-counting data, Haldane's finite spherical monopole and fixed-field
counting, and Arovas's geometric winding, exchange, and statistical-potential
relations without adding them to the common charge inference.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes

universe uSystem uQuasihole uRegime uTheory uWorld uDerivation

/-- Typed data selected by one fractional Hall charge constraint. -/
structure FractionalHallChargeConstraint
    (System : Type uSystem)
    (Quasihole : Type uQuasihole)
    (Regime : Type uRegime) where
  system : System
  quasihole : Quasihole
  filling : Real
  electronChargeMagnitude : Real
  quasiholeCharge : Real
  regime : Regime

/-!
The source-sensitive constraint pairs the common Hall-fluid charge problem
with one typed paper-local derivation. It stores the derivation relation but
no proof of charge assignment, calculation, endpoint, or explanation.
-/
structure FractionalHallChargeDerivationConstraint
    (System : Type uSystem)
    (Quasihole : Type uQuasihole)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  chargeConstraint : FractionalHallChargeConstraint System Quasihole Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/-- A localized quasihole occupying a strict subelectron charge sector. -/
structure LocalizedFractionalChargePhenomenon
    (System : Type uSystem)
    (Quasihole : Type uQuasihole)
    (Regime : Type uRegime) where
  system : System
  quasihole : Quasihole
  filling : Real
  electronChargeMagnitude : Real
  quasiholeCharge : Real
  regime : Regime

/--
Proof-free semantics selected by one fractional-quasihole charge argument.
The nested charge-assignment context owns the exact charge map, quasihole, and
regime and retains both its admissibility and charge relations. The outer
route checks that these selections agree with its own charge data. No field
stores a route proof or desired conclusion.
-/
structure FractionalHallQuasiholeChargeModel
    (System : Type uSystem)
    (Quasihole : Type uQuasihole)
    (Regime : Type uRegime) where
  system : System
  quasihole : Quasihole
  filling : Real
  electronChargeMagnitude : Real
  regime : Regime
  chargeAssignment : ChargeAssignmentContext Quasihole Real Regime
  chargeAt : Quasihole → Regime → Real
  hallFluidAtFilling : System → Real → Regime → Prop
  localizedQuasiholeIn : Quasihole → System → Regime → Prop

namespace FractionalHallQuasiholeChargeModel

variable
  {System : Type uSystem}
  {Quasihole : Type uQuasihole}
  {Regime : Type uRegime}

/-- Exact nested charge model used by the fractional-charge route. -/
def selectedChargeModel
    (model : FractionalHallQuasiholeChargeModel System Quasihole Regime) :
    ChargeModel Quasihole Real Regime :=
  model.chargeAssignment.modelAt
    model.chargeAt model.quasihole model.regime

def selectedFractionalHallChargeConstraint
    (model : FractionalHallQuasiholeChargeModel System Quasihole Regime) :
    FractionalHallChargeConstraint System Quasihole Regime where
  system := model.system
  quasihole := model.quasihole
  filling := model.filling
  electronChargeMagnitude := model.electronChargeMagnitude
  quasiholeCharge := model.chargeAt model.quasihole model.regime
  regime := model.regime

/-- The selected charge constraint paired with one paper-local derivation. -/
def selectedFractionalHallChargeDerivationConstraint
    (model : FractionalHallQuasiholeChargeModel System Quasihole Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    FractionalHallChargeDerivationConstraint
      System Quasihole Regime Derivation where
  chargeConstraint := model.selectedFractionalHallChargeConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

def selectedLocalizedFractionalChargePhenomenon
    (model : FractionalHallQuasiholeChargeModel System Quasihole Regime) :
    LocalizedFractionalChargePhenomenon System Quasihole Regime where
  system := model.system
  quasihole := model.quasihole
  filling := model.filling
  electronChargeMagnitude := model.electronChargeMagnitude
  quasiholeCharge := model.chargeAt model.quasihole model.regime
  regime := model.regime

end FractionalHallQuasiholeChargeModel

structure FractionalHallQuasiholeChargeTheory
    (Theory : Type uTheory)
    (System : Type uSystem)
    (Quasihole : Type uQuasihole)
    (Regime : Type uRegime) where
  theory : Theory
  model : FractionalHallQuasiholeChargeModel System Quasihole Regime

structure FractionalHallQuasiholeChargeWorld
    (World : Type uWorld)
    (System : Type uSystem)
    (Quasihole : Type uQuasihole)
    (Regime : Type uRegime) where
  world : World
  model : FractionalHallQuasiholeChargeModel System Quasihole Regime

inductive FractionalHallQuasiholeChargeClaim where
  | selectedFractionalHallQuasiholeChargeSemantics
  | hallQuasiholeSetup
  | properFractionalFilling
  | positiveReferenceCharge
  | establishedChargeAssignment
  | chargeIdentificationCalculation
  | routeApplicable
  | exactFractionalCharge
  | selectedFractionalChargeSector
  | positiveQuasiholeCharge
  | subelectronChargeMagnitude
  | establishedFractionalCharge
  | nonvacuousFractionalCharge
deriving DecidableEq, Repr

structure FractionalHallQuasiholeChargeInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (System : Type uSystem)
    (Quasihole : Type uQuasihole)
    (Regime : Type uRegime) where
  theoryUsesFractionalChargeModel :
    Theory →
      FractionalHallQuasiholeChargeModel System Quasihole Regime →
      Prop
  fractionalChargeModelRepresentsWorld :
    FractionalHallQuasiholeChargeModel System Quasihole Regime →
      World → Prop
  theoryClaim :
    Theory →
      FractionalHallQuasiholeChargeModel System Quasihole Regime →
      FractionalHallQuasiholeChargeClaim → Prop
  physicalClaim :
    World →
      FractionalHallQuasiholeChargeModel System Quasihole Regime →
      FractionalHallQuasiholeChargeClaim → Prop

/-- Paper-local vocabulary and the exact values selected for one route. -/
structure FractionalHallQuasiholeChargeContext
    (System : Type uSystem)
    (Quasihole : Type uQuasihole)
    (Regime : Type uRegime) where
  selectedSystem : System
  selectedQuasihole : Quasihole
  selectedFilling : Real
  selectedElectronChargeMagnitude : Real
  selectedRegime : Regime
  chargeAssignment : ChargeAssignmentContext Quasihole Real Regime
  chargeAt : Quasihole → Regime → Real
  hallFluidAtFilling : System → Real → Regime → Prop
  localizedQuasiholeIn : Quasihole → System → Regime → Prop

namespace FractionalHallQuasiholeChargeContext

variable
  {System : Type uSystem}
  {Quasihole : Type uQuasihole}
  {Regime : Type uRegime}
  (context :
    FractionalHallQuasiholeChargeContext System Quasihole Regime)

def calculationModel :
    FractionalHallQuasiholeChargeModel System Quasihole Regime where
  system := context.selectedSystem
  quasihole := context.selectedQuasihole
  filling := context.selectedFilling
  electronChargeMagnitude := context.selectedElectronChargeMagnitude
  regime := context.selectedRegime
  chargeAssignment := context.chargeAssignment
  chargeAt := context.chargeAt
  hallFluidAtFilling := context.hallFluidAtFilling
  localizedQuasiholeIn := context.localizedQuasiholeIn

def SelectedFractionalHallQuasiholeChargeSemanticsAt
    (model :
      FractionalHallQuasiholeChargeModel System Quasihole Regime) :
    Prop :=
  model = context.calculationModel

def HallQuasiholeSetupAt
    (_context :
      FractionalHallQuasiholeChargeContext System Quasihole Regime)
    (model :
      FractionalHallQuasiholeChargeModel System Quasihole Regime) :
    Prop :=
  model.hallFluidAtFilling model.system model.filling model.regime ∧
    model.localizedQuasiholeIn model.quasihole model.system model.regime

def ProperFractionAt (filling : Real) : Prop :=
  0 < filling ∧ filling < 1

def PositiveReferenceChargeAt
    (electronChargeMagnitude : Real) : Prop :=
  0 < electronChargeMagnitude

/--
The exact pre-identification boundary: context-owned semantics, an inhabited
Hall-fluid quasihole setup, a proper fractional filling, and positive reference
charge. It contains no charge assignment or fractional-charge calculation.
-/
def SelectedFractionalHallQuasiholeSetupAt
    (model :
      FractionalHallQuasiholeChargeModel System Quasihole Regime) : Prop :=
  context.SelectedFractionalHallQuasiholeChargeSemanticsAt model ∧
    context.HallQuasiholeSetupAt model ∧
      ProperFractionAt model.filling ∧
        PositiveReferenceChargeAt model.electronChargeMagnitude

def FractionalChargeIdentificationCalculationAt
    (_context :
      FractionalHallQuasiholeChargeContext System Quasihole Regime)
    (model :
      FractionalHallQuasiholeChargeModel System Quasihole Regime) :
    Prop :=
  _context.HallQuasiholeSetupAt model →
    ProperFractionAt model.filling →
      PositiveReferenceChargeAt model.electronChargeMagnitude →
        model.chargeAt model.quasihole model.regime =
          model.filling * model.electronChargeMagnitude

def FractionalHallQuasiholeChargeRouteApplicableAt
    (model :
      FractionalHallQuasiholeChargeModel System Quasihole Regime) :
    Prop :=
  context.SelectedFractionalHallQuasiholeChargeSemanticsAt model ∧
    context.HallQuasiholeSetupAt model ∧
      ProperFractionAt model.filling ∧
        PositiveReferenceChargeAt model.electronChargeMagnitude ∧
          model.chargeAssignment.EstablishedFunctionalChargeAssignmentAt
              model.selectedChargeModel ∧
            context.FractionalChargeIdentificationCalculationAt model

def EstablishedFractionalHallQuasiholeChargeAt
    (model :
      FractionalHallQuasiholeChargeModel System Quasihole Regime) :
    Prop :=
  context.SelectedFractionalHallQuasiholeSetupAt model ∧
    model.chargeAssignment.EstablishedFunctionalChargeAssignmentAt
        model.selectedChargeModel ∧
      model.chargeAt model.quasihole model.regime =
          model.filling * model.electronChargeMagnitude ∧
        model.chargeAssignment.OccupiesChargeSectorAt
            model.quasihole
              (model.filling * model.electronChargeMagnitude) model.regime ∧
          0 < model.chargeAt model.quasihole model.regime ∧
            model.chargeAt model.quasihole model.regime <
              model.electronChargeMagnitude

/-!
The structural projection retains only the repeated Hall-fluid charge logic.
Screening, fixed-field state counting, adiabatic phase matching, flux
insertion, and topological interpretations remain paper-local mechanisms.
-/
def toStructuralExplanationContext
    (model : FractionalHallQuasiholeChargeModel System Quasihole Regime) :
    StructuralExplanationContext
      (FractionalHallQuasiholeChargeModel System Quasihole Regime)
      (FractionalHallChargeConstraint System Quasihole Regime)
      (LocalizedFractionalChargePhenomenon System Quasihole Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedFractionalHallChargeConstraint ∧
        regime = model.regime ∧
          context.FractionalHallQuasiholeChargeRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedLocalizedFractionalChargePhenomenon ∧
        regime = model.regime ∧
          candidate.localizedQuasiholeIn
              phenomenon.quasihole phenomenon.system regime ∧
            candidate.chargeAssignment.EstablishedFunctionalChargeAssignmentAt
                candidate.selectedChargeModel ∧
              phenomenon.quasiholeCharge =
                  phenomenon.filling * phenomenon.electronChargeMagnitude ∧
                candidate.chargeAssignment.OccupiesChargeSectorAt
                    phenomenon.quasihole phenomenon.quasiholeCharge regime ∧
                  0 < phenomenon.quasiholeCharge ∧
                    phenomenon.quasiholeCharge <
                      phenomenon.electronChargeMagnitude

/-- The selected Hall route structurally explains its fractional charge. -/
def DirectStructuralFractionalHallChargeExplanationAt
    (model : FractionalHallQuasiholeChargeModel System Quasihole Regime) :
    Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedLocalizedFractionalChargePhenomenon model.regime

/-!
The source-sensitive projection retains the same Hall system, quasihole, and
fractional-charge phenomenon while independently requiring a typed
paper-local derivation and the complete shared technical route.
-/
def toSourceSensitiveStructuralExplanationContext
    (model : FractionalHallQuasiholeChargeModel System Quasihole Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (FractionalHallQuasiholeChargeModel System Quasihole Regime)
      (FractionalHallChargeDerivationConstraint
        System Quasihole Regime Derivation)
      (LocalizedFractionalChargePhenomenon System Quasihole Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedFractionalHallChargeDerivationConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            context.FractionalHallQuasiholeChargeRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedLocalizedFractionalChargePhenomenon ∧
        regime = model.regime ∧
          candidate.localizedQuasiholeIn
              phenomenon.quasihole phenomenon.system regime ∧
            candidate.chargeAssignment.EstablishedFunctionalChargeAssignmentAt
                candidate.selectedChargeModel ∧
              phenomenon.quasiholeCharge =
                  phenomenon.filling * phenomenon.electronChargeMagnitude ∧
                candidate.chargeAssignment.OccupiesChargeSectorAt
                    phenomenon.quasihole phenomenon.quasiholeCharge regime ∧
                  0 < phenomenon.quasiholeCharge ∧
                    phenomenon.quasiholeCharge <
                      phenomenon.electronChargeMagnitude

/-- Source-sensitive explanation of one localized fractional Hall charge. -/
def DirectSourceStructuralFractionalHallChargeExplanationAt
    (model : FractionalHallQuasiholeChargeModel System Quasihole Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains
    model model.selectedLocalizedFractionalChargePhenomenon model.regime

theorem established_fractional_charge_iff_selected_setup_and_outputs
    {model :
      FractionalHallQuasiholeChargeModel System Quasihole Regime} :
    context.EstablishedFractionalHallQuasiholeChargeAt model ↔
      context.SelectedFractionalHallQuasiholeSetupAt model ∧
        model.chargeAssignment.EstablishedFunctionalChargeAssignmentAt
            model.selectedChargeModel ∧
          model.chargeAt model.quasihole model.regime =
              model.filling * model.electronChargeMagnitude ∧
            model.chargeAssignment.OccupiesChargeSectorAt
                model.quasihole
                  (model.filling * model.electronChargeMagnitude)
                    model.regime ∧
              0 < model.chargeAt model.quasihole model.regime ∧
                model.chargeAt model.quasihole model.regime <
                  model.electronChargeMagnitude := by
  rfl

/--
The realized physical stopping point of the shared route. The Hall-fluid
setup, localized quasihole, proper filling, positive reference charge,
inhabited functional charge assignment, exact fractional value, occupied
sector, and strict magnitude bounds all hold at one model. The implication-
valued identification calculation is reconstructed from the exact value; it
is not retained as an additional output.

The nested assignment context's selected map, carrier, and regime remain
exact semantic-selection data for the complete route, but are not themselves
additional physical facts once the actual charge relation and carrier are
fixed by this model.
-/
def NonvacuousFractionalHallQuasiholeChargeAt
    (model :
      FractionalHallQuasiholeChargeModel System Quasihole Regime) :
    Prop :=
  context.HallQuasiholeSetupAt model ∧
    ProperFractionAt model.filling ∧
      PositiveReferenceChargeAt model.electronChargeMagnitude ∧
        model.selectedChargeModel.NonvacuousFunctionalChargeAssignmentAt ∧
          model.chargeAt model.quasihole model.regime =
              model.filling * model.electronChargeMagnitude ∧
              model.chargeAssignment.OccupiesChargeSectorAt
                model.quasihole
                  (model.filling * model.electronChargeMagnitude)
                  model.regime ∧
                0 < model.chargeAt model.quasihole model.regime ∧
                  model.chargeAt model.quasihole model.regime <
                    model.electronChargeMagnitude

theorem setup_assignment_and_calculation_make_route_applicable
    {model :
      FractionalHallQuasiholeChargeModel System Quasihole Regime}
    (selected :
      context.SelectedFractionalHallQuasiholeChargeSemanticsAt model)
    (setup : context.HallQuasiholeSetupAt model)
    (proper : ProperFractionAt model.filling)
    (positive :
      PositiveReferenceChargeAt model.electronChargeMagnitude)
    (assignment :
      model.chargeAssignment.EstablishedFunctionalChargeAssignmentAt
        model.selectedChargeModel)
    (calculation :
      context.FractionalChargeIdentificationCalculationAt model) :
    context.FractionalHallQuasiholeChargeRouteApplicableAt model :=
  ⟨selected, setup, proper, positive, assignment, calculation⟩

theorem applicable_route_establishes_fractional_hall_quasihole_charge
    {model :
      FractionalHallQuasiholeChargeModel System Quasihole Regime}
    (applicable :
      context.FractionalHallQuasiholeChargeRouteApplicableAt model) :
    context.EstablishedFractionalHallQuasiholeChargeAt model := by
  rcases applicable with
    ⟨selected, setup, proper, positive, assignment, calculation⟩
  have exactCharge := calculation setup proper positive
  have assignedSector :=
    model.chargeAssignment
      |>.established_assignment_occupies_selected_charge_sector
        assignment
  have selectedSector :
      model.chargeAssignment.OccupiesChargeSectorAt
        model.quasihole
          (model.filling * model.electronChargeMagnitude) model.regime := by
    rw [← exactCharge]
    simpa [FractionalHallQuasiholeChargeModel.selectedChargeModel,
      ChargeAssignmentContext.modelAt] using assignedSector
  have chargePositive :
      0 < model.chargeAt model.quasihole model.regime := by
    rw [exactCharge]
    exact mul_pos proper.1 positive
  have remainingPositive :
      0 < (1 - model.filling) * model.electronChargeMagnitude :=
    mul_pos (sub_pos.mpr proper.2) positive
  have chargeBelow :
      model.chargeAt model.quasihole model.regime <
        model.electronChargeMagnitude := by
    rw [exactCharge]
    nlinarith
  exact
    ⟨⟨selected, setup, proper, positive⟩, assignment,
      exactCharge, selectedSector, chargePositive, chargeBelow⟩

/-!
The applicable route directly exhibits the exact localized fractional-charge
phenomenon without first packaging an established endpoint.
-/
theorem applicable_route_exhibits_localized_fractional_charge_phenomenon
    {model :
      FractionalHallQuasiholeChargeModel System Quasihole Regime}
    (applicable :
      context.FractionalHallQuasiholeChargeRouteApplicableAt model) :
    model.localizedQuasiholeIn model.quasihole model.system model.regime ∧
      model.chargeAssignment.EstablishedFunctionalChargeAssignmentAt
          model.selectedChargeModel ∧
        model.chargeAt model.quasihole model.regime =
            model.filling * model.electronChargeMagnitude ∧
          model.chargeAssignment.OccupiesChargeSectorAt
              model.quasihole
                (model.chargeAt model.quasihole model.regime) model.regime ∧
            0 < model.chargeAt model.quasihole model.regime ∧
              model.chargeAt model.quasihole model.regime <
                model.electronChargeMagnitude := by
  rcases applicable with
    ⟨_selected, setup, proper, positive, assignment, calculation⟩
  have calculationAt :
      context.FractionalChargeIdentificationCalculationAt model :=
    calculation
  have exactCharge := calculationAt setup proper positive
  have assignedSector :=
    model.chargeAssignment
      |>.established_assignment_occupies_selected_charge_sector assignment
  have selectedSector :
      model.chargeAssignment.OccupiesChargeSectorAt
        model.quasihole
          (model.chargeAt model.quasihole model.regime) model.regime := by
    simpa [FractionalHallQuasiholeChargeModel.selectedChargeModel,
      ChargeAssignmentContext.modelAt] using assignedSector
  have chargePositive :
      0 < model.chargeAt model.quasihole model.regime := by
    rw [exactCharge]
    exact mul_pos proper.1 positive
  have remainingPositive :
      0 < (1 - model.filling) * model.electronChargeMagnitude :=
    mul_pos (sub_pos.mpr proper.2) positive
  have chargeBelow :
      model.chargeAt model.quasihole model.regime <
        model.electronChargeMagnitude := by
    rw [exactCharge]
    nlinarith
  exact
    ⟨setup.2, assignment, exactCharge, selectedSector,
      chargePositive, chargeBelow⟩

/--
The complete selected Hall setup, charge assignment, and identification
calculation form a satisfied constraint necessitating the localized
fractional-charge phenomenon.
-/
theorem applicable_route_realizes_structural_fractional_hall_charge
    {model :
      FractionalHallQuasiholeChargeModel System Quasihole Regime}
    (applicable :
      context.FractionalHallQuasiholeChargeRouteApplicableAt model) :
    context.DirectStructuralFractionalHallChargeExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedFractionalHallChargeConstraint
        model.selectedLocalizedFractionalChargePhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedRegime, candidateRoute⟩
    have established :=
      context.applicable_route_establishes_fractional_hall_quasihole_charge
        candidateRoute
    have selectedSector :
        candidate.chargeAssignment.OccupiesChargeSectorAt
          candidate.quasihole
            (candidate.chargeAt candidate.quasihole candidate.regime)
              candidate.regime := by
      rw [established.2.2.1]
      exact established.2.2.2.1
    exact
      ⟨rfl, rfl, rfl, established.1.2.1.2, established.2.1,
        established.2.2.1, selectedSector,
        established.2.2.2.2.1, established.2.2.2.2.2⟩

/-!
A realized paper-local derivation and the complete Hall charge route yield the
source-sensitive explanation without consuming an established endpoint or
the ordinary explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_fractional_hall_charge_explanation
    {model :
      FractionalHallQuasiholeChargeModel System Quasihole Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.FractionalHallQuasiholeChargeRouteApplicableAt model) :
    context.DirectSourceStructuralFractionalHallChargeExplanationAt model
      sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedFractionalHallChargeDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedLocalizedFractionalChargePhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, sourceRealized, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _constraint, _regime, _source, candidateRoute⟩
    have phenomenon :=
      context
        |>.applicable_route_exhibits_localized_fractional_charge_phenomenon
          candidateRoute
    exact
      ⟨rfl, rfl, rfl, phenomenon.1, phenomenon.2.1,
        phenomenon.2.2.1, phenomenon.2.2.2.1,
        phenomenon.2.2.2.2.1, phenomenon.2.2.2.2.2⟩

/-- A source-sensitive fractional-charge explanation exposes its derivation. -/
theorem source_structural_fractional_hall_charge_explanation_exposes_derivation
    {model :
      FractionalHallQuasiholeChargeModel System Quasihole Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralFractionalHallChargeExplanationAt model
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/-- A source-sensitive fractional-charge explanation entails the ordinary one. -/
theorem
    source_structural_fractional_hall_charge_explanation_entails_ordinary_explanation
    {model :
      FractionalHallQuasiholeChargeModel System Quasihole Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralFractionalHallChargeExplanationAt model
        sourceDerivation derivationObtains) :
    context.DirectStructuralFractionalHallChargeExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact
    context.applicable_route_realizes_structural_fractional_hall_charge
      satisfied.2.2.2.2

/--
An established paper route projects to the direct model-level endpoint. The
projection keeps the actual nested charge relation rather than treating the
nested context's selected fields as further physical conclusions.
-/
theorem
    established_fractional_charge_exhibits_nonvacuous_fractional_hall_quasihole_charge
    {model :
      FractionalHallQuasiholeChargeModel System Quasihole Regime}
    (established :
      context.EstablishedFractionalHallQuasiholeChargeAt model) :
    context.NonvacuousFractionalHallQuasiholeChargeAt model := by
  rcases established with
    ⟨⟨_selected, setup, proper, positiveReference⟩, assignment,
      exactCharge, selectedSector, chargePositive, chargeBelow⟩
  exact
    ⟨setup, proper, positiveReference,
      model.chargeAssignment
        |>.established_assignment_exhibits_nonvacuous_functional_route
          assignment,
      exactCharge, selectedSector, chargePositive, chargeBelow⟩

/--
Source-sensitive fractional Hall charge retains the exact selected outer model
and its exact nested functional charge model, the inhabited fractional-charge
result, independently sourced base-assignment and Hall-identification
explanations, and an additional paper-local joining derivation.

The common endpoint does not identify Laughlin's plasma screening with his
independent orbital counting or with adiabatic Berry-phase matching.
-/
def SourceSensitiveFunctionalChargeSupportedFractionalHallChargeAt
    (chargeModel : ChargeModel Quasihole Real Regime)
    (model : FractionalHallQuasiholeChargeModel System Quasihole Regime)
    {ChargeDerivation HallDerivation HandoffDerivation : Type uDerivation}
    (chargeSource : ChargeDerivation)
    (chargeObtains : ChargeDerivation → Prop)
    (hallSource : HallDerivation)
    (hallObtains : HallDerivation → Prop)
    (handoffSource : HandoffDerivation)
    (handoffObtains : HandoffDerivation → Prop) : Prop :=
  model.chargeAssignment.SelectedChargeSemanticsAt chargeModel ∧
    context.SelectedFractionalHallQuasiholeChargeSemanticsAt model ∧
      chargeModel = model.selectedChargeModel ∧
        context.NonvacuousFractionalHallQuasiholeChargeAt model ∧
          (model.chargeAssignment
              |>.DirectSourceStructuralFunctionalChargeAssignmentExplanationAt
                chargeModel chargeSource chargeObtains) ∧
            context.DirectSourceStructuralFractionalHallChargeExplanationAt
                model hallSource hallObtains ∧
              handoffObtains handoffSource

/-- The base charge and Hall derivations require their own joining argument. -/
theorem
    source_explanations_and_handoff_derivation_realize_source_sensitive_fractional_hall_charge
    {chargeModel : ChargeModel Quasihole Real Regime}
    {model : FractionalHallQuasiholeChargeModel System Quasihole Regime}
    {ChargeDerivation HallDerivation HandoffDerivation : Type uDerivation}
    (chargeSource : ChargeDerivation)
    (chargeObtains : ChargeDerivation → Prop)
    (hallSource : HallDerivation)
    (hallObtains : HallDerivation → Prop)
    (handoffSource : HandoffDerivation)
    (handoffObtains : HandoffDerivation → Prop)
    (selectedCharge :
      model.chargeAssignment.SelectedChargeSemanticsAt chargeModel)
    (selectedHall :
      context.SelectedFractionalHallQuasiholeChargeSemanticsAt model)
    (sameCharge : chargeModel = model.selectedChargeModel)
    (fractional : context.NonvacuousFractionalHallQuasiholeChargeAt model)
    (chargeExplanation :
      model.chargeAssignment
        |>.DirectSourceStructuralFunctionalChargeAssignmentExplanationAt
          chargeModel chargeSource chargeObtains)
    (hallExplanation :
      context.DirectSourceStructuralFractionalHallChargeExplanationAt
        model hallSource hallObtains)
    (handoff : handoffObtains handoffSource) :
    context.SourceSensitiveFunctionalChargeSupportedFractionalHallChargeAt
      chargeModel model chargeSource chargeObtains hallSource hallObtains
        handoffSource handoffObtains :=
  ⟨selectedCharge, selectedHall, sameCharge, fractional,
    chargeExplanation, hallExplanation, handoff⟩

/-- The functional carrier-charge assignment retains its own paper source. -/
theorem
    source_sensitive_fractional_hall_charge_exposes_functional_charge_derivation
    {chargeModel : ChargeModel Quasihole Real Regime}
    {model : FractionalHallQuasiholeChargeModel System Quasihole Regime}
    {ChargeDerivation HallDerivation HandoffDerivation : Type uDerivation}
    {chargeSource : ChargeDerivation}
    {chargeObtains : ChargeDerivation → Prop}
    {hallSource : HallDerivation}
    {hallObtains : HallDerivation → Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation → Prop}
    (composition :
      context.SourceSensitiveFunctionalChargeSupportedFractionalHallChargeAt
        chargeModel model chargeSource chargeObtains hallSource hallObtains
          handoffSource handoffObtains) :
    chargeObtains chargeSource :=
  model.chargeAssignment
    |>.source_structural_functional_charge_assignment_explanation_exposes_derivation
      composition.2.2.2.2.1

/-- The filling-dependent fractional identification has its own source. -/
theorem source_sensitive_fractional_hall_charge_exposes_hall_derivation
    {chargeModel : ChargeModel Quasihole Real Regime}
    {model : FractionalHallQuasiholeChargeModel System Quasihole Regime}
    {ChargeDerivation HallDerivation HandoffDerivation : Type uDerivation}
    {chargeSource : ChargeDerivation}
    {chargeObtains : ChargeDerivation → Prop}
    {hallSource : HallDerivation}
    {hallObtains : HallDerivation → Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation → Prop}
    (composition :
      context.SourceSensitiveFunctionalChargeSupportedFractionalHallChargeAt
        chargeModel model chargeSource chargeObtains hallSource hallObtains
          handoffSource handoffObtains) :
    hallObtains hallSource :=
  context.source_structural_fractional_hall_charge_explanation_exposes_derivation
    composition.2.2.2.2.2.1

/-- A completed charge assignment cannot manufacture its paper-local handoff. -/
theorem source_sensitive_fractional_hall_charge_exposes_handoff_derivation
    {chargeModel : ChargeModel Quasihole Real Regime}
    {model : FractionalHallQuasiholeChargeModel System Quasihole Regime}
    {ChargeDerivation HallDerivation HandoffDerivation : Type uDerivation}
    {chargeSource : ChargeDerivation}
    {chargeObtains : ChargeDerivation → Prop}
    {hallSource : HallDerivation}
    {hallObtains : HallDerivation → Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation → Prop}
    (composition :
      context.SourceSensitiveFunctionalChargeSupportedFractionalHallChargeAt
        chargeModel model chargeSource chargeObtains hallSource hallObtains
          handoffSource handoffObtains) :
    handoffObtains handoffSource :=
  composition.2.2.2.2.2.2

/-- Historical provenance strengthens the actual fractional-charge result. -/
theorem source_sensitive_fractional_hall_charge_entails_nonvacuous_composition
    {chargeModel : ChargeModel Quasihole Real Regime}
    {model : FractionalHallQuasiholeChargeModel System Quasihole Regime}
    {ChargeDerivation HallDerivation HandoffDerivation : Type uDerivation}
    {chargeSource : ChargeDerivation}
    {chargeObtains : ChargeDerivation → Prop}
    {hallSource : HallDerivation}
    {hallObtains : HallDerivation → Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation → Prop}
    (composition :
      context.SourceSensitiveFunctionalChargeSupportedFractionalHallChargeAt
        chargeModel model chargeSource chargeObtains hallSource hallObtains
          handoffSource handoffObtains) :
    context.NonvacuousFractionalHallQuasiholeChargeAt model :=
  composition.2.2.2.1

/--
The source-sensitive result retains the actual Hall fluid, localized
quasihole, admissible occupied charge sector, proper fractional filling,
positive reference charge, exact filling-times-electron-charge equation,
and strict subelectron magnitude.
-/
theorem
    source_sensitive_fractional_hall_charge_retains_localization_assignment_filling_and_magnitude
    {chargeModel : ChargeModel Quasihole Real Regime}
    {model : FractionalHallQuasiholeChargeModel System Quasihole Regime}
    {ChargeDerivation HallDerivation HandoffDerivation : Type uDerivation}
    {chargeSource : ChargeDerivation}
    {chargeObtains : ChargeDerivation → Prop}
    {hallSource : HallDerivation}
    {hallObtains : HallDerivation → Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation → Prop}
    (composition :
      context.SourceSensitiveFunctionalChargeSupportedFractionalHallChargeAt
        chargeModel model chargeSource chargeObtains hallSource hallObtains
          handoffSource handoffObtains) :
    model.hallFluidAtFilling model.system model.filling model.regime ∧
      model.localizedQuasiholeIn model.quasihole model.system model.regime ∧
        model.chargeAssignment.admissibleCarrier
            model.quasihole model.regime ∧
          model.chargeAssignment.carriesCharge
              model.quasihole
                (model.chargeAt model.quasihole model.regime)
                  model.regime ∧
            0 < model.filling ∧
              model.filling < 1 ∧
                0 < model.electronChargeMagnitude ∧
                  model.chargeAt model.quasihole model.regime =
                      model.filling * model.electronChargeMagnitude ∧
                    0 < model.chargeAt model.quasihole model.regime ∧
                      model.chargeAt model.quasihole model.regime <
                        model.electronChargeMagnitude := by
  rcases composition.2.2.2.1 with
    ⟨⟨fluid, localized⟩, ⟨positiveFilling, properFilling⟩,
      positiveReference, _assignment, exactCharge,
      ⟨admissible, fractionalSector⟩, positiveCharge, subelectron⟩
  have selectedSector :
      model.chargeAssignment.carriesCharge
        model.quasihole
          (model.chargeAt model.quasihole model.regime)
            model.regime := by
    rw [exactCharge]
    exact fractionalSector
  exact
    ⟨fluid, localized, admissible, selectedSector,
      positiveFilling, properFilling, positiveReference,
      exactCharge, positiveCharge, subelectron⟩

theorem established_fractional_charge_reconstructs_complete_route
    {model :
      FractionalHallQuasiholeChargeModel System Quasihole Regime}
    (established :
      context.EstablishedFractionalHallQuasiholeChargeAt model) :
    context.FractionalHallQuasiholeChargeRouteApplicableAt model :=
  ⟨established.1.1, established.1.2.1, established.1.2.2.1,
    established.1.2.2.2, established.2.1,
    (fun _setup _proper _positive => established.2.2.1)⟩

/-- The output-led endpoint reconstructs the structural explanation. -/
theorem established_fractional_charge_realizes_structural_explanation
    {model :
      FractionalHallQuasiholeChargeModel System Quasihole Regime}
    (established :
      context.EstablishedFractionalHallQuasiholeChargeAt model) :
    context.DirectStructuralFractionalHallChargeExplanationAt model :=
  context.applicable_route_realizes_structural_fractional_hall_charge
    (context.established_fractional_charge_reconstructs_complete_route
      established)

theorem established_fractional_charge_exposes_selected_semantics
    {model :
      FractionalHallQuasiholeChargeModel System Quasihole Regime}
    (established :
      context.EstablishedFractionalHallQuasiholeChargeAt model) :
    context.SelectedFractionalHallQuasiholeChargeSemanticsAt model :=
  established.1.1

theorem established_fractional_charge_exposes_complete_route
    {model :
      FractionalHallQuasiholeChargeModel System Quasihole Regime}
    (established :
      context.EstablishedFractionalHallQuasiholeChargeAt model) :
    context.FractionalHallQuasiholeChargeRouteApplicableAt model :=
  context.established_fractional_charge_reconstructs_complete_route established

theorem established_fractional_charge_exposes_charge_assignment
    {model :
      FractionalHallQuasiholeChargeModel System Quasihole Regime}
    (established :
      context.EstablishedFractionalHallQuasiholeChargeAt model) :
    model.chargeAssignment.EstablishedFunctionalChargeAssignmentAt
      model.selectedChargeModel :=
  established.2.1

theorem established_fractional_charge_exposes_exact_value
    {model :
      FractionalHallQuasiholeChargeModel System Quasihole Regime}
    (established :
      context.EstablishedFractionalHallQuasiholeChargeAt model) :
    model.chargeAt model.quasihole model.regime =
      model.filling * model.electronChargeMagnitude :=
  established.2.2.1

theorem established_fractional_charge_exposes_selected_sector
    {model :
      FractionalHallQuasiholeChargeModel System Quasihole Regime}
    (established :
      context.EstablishedFractionalHallQuasiholeChargeAt model) :
    model.chargeAssignment.OccupiesChargeSectorAt
      model.quasihole
        (model.filling * model.electronChargeMagnitude) model.regime :=
  established.2.2.2.1

theorem established_fractional_charge_exposes_strict_magnitude_bounds
    {model :
      FractionalHallQuasiholeChargeModel System Quasihole Regime}
    (established :
      context.EstablishedFractionalHallQuasiholeChargeAt model) :
    0 < model.chargeAt model.quasihole model.regime ∧
      model.chargeAt model.quasihole model.regime <
        model.electronChargeMagnitude :=
  established.2.2.2.2

def theoryAt
    (_context :
      FractionalHallQuasiholeChargeContext System Quasihole Regime)
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      FractionalHallQuasiholeChargeModel System Quasihole Regime) :
    FractionalHallQuasiholeChargeTheory
      Theory System Quasihole Regime :=
  ⟨theory, model⟩

def worldAt
    (_context :
      FractionalHallQuasiholeChargeContext System Quasihole Regime)
    {World : Type uWorld}
    (world : World)
    (model :
      FractionalHallQuasiholeChargeModel System Quasihole Regime) :
    FractionalHallQuasiholeChargeWorld
      World System Quasihole Regime :=
  ⟨world, model⟩

def ClaimHoldsAt
    (model :
      FractionalHallQuasiholeChargeModel System Quasihole Regime) :
    FractionalHallQuasiholeChargeClaim → Prop
  | .selectedFractionalHallQuasiholeChargeSemantics =>
      context.SelectedFractionalHallQuasiholeChargeSemanticsAt model
  | .hallQuasiholeSetup =>
      context.HallQuasiholeSetupAt model
  | .properFractionalFilling =>
      ProperFractionAt model.filling
  | .positiveReferenceCharge =>
      PositiveReferenceChargeAt model.electronChargeMagnitude
  | .establishedChargeAssignment =>
      model.chargeAssignment.EstablishedFunctionalChargeAssignmentAt
        model.selectedChargeModel
  | .chargeIdentificationCalculation =>
      context.FractionalChargeIdentificationCalculationAt model
  | .routeApplicable =>
      context.FractionalHallQuasiholeChargeRouteApplicableAt model
  | .exactFractionalCharge =>
      model.chargeAt model.quasihole model.regime =
        model.filling * model.electronChargeMagnitude
  | .selectedFractionalChargeSector =>
      model.chargeAssignment.OccupiesChargeSectorAt
        model.quasihole
          (model.filling * model.electronChargeMagnitude) model.regime
  | .positiveQuasiholeCharge =>
      0 < model.chargeAt model.quasihole model.regime
  | .subelectronChargeMagnitude =>
      model.chargeAt model.quasihole model.regime <
        model.electronChargeMagnitude
  | .establishedFractionalCharge =>
      context.EstablishedFractionalHallQuasiholeChargeAt model
  | .nonvacuousFractionalCharge =>
      context.NonvacuousFractionalHallQuasiholeChargeAt model

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FractionalHallQuasiholeChargeInterpretation
        Theory World System Quasihole Regime) :
    TheoryModelContext
      (FractionalHallQuasiholeChargeWorld
        World System Quasihole Regime)
      (FractionalHallQuasiholeChargeTheory
        Theory System Quasihole Regime)
      (FractionalHallQuasiholeChargeModel
        System Quasihole Regime)
      FractionalHallQuasiholeChargeClaim Unit where
  modelOf model theoryUse :=
    theoryUse.model = model ∧
      context.SelectedFractionalHallQuasiholeSetupAt model ∧
        interpretation.theoryUsesFractionalChargeModel
          theoryUse.theory model
  represents model representedWorld _ :=
    representedWorld.model = model ∧
      context.SelectedFractionalHallQuasiholeSetupAt model ∧
        interpretation.fractionalChargeModelRepresentsWorld
          model representedWorld.world
  modelEntails model claim _ :=
    context.SelectedFractionalHallQuasiholeChargeSemanticsAt model ∧
      context.ClaimHoldsAt model claim
  theoryEntails theoryUse claim _ :=
    interpretation.theoryUsesFractionalChargeModel
        theoryUse.theory theoryUse.model ∧
      interpretation.theoryClaim
        theoryUse.theory theoryUse.model claim
  trueIn representedWorld claim _ :=
    interpretation.fractionalChargeModelRepresentsWorld
        representedWorld.model representedWorld.world ∧
      interpretation.physicalClaim
        representedWorld.world representedWorld.model claim

theorem established_fractional_charge_realizes_every_shared_claim
    {model :
      FractionalHallQuasiholeChargeModel System Quasihole Regime}
    (established :
      context.EstablishedFractionalHallQuasiholeChargeAt model) :
    ∀ claim, context.ClaimHoldsAt model claim := by
  intro claim
  cases claim with
  | selectedFractionalHallQuasiholeChargeSemantics =>
      exact established.1.1
  | hallQuasiholeSetup => exact established.1.2.1
  | properFractionalFilling => exact established.1.2.2.1
  | positiveReferenceCharge => exact established.1.2.2.2
  | establishedChargeAssignment => exact established.2.1
  | chargeIdentificationCalculation =>
      exact fun _setup _proper _positive => established.2.2.1
  | routeApplicable =>
      exact context.established_fractional_charge_reconstructs_complete_route established
  | exactFractionalCharge => exact established.2.2.1
  | selectedFractionalChargeSector => exact established.2.2.2.1
  | positiveQuasiholeCharge => exact established.2.2.2.2.1
  | subelectronChargeMagnitude => exact established.2.2.2.2.2
  | establishedFractionalCharge => exact established
  | nonvacuousFractionalCharge =>
      exact
        context
          |>.established_fractional_charge_exhibits_nonvacuous_fractional_hall_quasihole_charge
            established

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FractionalHallQuasiholeChargeInterpretation
        Theory World System Quasihole Regime)
    (theory : Theory)
    (world : World)
    (model :
      FractionalHallQuasiholeChargeModel System Quasihole Regime) :
    Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (context.theoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (context.worldAt world model) ()

def TheoryModelGroundedFractionalHallQuasiholeChargeAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FractionalHallQuasiholeChargeInterpretation
        Theory World System Quasihole Regime)
    (theory : Theory)
    (world : World)
    (model :
      FractionalHallQuasiholeChargeModel System Quasihole Regime) :
    Prop :=
  context.EstablishedFractionalHallQuasiholeChargeAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FractionalHallQuasiholeChargeInterpretation
        Theory World System Quasihole Regime)
    (theory : Theory)
    (world : World)
    (model :
      FractionalHallQuasiholeChargeModel System Quasihole Regime)
    (setup : context.SelectedFractionalHallQuasiholeSetupAt model)
    (theoryUses :
      interpretation.theoryUsesFractionalChargeModel theory model)
    (represents :
      interpretation.fractionalChargeModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (context.theoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (context.worldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, setup, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, setup, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion.2⟩

theorem theory_model_grounding_exposes_selected_hall_quasihole_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FractionalHallQuasiholeChargeInterpretation
        Theory World System Quasihole Regime)
    {theory : Theory} {world : World}
    {model : FractionalHallQuasiholeChargeModel System Quasihole Regime}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedFractionalHallQuasiholeSetupAt model :=
  grounding.1.1.2.1

theorem established_fractional_charge_and_grounding_establish_grounded_result
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      FractionalHallQuasiholeChargeInterpretation
        Theory World System Quasihole Regime}
    {theory : Theory}
    {world : World}
    {model :
      FractionalHallQuasiholeChargeModel System Quasihole Regime}
    (established :
      context.EstablishedFractionalHallQuasiholeChargeAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedFractionalHallQuasiholeChargeAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_fractional_charge_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      FractionalHallQuasiholeChargeInterpretation
        Theory World System Quasihole Regime}
    {theory : Theory}
    {world : World}
    {model :
      FractionalHallQuasiholeChargeModel System Quasihole Regime}
    (grounded :
      context.TheoryModelGroundedFractionalHallQuasiholeChargeAt
        interpretation theory world model) :
    context.FractionalHallQuasiholeChargeRouteApplicableAt model :=
  context.established_fractional_charge_reconstructs_complete_route grounded.1

theorem grounded_fractional_charge_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      FractionalHallQuasiholeChargeInterpretation
        Theory World System Quasihole Regime}
    {theory : Theory}
    {world : World}
    {model :
      FractionalHallQuasiholeChargeModel System Quasihole Regime}
    (grounded :
      context.TheoryModelGroundedFractionalHallQuasiholeChargeAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_fractional_charge_transfers_every_claim_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      FractionalHallQuasiholeChargeInterpretation
        Theory World System Quasihole Regime)
    {theory : Theory}
    {world : World}
    {model :
      FractionalHallQuasiholeChargeModel System Quasihole Regime}
    (grounded :
      context.TheoryModelGroundedFractionalHallQuasiholeChargeAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (context.theoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (context.worldAt world model) claim () := by
  intro claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨grounded.1.1.1,
      context.established_fractional_charge_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (context.theoryAt theory model)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (context.worldAt world model)
        claim () modelConclusion grounded.2.2⟩

namespace Countermodels

noncomputable def missingAssignmentContext :
    FractionalHallQuasiholeChargeContext Unit Unit Unit where
  selectedSystem := ()
  selectedQuasihole := ()
  selectedFilling := (1 : Real) / 2
  selectedElectronChargeMagnitude := 1
  selectedRegime := ()
  chargeAssignment :=
    ChargeAssignmentContext.ofFunction
      (fun _ _ => False) (fun _ _ => (1 : Real) / 2) () ()
  chargeAt := fun _ _ => (1 : Real) / 2
  hallFluidAtFilling := fun _ _ _ => True
  localizedQuasiholeIn := fun _ _ _ => True

noncomputable def missingAssignmentModel :=
  missingAssignmentContext.calculationModel

theorem exact_fractional_value_without_charge_assignment_is_not_applicable :
    missingAssignmentModel.chargeAt
        missingAssignmentModel.quasihole missingAssignmentModel.regime =
          missingAssignmentModel.filling *
            missingAssignmentModel.electronChargeMagnitude ∧
      ¬missingAssignmentContext.FractionalHallQuasiholeChargeRouteApplicableAt
        missingAssignmentModel := by
  constructor
  · norm_num [missingAssignmentModel, missingAssignmentContext,
      calculationModel]
  · intro route
    have assignment := route.2.2.2.2.1
    exact assignment.2.2.1.1

noncomputable def unitFillingContext :
    FractionalHallQuasiholeChargeContext Unit Unit Unit where
  selectedSystem := ()
  selectedQuasihole := ()
  selectedFilling := 1
  selectedElectronChargeMagnitude := 1
  selectedRegime := ()
  chargeAssignment :=
    ChargeAssignmentContext.ofFunction
      (fun _ _ => True) (fun _ _ => (1 : Real)) () ()
  chargeAt := fun _ _ => 1
  hallFluidAtFilling := fun _ _ _ => True
  localizedQuasiholeIn := fun _ _ _ => True

noncomputable def unitFillingModel := unitFillingContext.calculationModel

theorem assignment_and_exact_value_at_unit_filling_do_not_establish_fractionality :
    unitFillingModel.chargeAssignment.EstablishedFunctionalChargeAssignmentAt
        unitFillingModel.selectedChargeModel ∧
      unitFillingModel.chargeAt
          unitFillingModel.quasihole unitFillingModel.regime =
        unitFillingModel.filling *
          unitFillingModel.electronChargeMagnitude ∧
        ¬unitFillingContext.EstablishedFractionalHallQuasiholeChargeAt
          unitFillingModel := by
  have realization :
      unitFillingModel.chargeAssignment.FunctionallyRealizedBy
        unitFillingModel.chargeAt :=
    ChargeAssignmentContext.ofFunction_is_functionally_realized_by
      (fun _ : Unit => fun _ : Unit => True)
      (fun _ : Unit => fun _ : Unit => (1 : Real)) () ()
  have assignment :=
    unitFillingModel.chargeAssignment
      |>.applicable_route_establishes_functional_charge_assignment
        (unitFillingModel.chargeAssignment
          |>.functional_realization_by_and_admissibility_make_route_applicable
            realization trivial)
  exact
    ⟨assignment,
      by norm_num [unitFillingModel, unitFillingContext, calculationModel],
      by
        intro established
        exact lt_irrefl (1 : Real) established.1.2.2.1.2⟩

noncomputable def completedContext :
    FractionalHallQuasiholeChargeContext Unit Unit Unit where
  selectedSystem := ()
  selectedQuasihole := ()
  selectedFilling := (1 : Real) / 2
  selectedElectronChargeMagnitude := 1
  selectedRegime := ()
  chargeAssignment :=
    ChargeAssignmentContext.ofFunction
      (fun _ _ => True) (fun _ _ => (1 : Real) / 2) () ()
  chargeAt := fun _ _ => (1 : Real) / 2
  hallFluidAtFilling := fun _ _ _ => True
  localizedQuasiholeIn := fun _ _ _ => True

noncomputable def completedModel := completedContext.calculationModel

def rejectingInterpretation :
    FractionalHallQuasiholeChargeInterpretation
      Unit Unit Unit Unit Unit where
  theoryUsesFractionalChargeModel := fun _ _ => False
  fractionalChargeModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => False
  physicalClaim := fun _ _ _ => False

noncomputable def completedRoute :
    completedContext.FractionalHallQuasiholeChargeRouteApplicableAt
      completedModel := by
  have realization :
      completedModel.chargeAssignment.FunctionallyRealizedBy
        completedModel.chargeAt :=
    ChargeAssignmentContext.ofFunction_is_functionally_realized_by
      (fun _ : Unit => fun _ : Unit => True)
      (fun _ : Unit => fun _ : Unit => (1 : Real) / 2) () ()
  have assignment :=
    completedModel.chargeAssignment
      |>.applicable_route_establishes_functional_charge_assignment
        (completedModel.chargeAssignment
          |>.functional_realization_by_and_admissibility_make_route_applicable
            realization trivial)
  apply
    completedContext.setup_assignment_and_calculation_make_route_applicable
  · rfl
  · exact ⟨trivial, trivial⟩
  · constructor <;> norm_num [completedModel, completedContext,
      calculationModel, ProperFractionAt]
  · norm_num [completedModel, completedContext, calculationModel,
      PositiveReferenceChargeAt]
  · exact assignment
  · intro _ _ _
    norm_num [completedModel, completedContext, calculationModel]

noncomputable def completedResult :
    completedContext.EstablishedFractionalHallQuasiholeChargeAt
      completedModel :=
  completedContext
    |>.applicable_route_establishes_fractional_hall_quasihole_charge
      completedRoute

theorem completed_fractional_charge_realizes_structural_explanation :
    completedContext.DirectStructuralFractionalHallChargeExplanationAt
      completedModel :=
  completedContext.established_fractional_charge_realizes_structural_explanation
    completedResult

/-!
The completed charge endpoint, technical route, and ordinary explanation do
not determine which paper-local charge-identification derivation obtained.
-/
theorem
    completed_fractional_charge_route_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    completedContext.FractionalHallQuasiholeChargeRouteApplicableAt
        completedModel ∧
      completedContext.EstablishedFractionalHallQuasiholeChargeAt
          completedModel ∧
        completedContext.DirectStructuralFractionalHallChargeExplanationAt
            completedModel ∧
          ¬(completedContext
            |>.DirectSourceStructuralFractionalHallChargeExplanationAt
              completedModel () (fun _ : Unit => False)) := by
  refine
    ⟨completedRoute, completedResult,
      completed_fractional_charge_realizes_structural_explanation, ?_⟩
  intro sourced
  exact
    completedContext
      |>.source_structural_fractional_hall_charge_explanation_exposes_derivation
        sourced

theorem completed_fractional_charge_route_does_not_supply_grounding :
    completedContext.EstablishedFractionalHallQuasiholeChargeAt
        completedModel ∧
      ¬completedContext.TheoryModelGroundingAt
        rejectingInterpretation () () completedModel := by
  refine ⟨completedResult, ?_⟩
  intro grounding
  exact grounding.1.1.2.2

def allClaimsDeclaredTrue :
    FractionalHallQuasiholeChargeInterpretation
      Unit Unit Unit Unit Unit where
  theoryUsesFractionalChargeModel := fun _ _ => True
  fractionalChargeModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

noncomputable def setupGroundingWithoutFractionalChargeRoute :
    missingAssignmentContext.TheoryModelGroundingAt
      allClaimsDeclaredTrue () () missingAssignmentModel := by
  apply
    missingAssignmentContext.theory_model_inputs_establish_grounding
      allClaimsDeclaredTrue () () missingAssignmentModel
  · exact
      ⟨rfl, ⟨trivial, trivial⟩,
        by norm_num [missingAssignmentModel, missingAssignmentContext,
          calculationModel, ProperFractionAt],
        by norm_num [missingAssignmentModel, missingAssignmentContext,
          calculationModel, PositiveReferenceChargeAt]⟩
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_fractional_charge_route :
    missingAssignmentContext.TheoryModelGroundingAt
        allClaimsDeclaredTrue () () missingAssignmentModel ∧
      ¬missingAssignmentContext.FractionalHallQuasiholeChargeRouteApplicableAt
        missingAssignmentModel :=
  ⟨setupGroundingWithoutFractionalChargeRoute,
    exact_fractional_value_without_charge_assignment_is_not_applicable.2⟩

theorem selected_hall_quasihole_setup_can_ground_without_charge_assignment :
    missingAssignmentContext.SelectedFractionalHallQuasiholeSetupAt
        missingAssignmentModel ∧
      missingAssignmentContext.TheoryModelGroundingAt
          allClaimsDeclaredTrue () () missingAssignmentModel ∧
        ¬missingAssignmentContext.FractionalHallQuasiholeChargeRouteApplicableAt
            missingAssignmentModel ∧
          ¬missingAssignmentContext.EstablishedFractionalHallQuasiholeChargeAt
            missingAssignmentModel := by
  refine
    ⟨missingAssignmentContext
        |>.theory_model_grounding_exposes_selected_hall_quasihole_setup
          allClaimsDeclaredTrue setupGroundingWithoutFractionalChargeRoute,
      setupGroundingWithoutFractionalChargeRoute,
      exact_fractional_value_without_charge_assignment_is_not_applicable.2,
      ?_⟩
  intro established
  exact exact_fractional_value_without_charge_assignment_is_not_applicable.2
    (missingAssignmentContext
      |>.established_fractional_charge_reconstructs_complete_route established)

theorem theory_and_world_claims_do_not_reconstruct_fractional_charge_route :
    let semantics :=
      missingAssignmentContext.toTheoryModelContext allClaimsDeclaredTrue
    (∀ claim,
      semantics.theoryEntails
        (missingAssignmentContext.theoryAt () missingAssignmentModel)
          claim ()) ∧
      (∀ claim,
        semantics.trueIn
          (missingAssignmentContext.worldAt () missingAssignmentModel)
            claim ()) ∧
        ¬missingAssignmentContext.FractionalHallQuasiholeChargeRouteApplicableAt
          missingAssignmentModel := by
  dsimp
  constructor
  · intro claim
    exact ⟨trivial, trivial⟩
  · constructor
    · intro claim
      exact ⟨trivial, trivial⟩
    · exact
        exact_fractional_value_without_charge_assignment_is_not_applicable.2

noncomputable def vacuousIdentificationContext :
    FractionalHallQuasiholeChargeContext Unit Unit Unit :=
  { completedContext with hallFluidAtFilling := fun _ _ _ => False }

noncomputable def vacuousIdentificationModel :=
  vacuousIdentificationContext.calculationModel

theorem
    implication_valued_charge_identification_without_hall_setup_is_not_directly_nonvacuous :
    vacuousIdentificationContext.FractionalChargeIdentificationCalculationAt
        vacuousIdentificationModel ∧
      ¬vacuousIdentificationContext.NonvacuousFractionalHallQuasiholeChargeAt
        vacuousIdentificationModel := by
  constructor <;>
    simp [
      FractionalChargeIdentificationCalculationAt,
      NonvacuousFractionalHallQuasiholeChargeAt,
      HallQuasiholeSetupAt,
      vacuousIdentificationModel, vacuousIdentificationContext,
      completedContext, calculationModel]

noncomputable def outputsWithoutHallSetupAssignment :
    vacuousIdentificationModel.chargeAssignment.EstablishedFunctionalChargeAssignmentAt
      vacuousIdentificationModel.selectedChargeModel := by
  simpa [vacuousIdentificationModel, vacuousIdentificationContext,
    completedModel, completedContext, calculationModel,
    FractionalHallQuasiholeChargeModel.selectedChargeModel] using
      completedResult.2.1

theorem fractional_outputs_without_selected_hall_setup_cannot_ground :
    vacuousIdentificationModel.chargeAssignment.EstablishedFunctionalChargeAssignmentAt
        vacuousIdentificationModel.selectedChargeModel ∧
      vacuousIdentificationModel.chargeAt
          vacuousIdentificationModel.quasihole vacuousIdentificationModel.regime =
        vacuousIdentificationModel.filling *
          vacuousIdentificationModel.electronChargeMagnitude ∧
        vacuousIdentificationModel.chargeAssignment.OccupiesChargeSectorAt
            vacuousIdentificationModel.quasihole
              (vacuousIdentificationModel.filling *
                vacuousIdentificationModel.electronChargeMagnitude)
              vacuousIdentificationModel.regime ∧
          0 < vacuousIdentificationModel.chargeAt
              vacuousIdentificationModel.quasihole
                vacuousIdentificationModel.regime ∧
            vacuousIdentificationModel.chargeAt
                vacuousIdentificationModel.quasihole
                  vacuousIdentificationModel.regime <
              vacuousIdentificationModel.electronChargeMagnitude ∧
              ¬vacuousIdentificationContext.TheoryModelGroundingAt
                allClaimsDeclaredTrue () () vacuousIdentificationModel := by
  have exactCharge :
      vacuousIdentificationModel.chargeAt
          vacuousIdentificationModel.quasihole vacuousIdentificationModel.regime =
        vacuousIdentificationModel.filling *
          vacuousIdentificationModel.electronChargeMagnitude := by
    norm_num [vacuousIdentificationModel, vacuousIdentificationContext,
      completedContext, calculationModel]
  have selectedSector :=
    vacuousIdentificationModel.chargeAssignment
      |>.established_assignment_occupies_selected_charge_sector
        outputsWithoutHallSetupAssignment
  refine
    ⟨outputsWithoutHallSetupAssignment, exactCharge, ?_, ?_, ?_, ?_⟩
  · rw [← exactCharge]
    simpa [FractionalHallQuasiholeChargeModel.selectedChargeModel,
      ChargeAssignmentContext.modelAt] using selectedSector
  · norm_num [vacuousIdentificationModel, vacuousIdentificationContext,
      completedContext, calculationModel]
  · norm_num [vacuousIdentificationModel, vacuousIdentificationContext,
      completedContext, calculationModel]
  · intro grounding
    have setup :=
      vacuousIdentificationContext
        |>.theory_model_grounding_exposes_selected_hall_quasihole_setup
          allClaimsDeclaredTrue grounding
    exact setup.2.1.1

/--
The localized occupied charge sector and all strict fractional outputs hold,
but the selected Hall fluid is absent. The phenomenon therefore obtains
without being structurally explained by this Hall route.
-/
theorem fractional_charge_outputs_without_hall_fluid_do_not_structurally_explain_charge :
    ((vacuousIdentificationContext.toStructuralExplanationContext
        vacuousIdentificationModel)
      |>.phenomenonObtains vacuousIdentificationModel
        (vacuousIdentificationModel
          |>.selectedLocalizedFractionalChargePhenomenon)
        vacuousIdentificationModel.regime) ∧
      ¬(vacuousIdentificationContext
        |>.DirectStructuralFractionalHallChargeExplanationAt
          vacuousIdentificationModel) := by
  have outputs := fractional_outputs_without_selected_hall_setup_cannot_ground
  have selectedSector :
      vacuousIdentificationModel.chargeAssignment.OccupiesChargeSectorAt
        vacuousIdentificationModel.quasihole
          (vacuousIdentificationModel.chargeAt
            vacuousIdentificationModel.quasihole
              vacuousIdentificationModel.regime)
          vacuousIdentificationModel.regime := by
    rw [outputs.2.1]
    exact outputs.2.2.1
  constructor
  · exact
      ⟨rfl, rfl, rfl, trivial, outputs.1, outputs.2.1,
        selectedSector, outputs.2.2.2.1, outputs.2.2.2.2.1⟩
  · intro explanation
    rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
    have route := satisfies.2.2.2
    exact route.2.1.1

noncomputable def selectedSemanticsContext :
    FractionalHallQuasiholeChargeContext Bool Bool Bool where
  selectedSystem := false
  selectedQuasihole := false
  selectedFilling := (1 : Real) / 3
  selectedElectronChargeMagnitude := 1
  selectedRegime := false
  chargeAssignment :=
    { selectedChargeAt := fun _ _ => (1 : Real) / 3
      selectedCarrier := false
      selectedRegime := false
      admissibleCarrier := fun quasihole regime =>
        quasihole = false ∧ regime = false
      carriesCharge := fun quasihole charge regime =>
        quasihole = false ∧
          charge = (1 : Real) / 3 ∧ regime = false }
  chargeAt := fun _ _ => (1 : Real) / 3
  hallFluidAtFilling := fun system filling regime =>
    system = false ∧ filling = (1 : Real) / 3 ∧ regime = false
  localizedQuasiholeIn := fun quasihole system regime =>
    quasihole = false ∧ system = false ∧ regime = false

noncomputable def selectedSemanticsModel :=
  selectedSemanticsContext.calculationModel

noncomputable def changedSystemModel :=
  { selectedSemanticsModel with system := true }

noncomputable def changedQuasiholeModel :=
  { selectedSemanticsModel with quasihole := true }

noncomputable def changedFillingModel :=
  { selectedSemanticsModel with filling := (1 : Real) / 2 }

noncomputable def changedElectronChargeMagnitudeModel :=
  { selectedSemanticsModel with electronChargeMagnitude := 2 }

noncomputable def changedRegimeModel :=
  { selectedSemanticsModel with regime := true }

noncomputable def changedNestedSelectedChargeMapModel :=
  { selectedSemanticsModel with
      chargeAssignment :=
        { selectedSemanticsModel.chargeAssignment with
          selectedChargeAt := fun _ _ => (1 : Real) / 2 } }

noncomputable def changedNestedSelectedCarrierModel :=
  { selectedSemanticsModel with
      chargeAssignment :=
        { selectedSemanticsModel.chargeAssignment with
          selectedCarrier := true } }

noncomputable def changedNestedSelectedRegimeModel :=
  { selectedSemanticsModel with
      chargeAssignment :=
        { selectedSemanticsModel.chargeAssignment with
          selectedRegime := true } }

noncomputable def changedAdmissibleCarrierModel :=
  { selectedSemanticsModel with
      chargeAssignment :=
        { selectedSemanticsModel.chargeAssignment with
          admissibleCarrier := fun _ _ => True } }

noncomputable def changedCarriesChargeModel :=
  { selectedSemanticsModel with
      chargeAssignment :=
        { selectedSemanticsModel.chargeAssignment with
          carriesCharge := fun _ _ _ => True } }

noncomputable def changedChargeAtModel :=
  { selectedSemanticsModel with
      chargeAt := fun _ _ => (1 : Real) / 2 }

noncomputable def changedHallFluidModel :=
  { selectedSemanticsModel with hallFluidAtFilling := fun _ _ _ => True }

noncomputable def changedLocalizedQuasiholeModel :=
  { selectedSemanticsModel with localizedQuasiholeIn := fun _ _ _ => True }

theorem all_three_nested_charge_selection_data_are_observable :
    (¬selectedSemanticsContext.SelectedFractionalHallQuasiholeChargeSemanticsAt
        changedNestedSelectedChargeMapModel) ∧
      (¬selectedSemanticsContext.SelectedFractionalHallQuasiholeChargeSemanticsAt
        changedNestedSelectedCarrierModel) ∧
      ¬selectedSemanticsContext.SelectedFractionalHallQuasiholeChargeSemanticsAt
        changedNestedSelectedRegimeModel := by
  refine ⟨?_, ?_, ?_⟩
  · intro selected
    have changed :=
      congrArg
        (fun model =>
          model.chargeAssignment.selectedChargeAt false false)
        selected
    norm_num [changedNestedSelectedChargeMapModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.chargeAssignment.selectedCarrier) selected
    cases changed
  · intro selected
    have changed :=
      congrArg (fun model => model.chargeAssignment.selectedRegime) selected
    cases changed

theorem selected_fractional_charge_indices_and_relations_are_not_semantically_inert :
    selectedSemanticsContext.SelectedFractionalHallQuasiholeChargeSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedFractionalHallQuasiholeChargeSemanticsAt
        changedSystemModel) ∧
      (¬selectedSemanticsContext.SelectedFractionalHallQuasiholeChargeSemanticsAt
        changedQuasiholeModel) ∧
      (¬selectedSemanticsContext.SelectedFractionalHallQuasiholeChargeSemanticsAt
        changedFillingModel) ∧
      (¬selectedSemanticsContext.SelectedFractionalHallQuasiholeChargeSemanticsAt
        changedElectronChargeMagnitudeModel) ∧
      (¬selectedSemanticsContext.SelectedFractionalHallQuasiholeChargeSemanticsAt
        changedRegimeModel) ∧
      (¬selectedSemanticsContext.SelectedFractionalHallQuasiholeChargeSemanticsAt
        changedNestedSelectedChargeMapModel) ∧
      (¬selectedSemanticsContext.SelectedFractionalHallQuasiholeChargeSemanticsAt
        changedNestedSelectedCarrierModel) ∧
      (¬selectedSemanticsContext.SelectedFractionalHallQuasiholeChargeSemanticsAt
        changedNestedSelectedRegimeModel) ∧
      (¬selectedSemanticsContext.SelectedFractionalHallQuasiholeChargeSemanticsAt
        changedAdmissibleCarrierModel) ∧
      (¬selectedSemanticsContext.SelectedFractionalHallQuasiholeChargeSemanticsAt
        changedCarriesChargeModel) ∧
      (¬selectedSemanticsContext.SelectedFractionalHallQuasiholeChargeSemanticsAt
        changedChargeAtModel) ∧
      (¬selectedSemanticsContext.SelectedFractionalHallQuasiholeChargeSemanticsAt
        changedHallFluidModel) ∧
      (¬selectedSemanticsContext.SelectedFractionalHallQuasiholeChargeSemanticsAt
        changedLocalizedQuasiholeModel) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg (fun model => model.system) selected
    cases changed
  · intro selected
    have changed := congrArg (fun model => model.quasihole) selected
    cases changed
  · intro selected
    have changed := congrArg (fun model => model.filling) selected
    norm_num [changedFillingModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.electronChargeMagnitude) selected
    norm_num [changedElectronChargeMagnitudeModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed := congrArg (fun model => model.regime) selected
    cases changed
  · exact all_three_nested_charge_selection_data_are_observable.1
  · exact all_three_nested_charge_selection_data_are_observable.2.1
  · exact all_three_nested_charge_selection_data_are_observable.2.2
  · intro selected
    have changed :=
      congrArg
        (fun model => model.chargeAssignment.admissibleCarrier true true)
        selected
    simp [changedAdmissibleCarrierModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model =>
          model.chargeAssignment.carriesCharge true 0 true)
        selected
    simp [changedCarriesChargeModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.chargeAt false false) selected
    norm_num [changedChargeAtModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.hallFluidAtFilling true 0 true) selected
    simp [changedHallFluidModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.localizedQuasiholeIn true true true) selected
    simp [changedLocalizedQuasiholeModel, selectedSemanticsModel,
      selectedSemanticsContext, calculationModel] at changed

/--
This finite model realizes the source-shaped physical endpoint: an actual
fractional Hall fluid, an actual localized hole, an inhabited functional
charge relation, and the exact one-third-electron charge conclusion.
-/
noncomputable def directFractionalChargeContext :
    FractionalHallQuasiholeChargeContext Bool Bool Bool where
  selectedSystem := false
  selectedQuasihole := false
  selectedFilling := (1 : Real) / 3
  selectedElectronChargeMagnitude := 1
  selectedRegime := false
  chargeAssignment :=
    ChargeAssignmentContext.ofFunction
      (fun quasihole regime => quasihole = false ∧ regime = false)
      (fun _ _ => (1 : Real) / 3) false false
  chargeAt := fun _ _ => (1 : Real) / 3
  hallFluidAtFilling := fun system filling regime =>
    system = false ∧ filling = (1 : Real) / 3 ∧ regime = false
  localizedQuasiholeIn := fun quasihole system regime =>
    quasihole = false ∧ system = false ∧ regime = false

noncomputable def directFractionalChargeModel :=
  directFractionalChargeContext.calculationModel

noncomputable def directFractionalChargeRoute :
    directFractionalChargeContext
      |>.FractionalHallQuasiholeChargeRouteApplicableAt
        directFractionalChargeModel := by
  have realization :
      directFractionalChargeModel.chargeAssignment.FunctionallyRealizedBy
        directFractionalChargeModel.chargeAssignment.selectedChargeAt := by
    simpa [directFractionalChargeModel, directFractionalChargeContext,
      calculationModel] using
      (ChargeAssignmentContext.ofFunction_is_functionally_realized_by
        (fun quasihole : Bool => fun regime : Bool =>
          quasihole = false ∧ regime = false)
        (fun _ : Bool => fun _ : Bool => (1 : Real) / 3)
        false false)
  have nestedAssignment :
      directFractionalChargeModel.chargeAssignment
        |>.EstablishedFunctionalChargeAssignmentAt
          directFractionalChargeModel.selectedChargeModel := by
    have applicable :=
      directFractionalChargeModel.chargeAssignment
        |>.functional_realization_by_and_admissibility_make_route_applicable
          realization (by
            norm_num [directFractionalChargeModel,
              directFractionalChargeContext, calculationModel,
              ChargeAssignmentContext.ofFunction])
    have established :=
      directFractionalChargeModel.chargeAssignment
        |>.applicable_route_establishes_functional_charge_assignment
          applicable
    simpa [FractionalHallQuasiholeChargeModel.selectedChargeModel,
      directFractionalChargeModel, directFractionalChargeContext,
      calculationModel, ChargeAssignmentContext.selectedModel,
      ChargeAssignmentContext.modelAt] using established
  apply
    directFractionalChargeContext
      |>.setup_assignment_and_calculation_make_route_applicable
  · rfl
  · constructor <;>
      simp [directFractionalChargeModel, directFractionalChargeContext,
        calculationModel]
  · constructor <;>
      norm_num [directFractionalChargeModel, directFractionalChargeContext,
        calculationModel, ProperFractionAt]
  · norm_num [directFractionalChargeModel, directFractionalChargeContext,
      calculationModel, PositiveReferenceChargeAt]
  · exact nestedAssignment
  · intro _setup _proper _positive
    norm_num [directFractionalChargeModel, directFractionalChargeContext,
      calculationModel]

noncomputable def directFractionalChargeResult :
    directFractionalChargeContext
      |>.EstablishedFractionalHallQuasiholeChargeAt
        directFractionalChargeModel :=
  directFractionalChargeContext
    |>.applicable_route_establishes_fractional_hall_quasihole_charge
      directFractionalChargeRoute

theorem
    direct_fractional_charge_model_exhibits_nonvacuous_fractional_hall_quasihole_charge :
    directFractionalChargeContext
      |>.NonvacuousFractionalHallQuasiholeChargeAt
        directFractionalChargeModel :=
  directFractionalChargeContext
    |>.established_fractional_charge_exhibits_nonvacuous_fractional_hall_quasihole_charge
      directFractionalChargeResult

inductive DirectRealizedFractionalChargeIndex where
  | system
  | quasihole
  | filling
  | electronChargeMagnitude
  | regime
deriving DecidableEq, Repr

noncomputable def modelWithChangedDirectRealizedFractionalChargeIndex
    (index : DirectRealizedFractionalChargeIndex) :
    FractionalHallQuasiholeChargeModel Bool Bool Bool :=
  match index with
  | .system => { directFractionalChargeModel with system := true }
  | .quasihole => { directFractionalChargeModel with quasihole := true }
  | .filling =>
      { directFractionalChargeModel with filling := (1 : Real) / 2 }
  | .electronChargeMagnitude =>
      { directFractionalChargeModel with electronChargeMagnitude := 2 }
  | .regime => { directFractionalChargeModel with regime := true }

inductive DirectRealizedFractionalChargeRelation where
  | admissibleCarrier
  | carriesCharge
  | chargeAt
  | hallFluidAtFilling
  | localizedQuasiholeIn
deriving DecidableEq, Repr

noncomputable def modelWithChangedDirectRealizedFractionalChargeRelation
    (relation : DirectRealizedFractionalChargeRelation) :
    FractionalHallQuasiholeChargeModel Bool Bool Bool :=
  match relation with
  | .admissibleCarrier =>
      { directFractionalChargeModel with
          chargeAssignment :=
            { directFractionalChargeModel.chargeAssignment with
                admissibleCarrier := fun _ _ => False } }
  | .carriesCharge =>
      { directFractionalChargeModel with
          chargeAssignment :=
            { directFractionalChargeModel.chargeAssignment with
                carriesCharge := fun _ _ _ => False } }
  | .chargeAt =>
      { directFractionalChargeModel with
          chargeAt := fun _ _ => (1 : Real) / 2 }
  | .hallFluidAtFilling =>
      { directFractionalChargeModel with
          hallFluidAtFilling := fun _ _ _ => False }
  | .localizedQuasiholeIn =>
      { directFractionalChargeModel with
          localizedQuasiholeIn := fun _ _ _ => False }

theorem
    every_realized_fractional_charge_index_directly_changes_nonvacuous_fractional_charge :
    ∀ index : DirectRealizedFractionalChargeIndex,
      directFractionalChargeContext.NonvacuousFractionalHallQuasiholeChargeAt
          directFractionalChargeModel ∧
        ¬directFractionalChargeContext.NonvacuousFractionalHallQuasiholeChargeAt
          (modelWithChangedDirectRealizedFractionalChargeIndex index) := by
  intro index
  constructor
  · exact
      direct_fractional_charge_model_exhibits_nonvacuous_fractional_hall_quasihole_charge
  · cases index <;>
      norm_num [
        NonvacuousFractionalHallQuasiholeChargeAt,
        HallQuasiholeSetupAt, ProperFractionAt,
        PositiveReferenceChargeAt,
        FractionalChargeIdentificationCalculationAt,
        FractionalHallQuasiholeChargeModel.selectedChargeModel,
        ChargeModel.NonvacuousFunctionalChargeAssignmentAt,
        ChargeModel.FunctionallyRealized,
        ChargeModel.SelectedCarrierAdmissible,
        ChargeAssignmentContext.OccupiesChargeSectorAt,
        ChargeAssignmentContext.modelAt,
        ChargeAssignmentContext.ofFunction,
        modelWithChangedDirectRealizedFractionalChargeIndex,
        directFractionalChargeModel, directFractionalChargeContext,
        calculationModel]

theorem
    every_realized_fractional_charge_relation_directly_changes_nonvacuous_fractional_charge :
    ∀ relation : DirectRealizedFractionalChargeRelation,
      directFractionalChargeContext.NonvacuousFractionalHallQuasiholeChargeAt
          directFractionalChargeModel ∧
        ¬directFractionalChargeContext.NonvacuousFractionalHallQuasiholeChargeAt
          (modelWithChangedDirectRealizedFractionalChargeRelation
            relation) := by
  intro relation
  constructor
  · exact
      direct_fractional_charge_model_exhibits_nonvacuous_fractional_hall_quasihole_charge
  · cases relation <;>
      norm_num [
        NonvacuousFractionalHallQuasiholeChargeAt,
        HallQuasiholeSetupAt, ProperFractionAt,
        PositiveReferenceChargeAt,
        FractionalChargeIdentificationCalculationAt,
        FractionalHallQuasiholeChargeModel.selectedChargeModel,
        ChargeModel.NonvacuousFunctionalChargeAssignmentAt,
        ChargeModel.FunctionallyRealized,
        ChargeModel.SelectedCarrierAdmissible,
        ChargeAssignmentContext.OccupiesChargeSectorAt,
        ChargeAssignmentContext.modelAt,
        ChargeAssignmentContext.ofFunction,
        modelWithChangedDirectRealizedFractionalChargeRelation,
        directFractionalChargeModel, directFractionalChargeContext,
        calculationModel]

theorem
    all_ten_realized_fractional_charge_components_directly_change_nonvacuous_fractional_charge :
    directFractionalChargeContext.NonvacuousFractionalHallQuasiholeChargeAt
        directFractionalChargeModel ∧
      (∀ index : DirectRealizedFractionalChargeIndex,
        ¬directFractionalChargeContext.NonvacuousFractionalHallQuasiholeChargeAt
          (modelWithChangedDirectRealizedFractionalChargeIndex index)) ∧
        ∀ relation : DirectRealizedFractionalChargeRelation,
          ¬directFractionalChargeContext.NonvacuousFractionalHallQuasiholeChargeAt
            (modelWithChangedDirectRealizedFractionalChargeRelation
              relation) := by
  constructor
  · exact
      direct_fractional_charge_model_exhibits_nonvacuous_fractional_hall_quasihole_charge
  constructor
  · intro index
    exact
      (every_realized_fractional_charge_index_directly_changes_nonvacuous_fractional_charge
        index).2
  · intro relation
    exact
      (every_realized_fractional_charge_relation_directly_changes_nonvacuous_fractional_charge
        relation).2

/--
The nested context's selected map, carrier, and regime are needed to bind the
complete exact assignment route, but the direct physical endpoint uses the
actual outer carrier, regime, map, and charge relation. Keeping this split
prevents semantic-selection data from being misreported as extra physics.
-/
inductive RetainedNestedChargeSelectionComponent where
  | selectedChargeMap
  | selectedCarrier
  | selectedRegime
deriving DecidableEq, Repr

noncomputable def modelWithChangedRetainedNestedChargeSelectionComponent
    (component : RetainedNestedChargeSelectionComponent) :
    FractionalHallQuasiholeChargeModel Bool Bool Bool :=
  match component with
  | .selectedChargeMap =>
      { directFractionalChargeModel with
          chargeAssignment :=
            { directFractionalChargeModel.chargeAssignment with
                selectedChargeAt := fun _ _ => (1 : Real) / 2 } }
  | .selectedCarrier =>
      { directFractionalChargeModel with
          chargeAssignment :=
            { directFractionalChargeModel.chargeAssignment with
                selectedCarrier := true } }
  | .selectedRegime =>
      { directFractionalChargeModel with
          chargeAssignment :=
            { directFractionalChargeModel.chargeAssignment with
                selectedRegime := true } }

theorem
    retained_nested_charge_selection_components_are_not_individually_direct_facts :
    ∀ component : RetainedNestedChargeSelectionComponent,
      directFractionalChargeContext.NonvacuousFractionalHallQuasiholeChargeAt
          directFractionalChargeModel ∧
        directFractionalChargeContext.NonvacuousFractionalHallQuasiholeChargeAt
          (modelWithChangedRetainedNestedChargeSelectionComponent
            component) := by
  intro component
  constructor
  · exact
      direct_fractional_charge_model_exhibits_nonvacuous_fractional_hall_quasihole_charge
  · cases component <;>
      simpa [
        NonvacuousFractionalHallQuasiholeChargeAt,
        FractionalHallQuasiholeChargeModel.selectedChargeModel,
        ChargeAssignmentContext.modelAt,
        modelWithChangedRetainedNestedChargeSelectionComponent,
        directFractionalChargeModel, directFractionalChargeContext,
        calculationModel] using
        direct_fractional_charge_model_exhibits_nonvacuous_fractional_hall_quasihole_charge

inductive PhysicalFractionalHallSystem where
  | laughlinPlasmaFluid
  | haldaneSphericalMonopoleFluid
  | arovasAdiabaticFluid
  | integerHallFluid
deriving DecidableEq

inductive PhysicalFractionalHallQuasihole where
  | insertedFluxQuasihole
  | fixedFieldSphericalQuasihole
  | adiabaticallyTransportedQuasihole
  | integerChargeExcitation
deriving DecidableEq

inductive PhysicalFractionalHallRegime where
  | plasmaScreeningRegime
  | sphericalMonopoleCountingRegime
  | adiabaticPhaseMatchingRegime
  | integerFillingRegime
deriving DecidableEq

def physicalHallCarrierAdmissible :
    PhysicalFractionalHallQuasihole → PhysicalFractionalHallRegime → Prop
  | .insertedFluxQuasihole, .plasmaScreeningRegime => True
  | .fixedFieldSphericalQuasihole, .sphericalMonopoleCountingRegime => True
  | .adiabaticallyTransportedQuasihole, .adiabaticPhaseMatchingRegime => True
  | .integerChargeExcitation, .integerFillingRegime => True
  | _, _ => False

noncomputable def physicalHallChargeAt :
    PhysicalFractionalHallQuasihole → PhysicalFractionalHallRegime → Real
  | .insertedFluxQuasihole, .plasmaScreeningRegime => (1 : Real) / 3
  | .fixedFieldSphericalQuasihole, .sphericalMonopoleCountingRegime =>
      (1 : Real) / 3
  | .adiabaticallyTransportedQuasihole, .adiabaticPhaseMatchingRegime =>
      (1 : Real) / 5
  | .integerChargeExcitation, .integerFillingRegime => 1
  | _, _ => 0

noncomputable def physicalLaughlinFractionalChargeContext :
    FractionalHallQuasiholeChargeContext
      PhysicalFractionalHallSystem PhysicalFractionalHallQuasihole
      PhysicalFractionalHallRegime where
  selectedSystem := .laughlinPlasmaFluid
  selectedQuasihole := .insertedFluxQuasihole
  selectedFilling := (1 : Real) / 3
  selectedElectronChargeMagnitude := 1
  selectedRegime := .plasmaScreeningRegime
  chargeAssignment :=
    ChargeAssignmentContext.ofFunction
      physicalHallCarrierAdmissible physicalHallChargeAt
        .insertedFluxQuasihole .plasmaScreeningRegime
  chargeAt := physicalHallChargeAt
  hallFluidAtFilling := fun system filling regime =>
    match system, regime with
    | .laughlinPlasmaFluid, .plasmaScreeningRegime => filling = (1 : Real) / 3
    | .haldaneSphericalMonopoleFluid, .sphericalMonopoleCountingRegime =>
        filling = (1 : Real) / 3
    | .arovasAdiabaticFluid, .adiabaticPhaseMatchingRegime =>
        filling = (1 : Real) / 5
    | .integerHallFluid, .integerFillingRegime => filling = 1
    | _, _ => False
  localizedQuasiholeIn := fun quasihole system regime =>
    match quasihole, system, regime with
    | .insertedFluxQuasihole, .laughlinPlasmaFluid,
        .plasmaScreeningRegime => True
    | .fixedFieldSphericalQuasihole, .haldaneSphericalMonopoleFluid,
        .sphericalMonopoleCountingRegime => True
    | .adiabaticallyTransportedQuasihole, .arovasAdiabaticFluid,
        .adiabaticPhaseMatchingRegime => True
    | .integerChargeExcitation, .integerHallFluid,
        .integerFillingRegime => True
    | _, _, _ => False

noncomputable def physicalLaughlinFractionalChargeModel :=
  physicalLaughlinFractionalChargeContext.calculationModel

noncomputable def physicalFractionalValueWithoutAssignmentContext :=
  { physicalLaughlinFractionalChargeContext with
    chargeAssignment :=
      ChargeAssignmentContext.ofFunction
        (fun _ _ => False) physicalHallChargeAt
          .insertedFluxQuasihole .plasmaScreeningRegime }

noncomputable def physicalFractionalValueWithoutAssignmentModel :=
  physicalFractionalValueWithoutAssignmentContext.calculationModel

noncomputable def physicalFractionalValueWithoutLocalizationContext :=
  { physicalLaughlinFractionalChargeContext with
    localizedQuasiholeIn := fun quasihole system regime =>
      match quasihole, system, regime with
      | .adiabaticallyTransportedQuasihole, .arovasAdiabaticFluid,
          .adiabaticPhaseMatchingRegime => True
      | .integerChargeExcitation, .integerHallFluid,
          .integerFillingRegime => True
      | _, _, _ => False }

noncomputable def physicalFractionalValueWithoutLocalizationModel :=
  physicalFractionalValueWithoutLocalizationContext.calculationModel

noncomputable def physicalIntegerFillingChargeContext :
    FractionalHallQuasiholeChargeContext
      PhysicalFractionalHallSystem PhysicalFractionalHallQuasihole
      PhysicalFractionalHallRegime :=
  { physicalLaughlinFractionalChargeContext with
    selectedSystem := .integerHallFluid
    selectedQuasihole := .integerChargeExcitation
    selectedFilling := 1
    selectedRegime := .integerFillingRegime
    chargeAssignment :=
      ChargeAssignmentContext.ofFunction
        physicalHallCarrierAdmissible physicalHallChargeAt
          .integerChargeExcitation .integerFillingRegime }

noncomputable def physicalIntegerFillingChargeModel :=
  physicalIntegerFillingChargeContext.calculationModel

noncomputable def arovasAdiabaticFractionalChargeControlContext :
    FractionalHallQuasiholeChargeContext
      PhysicalFractionalHallSystem PhysicalFractionalHallQuasihole
      PhysicalFractionalHallRegime :=
  { physicalLaughlinFractionalChargeContext with
    selectedSystem := .arovasAdiabaticFluid
    selectedQuasihole := .adiabaticallyTransportedQuasihole
    selectedFilling := (1 : Real) / 5
    selectedRegime := .adiabaticPhaseMatchingRegime
    chargeAssignment :=
      ChargeAssignmentContext.ofFunction
        physicalHallCarrierAdmissible physicalHallChargeAt
          .adiabaticallyTransportedQuasihole
            .adiabaticPhaseMatchingRegime }

noncomputable def arovasAdiabaticFractionalChargeControlModel :=
  arovasAdiabaticFractionalChargeControlContext.calculationModel

noncomputable def physicalHaldaneSphericalFractionalChargeContext :
    FractionalHallQuasiholeChargeContext
      PhysicalFractionalHallSystem PhysicalFractionalHallQuasihole
      PhysicalFractionalHallRegime :=
  { physicalLaughlinFractionalChargeContext with
    selectedSystem := .haldaneSphericalMonopoleFluid
    selectedQuasihole := .fixedFieldSphericalQuasihole
    selectedFilling := (1 : Real) / 3
    selectedRegime := .sphericalMonopoleCountingRegime
    chargeAssignment :=
      ChargeAssignmentContext.ofFunction
        physicalHallCarrierAdmissible physicalHallChargeAt
          .fixedFieldSphericalQuasihole .sphericalMonopoleCountingRegime }

noncomputable def physicalHaldaneSphericalFractionalChargeModel :=
  physicalHaldaneSphericalFractionalChargeContext.calculationModel

theorem
    fractional_hall_charge_distinguishes_fluids_holes_fillings_assignment_and_localized_controls :
    physicalLaughlinFractionalChargeModel.system ≠
        arovasAdiabaticFractionalChargeControlModel.system ∧
      physicalLaughlinFractionalChargeModel.quasihole ≠
          arovasAdiabaticFractionalChargeControlModel.quasihole ∧
        physicalLaughlinFractionalChargeModel.filling ≠
            arovasAdiabaticFractionalChargeControlModel.filling ∧
          physicalFractionalValueWithoutAssignmentModel.chargeAt
              .insertedFluxQuasihole .plasmaScreeningRegime =
                (1 : Real) / 3 ∧
            ¬physicalFractionalValueWithoutAssignmentContext.NonvacuousFractionalHallQuasiholeChargeAt
                physicalFractionalValueWithoutAssignmentModel ∧
              physicalIntegerFillingChargeModel.chargeAt
                  .integerChargeExcitation .integerFillingRegime =
                    physicalIntegerFillingChargeModel.filling *
                      physicalIntegerFillingChargeModel.electronChargeMagnitude ∧
                ¬physicalIntegerFillingChargeContext.EstablishedFractionalHallQuasiholeChargeAt
                    physicalIntegerFillingChargeModel ∧
                  ¬physicalFractionalValueWithoutLocalizationContext.NonvacuousFractionalHallQuasiholeChargeAt
                      physicalFractionalValueWithoutLocalizationModel ∧
                    physicalLaughlinFractionalChargeContext.EstablishedFractionalHallQuasiholeChargeAt
                        physicalLaughlinFractionalChargeModel ∧
                      arovasAdiabaticFractionalChargeControlContext.EstablishedFractionalHallQuasiholeChargeAt
                          arovasAdiabaticFractionalChargeControlModel := by
  have laughlinRealization :
      physicalLaughlinFractionalChargeModel.chargeAssignment.FunctionallyRealizedBy
        physicalLaughlinFractionalChargeModel.chargeAt := by
    exact
      ChargeAssignmentContext.ofFunction_is_functionally_realized_by
        physicalHallCarrierAdmissible physicalHallChargeAt
          .insertedFluxQuasihole .plasmaScreeningRegime
  have laughlinAssignment :
      physicalLaughlinFractionalChargeModel.chargeAssignment.EstablishedFunctionalChargeAssignmentAt
        physicalLaughlinFractionalChargeModel.selectedChargeModel := by
    apply
      physicalLaughlinFractionalChargeModel.chargeAssignment
        |>.applicable_route_establishes_functional_charge_assignment
    apply
      physicalLaughlinFractionalChargeModel.chargeAssignment
        |>.functional_realization_by_and_admissibility_make_route_applicable
          laughlinRealization
    trivial
  have laughlinEstablished :
      physicalLaughlinFractionalChargeContext.EstablishedFractionalHallQuasiholeChargeAt
        physicalLaughlinFractionalChargeModel := by
    apply
      physicalLaughlinFractionalChargeContext
        |>.applicable_route_establishes_fractional_hall_quasihole_charge
    apply
      physicalLaughlinFractionalChargeContext
        |>.setup_assignment_and_calculation_make_route_applicable
          (model := physicalLaughlinFractionalChargeModel)
    · rfl
    · exact ⟨rfl, trivial⟩
    · constructor <;> norm_num [physicalLaughlinFractionalChargeModel,
        physicalLaughlinFractionalChargeContext, calculationModel]
    · norm_num [physicalLaughlinFractionalChargeModel,
        physicalLaughlinFractionalChargeContext, calculationModel,
        PositiveReferenceChargeAt]
    · exact laughlinAssignment
    · intro _ _ _
      norm_num [physicalLaughlinFractionalChargeModel,
        physicalLaughlinFractionalChargeContext,
        calculationModel, physicalHallChargeAt]
  have arovasRealization :
      arovasAdiabaticFractionalChargeControlModel.chargeAssignment.FunctionallyRealizedBy
        arovasAdiabaticFractionalChargeControlModel.chargeAt := by
    exact
      ChargeAssignmentContext.ofFunction_is_functionally_realized_by
        physicalHallCarrierAdmissible physicalHallChargeAt
          .adiabaticallyTransportedQuasihole .adiabaticPhaseMatchingRegime
  have arovasAssignment :
      arovasAdiabaticFractionalChargeControlModel.chargeAssignment.EstablishedFunctionalChargeAssignmentAt
        arovasAdiabaticFractionalChargeControlModel.selectedChargeModel := by
    apply
      arovasAdiabaticFractionalChargeControlModel.chargeAssignment
        |>.applicable_route_establishes_functional_charge_assignment
    apply
      arovasAdiabaticFractionalChargeControlModel.chargeAssignment
        |>.functional_realization_by_and_admissibility_make_route_applicable
          arovasRealization
    trivial
  have arovasEstablished :
      arovasAdiabaticFractionalChargeControlContext.EstablishedFractionalHallQuasiholeChargeAt
        arovasAdiabaticFractionalChargeControlModel := by
    apply
      arovasAdiabaticFractionalChargeControlContext
        |>.applicable_route_establishes_fractional_hall_quasihole_charge
    apply
      arovasAdiabaticFractionalChargeControlContext
        |>.setup_assignment_and_calculation_make_route_applicable
          (model := arovasAdiabaticFractionalChargeControlModel)
    · rfl
    · exact ⟨rfl, trivial⟩
    · constructor <;> norm_num [arovasAdiabaticFractionalChargeControlModel,
        arovasAdiabaticFractionalChargeControlContext,
        physicalLaughlinFractionalChargeContext, calculationModel]
    · norm_num [arovasAdiabaticFractionalChargeControlModel,
        arovasAdiabaticFractionalChargeControlContext,
        physicalLaughlinFractionalChargeContext, calculationModel,
        PositiveReferenceChargeAt]
    · exact arovasAssignment
    · intro _ _ _
      norm_num [arovasAdiabaticFractionalChargeControlModel,
        arovasAdiabaticFractionalChargeControlContext,
        physicalLaughlinFractionalChargeContext,
        calculationModel, physicalHallChargeAt]
  refine ⟨by decide, by decide, by norm_num [
    physicalLaughlinFractionalChargeModel,
    physicalLaughlinFractionalChargeContext,
    arovasAdiabaticFractionalChargeControlModel,
    arovasAdiabaticFractionalChargeControlContext,
    calculationModel], by norm_num [physicalFractionalValueWithoutAssignmentModel,
    physicalFractionalValueWithoutAssignmentContext,
    physicalLaughlinFractionalChargeContext,
    calculationModel, physicalHallChargeAt], ?_, by norm_num [
    physicalIntegerFillingChargeModel, physicalIntegerFillingChargeContext,
    physicalLaughlinFractionalChargeContext,
    calculationModel, physicalHallChargeAt], ?_, ?_,
    laughlinEstablished, arovasEstablished⟩
  · intro nonvacuous
    have admissible := nonvacuous.2.2.2.1.2.1.1
    change False at admissible
    exact admissible
  · intro established
    have proper := established.1.2.2.1.2
    norm_num [physicalIntegerFillingChargeModel,
      physicalIntegerFillingChargeContext,
      physicalLaughlinFractionalChargeContext,
      calculationModel] at proper
  · intro nonvacuous
    exact nonvacuous.1.2

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalFractionalHallSource where
  | laughlin1983
  | haldane1983
  | arovasSchriefferWilczek1984
deriving DecidableEq, Repr

inductive PhysicalFractionalHallSourceDerivation where
  | planarJastrowPlasmaScreeningAndFluxInsertion
  | sphericalMonopoleAndFixedFieldExcitationCounting
  | adiabaticDensityPhaseChargeAndExchangeHolonomy
deriving DecidableEq, Repr

inductive PhysicalFractionalHallSourceBranch where
  | laughlinLowestLandauJastrowTrialState
  | laughlinPlasmaPhantomChargeScreening
  | laughlinIndependentFluxInsertionCounting
  | laughlinVariationalAndPlateauScope
  | haldaneSphericalMonopoleFluxAndShift
  | haldaneFixedFieldFractionalExcitationCounting
  | haldaneHierarchyAndInteractionScope
  | haldaneCoordinateExchangeSymmetry
  | arovasAdiabaticDensityChargePhase
  | arovasInsideOutsideEncirclingDifference
  | arovasFractionalExchangeAndStatisticalPotential
  | arovasVariationalAdiabaticScope
deriving DecidableEq, Repr

inductive PhysicalFractionalHallScopeClaim where
  | laughlinScreenedQuasiholeCharge
  | laughlinIndependentFluxInsertionCharge
  | haldaneFixedFieldQuasiholeCharge
  | haldaneConditionalHierarchyConstruction
  | arovasGeometricFractionalCharge
  | arovasAdiabaticFractionalExchange
  | variationalOverlapProvesExactCoulombGroundState
  | plasmaScreeningAloneProvesQuantumExcitationGap
  | fractionalChargeAloneProvesHallPlateau
  | finiteSphereFillingEqualsThermodynamicFilling
  | hierarchyConstructionProvesChildCoulombFluidExists
  | childCoulombFluidMayExist
  | symmetricQuasiholeCoordinatesEliminateBerryExchangePhase
  | fractionalChargeAloneDeterminesExchangeStatistics
  | variationalAdiabaticStateIsExactPhysicalExcitedState
  | allManyBodyCorrectionsToExchangePhaseAreControlled
  | manyBodyCorrectionsMayPreserveExchangePhase
deriving DecidableEq, Repr

/-- Source-valued planar, spherical, and adiabatic quasihole physics. -/
structure PhysicalFractionalHallSourceReadout where
  source : PhysicalFractionalHallSource
  derivation : PhysicalFractionalHallSourceDerivation
  branch : PhysicalFractionalHallSourceBranch
  model :
    FractionalHallQuasiholeChargeModel
      PhysicalFractionalHallSystem PhysicalFractionalHallQuasihole
        PhysicalFractionalHallRegime
  oddJastrowExponentValue : Nat
  electronCountValue : Nat
  sphereFluxQuantaValue : Nat
  lowestLandauDegeneracyValue : Nat
  removedElectronCountValue : Nat
  fixedFieldCreatedQuasiholeCountValue : Nat
  hierarchyChildNumeratorValue : Nat
  hierarchyChildDenominatorValue : Nat
  hierarchyAuxiliaryEvenDenominatorValue : Nat
  fillingValue : Real
  electronChargeMagnitudeValue : Real
  quasiholeChargeMagnitudeValue : Real
  quasiparticleChargeValue : Real
  plasmaInverseTemperatureValue : Real
  phantomChargeValue : Real
  screenedMissingElectronChargeValue : Real
  insertedFluxQuantaValue : Real
  orbitalShiftValue : Real
  finiteSphereFillingValue : Real
  thermodynamicParentFillingValue : Real
  hierarchyChildFillingValue : Real
  reducedPlanckConstantValue : Real
  speedOfLightValue : Real
  sphereRadiusValue : Real
  monopoleSpinValue : Real
  sphereMagneticFieldValue : Real
  magneticFluxQuantumValue : Real
  totalSphereFluxValue : Real
  parentGapValue : Real
  childCoulombGapValue : Real
  variationalOverlapValue : Real
  variationalEnergyResidualValue : Real
  enclosedLoopFluxValue : Real
  selectedSingleHolePhaseValue : Real
  enclosedElectronNumberChangeValue : Real
  secondHoleOutsidePhaseValue : Real
  secondHoleInsidePhaseValue : Real
  encirclingStatisticalPhaseValue : Real
  exchangePhaseValue : Real
  finiteHoleSizeCorrectionValue : Real
  statisticalPotentialSeparationSquaredValue : Real
  statisticalPotentialXValue : Real
  statisticalPotentialYValue : Real
  statisticalPotentialCirculationValue : Real
  fermionicConventionFluxValue : Real
  lowestLandauHolomorphicRestrictionRetained : Bool
  fermionicOddExponentRetained : Bool
  variationalGroundStateOnly : Bool
  physicalCoulombGroundStateProvenExact : Bool
  completePlasmaScreeningAssumed : Bool
  independentFluxInsertionRouteRetained : Bool
  finiteSphereShiftRetained : Bool
  magneticFluxHeldFixedForElectronRemoval : Bool
  parentGapAssumed : Bool
  childFluidExistenceForCoulombInteractionProven : Bool
  quasiholeCoordinateExchangeSymmetric : Bool
  adiabaticTransportAssumed : Bool
  geometricPhaseSeparatedFromDynamicalPhase : Bool
  largeLoopScreeningApproximationRetained : Bool
  insideOutsideDensityDifferenceRetained : Bool
  exchangeRequiresTwoDimensionalAdiabaticPath : Bool
  bosonicAndFermionicStatisticalGaugeConventionsSeparated : Bool
  selectedAdiabaticStateVariational : Bool
  modelHamiltonianCanMakeSelectedStateExact : Bool
  arbitraryManyBodyCorrectionsProvenHarmless : Bool
  fractionalChargeAloneEstablishesHallPlateau : Bool

def PhysicalLaughlinLowestLandauJastrowTrialStateAt
    (readout : PhysicalFractionalHallSourceReadout) : Prop :=
  readout.source = .laughlin1983 ∧
    readout.derivation = .planarJastrowPlasmaScreeningAndFluxInsertion ∧
      readout.branch = .laughlinLowestLandauJastrowTrialState ∧
        readout.model = physicalLaughlinFractionalChargeModel ∧
          readout.oddJastrowExponentValue = 3 ∧
            readout.oddJastrowExponentValue % 2 = 1 ∧
              readout.fillingValue *
                  (readout.oddJastrowExponentValue : Real) = 1 ∧
                0 < readout.variationalOverlapValue ∧
                  readout.variationalOverlapValue < 1 ∧
                    readout.lowestLandauHolomorphicRestrictionRetained = true ∧
                      readout.fermionicOddExponentRetained = true ∧
                        readout.variationalGroundStateOnly = true ∧
                          readout.physicalCoulombGroundStateProvenExact = false

def PhysicalLaughlinPlasmaPhantomChargeScreeningAt
    (readout : PhysicalFractionalHallSourceReadout) : Prop :=
  readout.source = .laughlin1983 ∧
    readout.derivation = .planarJastrowPlasmaScreeningAndFluxInsertion ∧
      readout.branch = .laughlinPlasmaPhantomChargeScreening ∧
        readout.model = physicalLaughlinFractionalChargeModel ∧
          0 < readout.phantomChargeValue ∧
            readout.plasmaInverseTemperatureValue = readout.fillingValue ∧
              readout.screenedMissingElectronChargeValue =
                  readout.electronChargeMagnitudeValue /
                    (readout.oddJastrowExponentValue : Real) ∧
                readout.quasiholeChargeMagnitudeValue =
                    readout.screenedMissingElectronChargeValue ∧
                  readout.completePlasmaScreeningAssumed = true

def PhysicalLaughlinIndependentFluxInsertionCountingAt
    (readout : PhysicalFractionalHallSourceReadout) : Prop :=
  readout.source = .laughlin1983 ∧
    readout.derivation = .planarJastrowPlasmaScreeningAndFluxInsertion ∧
      readout.branch = .laughlinIndependentFluxInsertionCounting ∧
        readout.model = physicalLaughlinFractionalChargeModel ∧
          readout.insertedFluxQuantaValue = 1 ∧
            readout.orbitalShiftValue = 1 ∧
              readout.quasiholeChargeMagnitudeValue =
                  readout.fillingValue * readout.electronChargeMagnitudeValue ∧
                readout.independentFluxInsertionRouteRetained = true

def PhysicalLaughlinVariationalAndPlateauScopeAt
    (readout : PhysicalFractionalHallSourceReadout) : Prop :=
  readout.source = .laughlin1983 ∧
    readout.derivation = .planarJastrowPlasmaScreeningAndFluxInsertion ∧
      readout.branch = .laughlinVariationalAndPlateauScope ∧
        readout.model = physicalLaughlinFractionalChargeModel ∧
          0 < readout.variationalEnergyResidualValue ∧
            readout.variationalGroundStateOnly = true ∧
              readout.physicalCoulombGroundStateProvenExact = false ∧
                readout.fractionalChargeAloneEstablishesHallPlateau = false

def PhysicalHaldaneSphericalMonopoleFluxAndShiftAt
    (readout : PhysicalFractionalHallSourceReadout) : Prop :=
  readout.source = .haldane1983 ∧
    readout.derivation = .sphericalMonopoleAndFixedFieldExcitationCounting ∧
      readout.branch = .haldaneSphericalMonopoleFluxAndShift ∧
        readout.model = physicalHaldaneSphericalFractionalChargeModel ∧
          0 < readout.sphereRadiusValue ∧
            readout.sphereFluxQuantaValue =
                readout.oddJastrowExponentValue *
                  (readout.electronCountValue - 1) ∧
              2 * readout.monopoleSpinValue =
                  (readout.sphereFluxQuantaValue : Real) ∧
                readout.sphereMagneticFieldValue =
                    readout.reducedPlanckConstantValue *
                        readout.monopoleSpinValue /
                      (readout.electronChargeMagnitudeValue *
                        readout.sphereRadiusValue ^ 2) ∧
                  readout.magneticFluxQuantumValue =
                      2 * Real.pi * readout.reducedPlanckConstantValue /
                        readout.electronChargeMagnitudeValue ∧
                    readout.totalSphereFluxValue =
                        4 * Real.pi * readout.sphereRadiusValue ^ 2 *
                          readout.sphereMagneticFieldValue ∧
                      readout.totalSphereFluxValue =
                          (readout.sphereFluxQuantaValue : Real) *
                            readout.magneticFluxQuantumValue ∧
                        readout.lowestLandauDegeneracyValue =
                            readout.sphereFluxQuantaValue + 1 ∧
                          readout.finiteSphereFillingValue =
                              (readout.electronCountValue : Real) /
                                (readout.sphereFluxQuantaValue : Real) ∧
                            readout.thermodynamicParentFillingValue =
                                1 / (readout.oddJastrowExponentValue : Real) ∧
                              readout.finiteSphereFillingValue ≠
                                  readout.thermodynamicParentFillingValue ∧
                                readout.finiteSphereShiftRetained = true

def PhysicalHaldaneFixedFieldFractionalExcitationCountingAt
    (readout : PhysicalFractionalHallSourceReadout) : Prop :=
  readout.source = .haldane1983 ∧
    readout.derivation = .sphericalMonopoleAndFixedFieldExcitationCounting ∧
      readout.branch = .haldaneFixedFieldFractionalExcitationCounting ∧
        readout.model = physicalHaldaneSphericalFractionalChargeModel ∧
          readout.removedElectronCountValue = 1 ∧
            readout.fixedFieldCreatedQuasiholeCountValue =
                readout.oddJastrowExponentValue ∧
              (readout.fixedFieldCreatedQuasiholeCountValue : Real) *
                  readout.quasiholeChargeMagnitudeValue =
                readout.electronChargeMagnitudeValue ∧
                readout.magneticFluxHeldFixedForElectronRemoval = true

def PhysicalHaldaneHierarchyAndInteractionScopeAt
    (readout : PhysicalFractionalHallSourceReadout) : Prop :=
  readout.source = .haldane1983 ∧
    readout.derivation = .sphericalMonopoleAndFixedFieldExcitationCounting ∧
      readout.branch = .haldaneHierarchyAndInteractionScope ∧
        readout.model = physicalHaldaneSphericalFractionalChargeModel ∧
          readout.hierarchyChildNumeratorValue = 2 ∧
            readout.hierarchyChildDenominatorValue = 5 ∧
              readout.hierarchyAuxiliaryEvenDenominatorValue = 2 ∧
                readout.hierarchyChildFillingValue =
                    (readout.hierarchyChildNumeratorValue : Real) /
                      (readout.hierarchyChildDenominatorValue : Real) ∧
                  readout.hierarchyChildFillingValue =
                      1 / ((readout.oddJastrowExponentValue : Real) -
                        1 / (readout.hierarchyAuxiliaryEvenDenominatorValue : Real)) ∧
                    0 < readout.parentGapValue ∧
                      readout.childCoulombGapValue = 0 ∧
                        readout.parentGapAssumed = true ∧
                          readout.childFluidExistenceForCoulombInteractionProven =
                            false

def PhysicalHaldaneCoordinateExchangeSymmetryAt
    (readout : PhysicalFractionalHallSourceReadout) : Prop :=
  readout.source = .haldane1983 ∧
    readout.derivation = .sphericalMonopoleAndFixedFieldExcitationCounting ∧
      readout.branch = .haldaneCoordinateExchangeSymmetry ∧
        readout.model = physicalHaldaneSphericalFractionalChargeModel ∧
          readout.quasiholeCoordinateExchangeSymmetric = true ∧
            readout.exchangeRequiresTwoDimensionalAdiabaticPath = true

def PhysicalArovasAdiabaticDensityChargePhaseAt
    (readout : PhysicalFractionalHallSourceReadout) : Prop :=
  readout.source = .arovasSchriefferWilczek1984 ∧
    readout.derivation = .adiabaticDensityPhaseChargeAndExchangeHolonomy ∧
      readout.branch = .arovasAdiabaticDensityChargePhase ∧
        readout.model = arovasAdiabaticFractionalChargeControlModel ∧
          0 < readout.enclosedLoopFluxValue ∧
            readout.selectedSingleHolePhaseValue *
                readout.magneticFluxQuantumValue =
              2 * Real.pi * readout.fillingValue *
                readout.enclosedLoopFluxValue ∧
              readout.quasiholeChargeMagnitudeValue =
                  readout.fillingValue * readout.electronChargeMagnitudeValue ∧
                0 < readout.finiteHoleSizeCorrectionValue ∧
                  readout.adiabaticTransportAssumed = true ∧
                    readout.geometricPhaseSeparatedFromDynamicalPhase = true ∧
                      readout.largeLoopScreeningApproximationRetained = true

def PhysicalArovasInsideOutsideEncirclingDifferenceAt
    (readout : PhysicalFractionalHallSourceReadout) : Prop :=
  readout.source = .arovasSchriefferWilczek1984 ∧
    readout.derivation = .adiabaticDensityPhaseChargeAndExchangeHolonomy ∧
      readout.branch = .arovasInsideOutsideEncirclingDifference ∧
        readout.model = arovasAdiabaticFractionalChargeControlModel ∧
          readout.enclosedElectronNumberChangeValue = -readout.fillingValue ∧
            readout.secondHoleInsidePhaseValue -
                readout.secondHoleOutsidePhaseValue =
              readout.encirclingStatisticalPhaseValue ∧
              readout.encirclingStatisticalPhaseValue =
                  2 * Real.pi * readout.fillingValue ∧
                readout.insideOutsideDensityDifferenceRetained = true

def PhysicalArovasFractionalExchangeAndStatisticalPotentialAt
    (readout : PhysicalFractionalHallSourceReadout) : Prop :=
  readout.source = .arovasSchriefferWilczek1984 ∧
    readout.derivation = .adiabaticDensityPhaseChargeAndExchangeHolonomy ∧
      readout.branch = .arovasFractionalExchangeAndStatisticalPotential ∧
        readout.model = arovasAdiabaticFractionalChargeControlModel ∧
          readout.encirclingStatisticalPhaseValue =
              2 * readout.exchangePhaseValue ∧
            readout.exchangePhaseValue = Real.pi * readout.fillingValue ∧
              0 < readout.statisticalPotentialSeparationSquaredValue ∧
                readout.statisticalPotentialXValue = 0 ∧
                  readout.statisticalPotentialYValue *
                      (2 * Real.pi *
                        readout.statisticalPotentialSeparationSquaredValue) =
                    readout.magneticFluxQuantumValue ∧
                    readout.quasiholeChargeMagnitudeValue *
                        readout.statisticalPotentialCirculationValue =
                      readout.encirclingStatisticalPhaseValue ∧
                      readout.fermionicConventionFluxValue =
                          readout.magneticFluxQuantumValue *
                            (1 - 1 / readout.fillingValue) ∧
                        readout.exchangeRequiresTwoDimensionalAdiabaticPath =
                          true ∧
                          readout.bosonicAndFermionicStatisticalGaugeConventionsSeparated =
                            true

def PhysicalArovasVariationalAdiabaticScopeAt
    (readout : PhysicalFractionalHallSourceReadout) : Prop :=
  readout.source = .arovasSchriefferWilczek1984 ∧
    readout.derivation = .adiabaticDensityPhaseChargeAndExchangeHolonomy ∧
      readout.branch = .arovasVariationalAdiabaticScope ∧
        readout.model = arovasAdiabaticFractionalChargeControlModel ∧
          readout.selectedAdiabaticStateVariational = true ∧
            readout.modelHamiltonianCanMakeSelectedStateExact = true ∧
              readout.physicalCoulombGroundStateProvenExact = false ∧
                readout.arbitraryManyBodyCorrectionsProvenHarmless = false

noncomputable def physicalLaughlinJastrowReadout :
    PhysicalFractionalHallSourceReadout where
  source := .laughlin1983
  derivation := .planarJastrowPlasmaScreeningAndFluxInsertion
  branch := .laughlinLowestLandauJastrowTrialState
  model := physicalLaughlinFractionalChargeModel
  oddJastrowExponentValue := 3
  electronCountValue := 4
  sphereFluxQuantaValue := 9
  lowestLandauDegeneracyValue := 10
  removedElectronCountValue := 1
  fixedFieldCreatedQuasiholeCountValue := 3
  hierarchyChildNumeratorValue := 2
  hierarchyChildDenominatorValue := 5
  hierarchyAuxiliaryEvenDenominatorValue := 2
  fillingValue := 1 / 3
  electronChargeMagnitudeValue := 1
  quasiholeChargeMagnitudeValue := 1 / 3
  quasiparticleChargeValue := -(1 / 3)
  plasmaInverseTemperatureValue := 1 / 3
  phantomChargeValue := 1
  screenedMissingElectronChargeValue := 1 / 3
  insertedFluxQuantaValue := 1
  orbitalShiftValue := 1
  finiteSphereFillingValue := 4 / 9
  thermodynamicParentFillingValue := 1 / 3
  hierarchyChildFillingValue := 2 / 5
  reducedPlanckConstantValue := 1
  speedOfLightValue := 1
  sphereRadiusValue := 1
  monopoleSpinValue := 9 / 2
  sphereMagneticFieldValue := 9 / 2
  magneticFluxQuantumValue := 2 * Real.pi
  totalSphereFluxValue := 18 * Real.pi
  parentGapValue := 1
  childCoulombGapValue := 0
  variationalOverlapValue := 979 / 1000
  variationalEnergyResidualValue := 1 / 100
  enclosedLoopFluxValue := 2 * Real.pi
  selectedSingleHolePhaseValue := 2 * Real.pi / 5
  enclosedElectronNumberChangeValue := -(1 / 5)
  secondHoleOutsidePhaseValue := 0
  secondHoleInsidePhaseValue := 2 * Real.pi / 5
  encirclingStatisticalPhaseValue := 2 * Real.pi / 5
  exchangePhaseValue := Real.pi / 5
  finiteHoleSizeCorrectionValue := 1 / 100
  statisticalPotentialSeparationSquaredValue := 1
  statisticalPotentialXValue := 0
  statisticalPotentialYValue := 1
  statisticalPotentialCirculationValue := 2 * Real.pi
  fermionicConventionFluxValue := -(8 * Real.pi)
  lowestLandauHolomorphicRestrictionRetained := true
  fermionicOddExponentRetained := true
  variationalGroundStateOnly := true
  physicalCoulombGroundStateProvenExact := false
  completePlasmaScreeningAssumed := true
  independentFluxInsertionRouteRetained := true
  finiteSphereShiftRetained := true
  magneticFluxHeldFixedForElectronRemoval := true
  parentGapAssumed := true
  childFluidExistenceForCoulombInteractionProven := false
  quasiholeCoordinateExchangeSymmetric := true
  adiabaticTransportAssumed := true
  geometricPhaseSeparatedFromDynamicalPhase := true
  largeLoopScreeningApproximationRetained := true
  insideOutsideDensityDifferenceRetained := true
  exchangeRequiresTwoDimensionalAdiabaticPath := true
  bosonicAndFermionicStatisticalGaugeConventionsSeparated := true
  selectedAdiabaticStateVariational := true
  modelHamiltonianCanMakeSelectedStateExact := true
  arbitraryManyBodyCorrectionsProvenHarmless := false
  fractionalChargeAloneEstablishesHallPlateau := false

noncomputable def physicalLaughlinPlasmaScreeningReadout :=
  { physicalLaughlinJastrowReadout with
    branch := .laughlinPlasmaPhantomChargeScreening }

noncomputable def physicalLaughlinFluxInsertionReadout :=
  { physicalLaughlinJastrowReadout with
    branch := .laughlinIndependentFluxInsertionCounting }

noncomputable def physicalLaughlinVariationalScopeReadout :=
  { physicalLaughlinJastrowReadout with
    branch := .laughlinVariationalAndPlateauScope }

noncomputable def physicalHaldaneSphericalFluxReadout :=
  { physicalLaughlinJastrowReadout with
    source := .haldane1983
    derivation := .sphericalMonopoleAndFixedFieldExcitationCounting
    branch := .haldaneSphericalMonopoleFluxAndShift
    model := physicalHaldaneSphericalFractionalChargeModel }

noncomputable def physicalHaldaneFixedFieldChargeReadout :=
  { physicalHaldaneSphericalFluxReadout with
    branch := .haldaneFixedFieldFractionalExcitationCounting }

noncomputable def physicalHaldaneHierarchyScopeReadout :=
  { physicalHaldaneSphericalFluxReadout with
    branch := .haldaneHierarchyAndInteractionScope }

noncomputable def physicalHaldaneCoordinateExchangeReadout :=
  { physicalHaldaneSphericalFluxReadout with
    branch := .haldaneCoordinateExchangeSymmetry
    encirclingStatisticalPhaseValue := 2 * Real.pi / 3
    exchangePhaseValue := Real.pi / 3 }

noncomputable def physicalArovasAdiabaticChargeReadout :=
  { physicalLaughlinJastrowReadout with
    source := .arovasSchriefferWilczek1984
    derivation := .adiabaticDensityPhaseChargeAndExchangeHolonomy
    branch := .arovasAdiabaticDensityChargePhase
    model := arovasAdiabaticFractionalChargeControlModel
    fillingValue := 1 / 5
    quasiholeChargeMagnitudeValue := 1 / 5
    quasiparticleChargeValue := -(1 / 5) }

noncomputable def physicalArovasEncirclingReadout :=
  { physicalArovasAdiabaticChargeReadout with
    branch := .arovasInsideOutsideEncirclingDifference }

noncomputable def physicalArovasExchangeAndPotentialReadout :=
  { physicalArovasAdiabaticChargeReadout with
    branch := .arovasFractionalExchangeAndStatisticalPotential }

noncomputable def physicalArovasVariationalScopeReadout :=
  { physicalArovasAdiabaticChargeReadout with
    branch := .arovasVariationalAdiabaticScope }

noncomputable def physicalLaughlinEvenExponentControl :=
  { physicalLaughlinJastrowReadout with oddJastrowExponentValue := 2 }

noncomputable def physicalLaughlinHolomorphicRestrictionErasedControl :=
  { physicalLaughlinJastrowReadout with
    lowestLandauHolomorphicRestrictionRetained := false }

noncomputable def physicalLaughlinVariationalStateDeclaredExactControl :=
  { physicalLaughlinJastrowReadout with
    physicalCoulombGroundStateProvenExact := true }

noncomputable def physicalLaughlinCompleteScreeningErasedControl :=
  { physicalLaughlinPlasmaScreeningReadout with
    completePlasmaScreeningAssumed := false }

noncomputable def physicalLaughlinScreenedChargeChangedControl :=
  { physicalLaughlinPlasmaScreeningReadout with
    screenedMissingElectronChargeValue := 1 }

noncomputable def physicalLaughlinFluxQuantumInsertionErasedControl :=
  { physicalLaughlinFluxInsertionReadout with insertedFluxQuantaValue := 0 }

noncomputable def physicalLaughlinIndependentFluxRouteErasedControl :=
  { physicalLaughlinFluxInsertionReadout with
    independentFluxInsertionRouteRetained := false }

noncomputable def physicalLaughlinChargePromotedToHallPlateauControl :=
  { physicalLaughlinVariationalScopeReadout with
    fractionalChargeAloneEstablishesHallPlateau := true }

noncomputable def physicalHaldaneMonopoleFluxShiftErasedControl :=
  { physicalHaldaneSphericalFluxReadout with sphereFluxQuantaValue := 12 }

noncomputable def physicalHaldaneRadialFieldChangedControl :=
  { physicalHaldaneSphericalFluxReadout with sphereMagneticFieldValue := 3 }

noncomputable def physicalHaldaneFluxQuantumChangedControl :=
  { physicalHaldaneSphericalFluxReadout with
    magneticFluxQuantumValue := Real.pi }

noncomputable def physicalHaldaneFiniteFillingConflatedWithLimitControl :=
  { physicalHaldaneSphericalFluxReadout with finiteSphereFillingValue := 1 / 3 }

noncomputable def physicalHaldaneFixedFieldConditionErasedControl :=
  { physicalHaldaneFixedFieldChargeReadout with
    magneticFluxHeldFixedForElectronRemoval := false }

noncomputable def physicalHaldaneExcitationMultiplicityChangedControl :=
  { physicalHaldaneFixedFieldChargeReadout with
    fixedFieldCreatedQuasiholeCountValue := 2 }

noncomputable def physicalHaldaneParentGapAssumptionErasedControl :=
  { physicalHaldaneHierarchyScopeReadout with parentGapAssumed := false }

noncomputable def physicalHaldaneHierarchyContinuedFractionChangedControl :=
  { physicalHaldaneHierarchyScopeReadout with
    hierarchyChildFillingValue := 2 / 7 }

noncomputable def physicalHaldaneChildCoulombExistenceDeclaredProvenControl :=
  { physicalHaldaneHierarchyScopeReadout with
    childFluidExistenceForCoulombInteractionProven := true }

noncomputable def physicalHaldaneCoordinateSymmetryErasedControl :=
  { physicalHaldaneCoordinateExchangeReadout with
    quasiholeCoordinateExchangeSymmetric := false }

noncomputable def physicalHaldaneGeometricPhaseForcedToZeroControl :=
  { physicalHaldaneCoordinateExchangeReadout with
    encirclingStatisticalPhaseValue := 0 }

noncomputable def physicalArovasAdiabaticAssumptionErasedControl :=
  { physicalArovasAdiabaticChargeReadout with adiabaticTransportAssumed := false }

noncomputable def physicalArovasDynamicalPhaseSeparationErasedControl :=
  { physicalArovasAdiabaticChargeReadout with
    geometricPhaseSeparatedFromDynamicalPhase := false }

noncomputable def physicalArovasDensityChargeChangedControl :=
  { physicalArovasAdiabaticChargeReadout with
    quasiholeChargeMagnitudeValue := 1 / 3 }

noncomputable def physicalArovasFiniteSizeCorrectionErasedControl :=
  { physicalArovasAdiabaticChargeReadout with
    finiteHoleSizeCorrectionValue := 0 }

noncomputable def physicalArovasInsideOutsideDensityChangeErasedControl :=
  { physicalArovasEncirclingReadout with
    enclosedElectronNumberChangeValue := 0 }

noncomputable def physicalArovasEncirclingPhaseErasedControl :=
  { physicalArovasEncirclingReadout with
    encirclingStatisticalPhaseValue := 0 }

noncomputable def physicalArovasExchangeIdentifiedWithFullWindingControl :=
  { physicalArovasExchangeAndPotentialReadout with
    exchangePhaseValue := 2 * Real.pi / 5 }

noncomputable def physicalArovasStatisticalPotentialChangedControl :=
  { physicalArovasExchangeAndPotentialReadout with
    statisticalPotentialYValue := 2 }

noncomputable def physicalArovasGaugeConventionsConflatedControl :=
  { physicalArovasExchangeAndPotentialReadout with
    bosonicAndFermionicStatisticalGaugeConventionsSeparated := false }

noncomputable def physicalArovasVariationalStateDeclaredPhysicallyExactControl :=
  { physicalArovasVariationalScopeReadout with
    physicalCoulombGroundStateProvenExact := true }

noncomputable def physicalArovasManyBodyCorrectionsDeclaredControlledControl :=
  { physicalArovasVariationalScopeReadout with
    arbitraryManyBodyCorrectionsProvenHarmless := true }

def physicalFractionalHallPossibility :
    PossibilityStatusContext
      PhysicalFractionalHallScopeClaim PhysicalFractionalHallSource where
  consideredPossibleAt
    | .childCoulombFluidMayExist, .haldane1983 => True
    | .manyBodyCorrectionsMayPreserveExchangePhase,
        .arovasSchriefferWilczek1984 => True
    | _, _ => False

def physicalFractionalHallEstablishment :
    EstablishmentStatusContext
      PhysicalFractionalHallScopeClaim PhysicalFractionalHallSource where
  establishedAt
    | .laughlinScreenedQuasiholeCharge, .laughlin1983 => True
    | .laughlinIndependentFluxInsertionCharge, .laughlin1983 => True
    | .haldaneFixedFieldQuasiholeCharge, .haldane1983 => True
    | .haldaneConditionalHierarchyConstruction, .haldane1983 => True
    | .arovasGeometricFractionalCharge, .arovasSchriefferWilczek1984 => True
    | .arovasAdiabaticFractionalExchange,
        .arovasSchriefferWilczek1984 => True
    | _, _ => False

theorem physical_laughlin_trial_state_retains_odd_exponent_and_variational_scope :
    PhysicalLaughlinLowestLandauJastrowTrialStateAt physicalLaughlinJastrowReadout ∧
      physicalLaughlinJastrowReadout.physicalCoulombGroundStateProvenExact =
        false := by
  norm_num [PhysicalLaughlinLowestLandauJastrowTrialStateAt,
    physicalLaughlinJastrowReadout]

theorem physical_laughlin_plasma_screening_and_flux_insertion_independently_give_charge :
    PhysicalLaughlinPlasmaPhantomChargeScreeningAt
        physicalLaughlinPlasmaScreeningReadout ∧
      PhysicalLaughlinIndependentFluxInsertionCountingAt
          physicalLaughlinFluxInsertionReadout ∧
        physicalLaughlinPlasmaScreeningReadout.quasiholeChargeMagnitudeValue =
          physicalLaughlinFluxInsertionReadout.quasiholeChargeMagnitudeValue := by
  norm_num [PhysicalLaughlinPlasmaPhantomChargeScreeningAt,
    PhysicalLaughlinIndependentFluxInsertionCountingAt,
    physicalLaughlinPlasmaScreeningReadout,
    physicalLaughlinFluxInsertionReadout,
    physicalLaughlinJastrowReadout]

theorem physical_haldane_spherical_flux_retains_monopole_shift_and_finite_size_filling :
    PhysicalHaldaneSphericalMonopoleFluxAndShiftAt
        physicalHaldaneSphericalFluxReadout ∧
      physicalHaldaneSphericalFluxReadout.finiteSphereFillingValue = 4 / 9 ∧
        physicalHaldaneSphericalFluxReadout.thermodynamicParentFillingValue =
          1 / 3 := by
  norm_num [PhysicalHaldaneSphericalMonopoleFluxAndShiftAt,
    physicalHaldaneSphericalFluxReadout, physicalLaughlinJastrowReadout]
  constructor
  · rfl
  constructor
  · ring
  · ring

theorem physical_haldane_fixed_field_counting_creates_three_fractional_quasiholes :
    PhysicalHaldaneFixedFieldFractionalExcitationCountingAt
        physicalHaldaneFixedFieldChargeReadout ∧
      physicalHaldaneFixedFieldChargeReadout.fixedFieldCreatedQuasiholeCountValue =
        3 := by
  norm_num [PhysicalHaldaneFixedFieldFractionalExcitationCountingAt,
    physicalHaldaneFixedFieldChargeReadout,
    physicalHaldaneSphericalFluxReadout, physicalLaughlinJastrowReadout]
  rfl

theorem physical_haldane_hierarchy_requires_parent_gap_but_does_not_prove_child_existence :
    PhysicalHaldaneHierarchyAndInteractionScopeAt
        physicalHaldaneHierarchyScopeReadout ∧
      physicalHaldaneHierarchyScopeReadout.hierarchyChildFillingValue = 2 / 5 ∧
        physicalHaldaneHierarchyScopeReadout.childCoulombGapValue = 0 := by
  norm_num [PhysicalHaldaneHierarchyAndInteractionScopeAt,
    physicalHaldaneHierarchyScopeReadout,
    physicalHaldaneSphericalFluxReadout, physicalLaughlinJastrowReadout]

theorem physical_haldane_coordinate_symmetry_does_not_erase_adiabatic_holonomy :
    PhysicalHaldaneCoordinateExchangeSymmetryAt
        physicalHaldaneCoordinateExchangeReadout ∧
      0 < physicalHaldaneCoordinateExchangeReadout.encirclingStatisticalPhaseValue := by
  dsimp [PhysicalHaldaneCoordinateExchangeSymmetryAt,
    physicalHaldaneCoordinateExchangeReadout,
    physicalHaldaneSphericalFluxReadout, physicalLaughlinJastrowReadout]
  have positive := Real.pi_pos
  constructor
  · norm_num
  · linarith

theorem physical_arovas_adiabatic_density_phase_determines_fractional_charge :
    PhysicalArovasAdiabaticDensityChargePhaseAt
        physicalArovasAdiabaticChargeReadout ∧
      physicalArovasAdiabaticChargeReadout.quasiholeChargeMagnitudeValue =
        1 / 5 := by
  dsimp [PhysicalArovasAdiabaticDensityChargePhaseAt,
    physicalArovasAdiabaticChargeReadout,
    physicalLaughlinJastrowReadout]
  have positive := Real.pi_pos
  constructor
  · norm_num
    constructor
    · linarith
    · ring
  · norm_num

theorem physical_arovas_inside_outside_comparison_produces_fractional_winding :
    PhysicalArovasInsideOutsideEncirclingDifferenceAt
        physicalArovasEncirclingReadout ∧
      physicalArovasEncirclingReadout.encirclingStatisticalPhaseValue =
        2 * Real.pi / 5 := by
  norm_num [PhysicalArovasInsideOutsideEncirclingDifferenceAt,
    physicalArovasEncirclingReadout, physicalArovasAdiabaticChargeReadout,
    physicalLaughlinJastrowReadout]
  ring

theorem physical_arovas_exchange_is_half_winding_with_nontrivial_statistical_potential :
    PhysicalArovasFractionalExchangeAndStatisticalPotentialAt
        physicalArovasExchangeAndPotentialReadout ∧
      physicalArovasExchangeAndPotentialReadout.exchangePhaseValue =
        Real.pi / 5 := by
  norm_num [PhysicalArovasFractionalExchangeAndStatisticalPotentialAt,
    physicalArovasExchangeAndPotentialReadout,
    physicalArovasAdiabaticChargeReadout, physicalLaughlinJastrowReadout]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem laughlin_odd_exponent_holomorphic_restriction_and_variational_scope_are_independent :
    PhysicalLaughlinLowestLandauJastrowTrialStateAt physicalLaughlinJastrowReadout ∧
      ¬PhysicalLaughlinLowestLandauJastrowTrialStateAt
          physicalLaughlinEvenExponentControl ∧
        ¬PhysicalLaughlinLowestLandauJastrowTrialStateAt
            physicalLaughlinHolomorphicRestrictionErasedControl ∧
          ¬PhysicalLaughlinLowestLandauJastrowTrialStateAt
              physicalLaughlinVariationalStateDeclaredExactControl := by
  norm_num [PhysicalLaughlinLowestLandauJastrowTrialStateAt,
    physicalLaughlinEvenExponentControl,
    physicalLaughlinHolomorphicRestrictionErasedControl,
    physicalLaughlinVariationalStateDeclaredExactControl,
    physicalLaughlinJastrowReadout]

theorem laughlin_plasma_screening_flux_insertion_and_hall_plateau_scope_are_independent :
    PhysicalLaughlinPlasmaPhantomChargeScreeningAt
        physicalLaughlinPlasmaScreeningReadout ∧
      ¬PhysicalLaughlinPlasmaPhantomChargeScreeningAt
          physicalLaughlinCompleteScreeningErasedControl ∧
        ¬PhysicalLaughlinPlasmaPhantomChargeScreeningAt
            physicalLaughlinScreenedChargeChangedControl ∧
          PhysicalLaughlinIndependentFluxInsertionCountingAt
              physicalLaughlinFluxInsertionReadout ∧
            ¬PhysicalLaughlinIndependentFluxInsertionCountingAt
                physicalLaughlinFluxQuantumInsertionErasedControl ∧
              ¬PhysicalLaughlinIndependentFluxInsertionCountingAt
                  physicalLaughlinIndependentFluxRouteErasedControl ∧
                PhysicalLaughlinVariationalAndPlateauScopeAt
                    physicalLaughlinVariationalScopeReadout ∧
                  ¬PhysicalLaughlinVariationalAndPlateauScopeAt
                      physicalLaughlinChargePromotedToHallPlateauControl := by
  norm_num [PhysicalLaughlinPlasmaPhantomChargeScreeningAt,
    PhysicalLaughlinIndependentFluxInsertionCountingAt,
    PhysicalLaughlinVariationalAndPlateauScopeAt,
    physicalLaughlinCompleteScreeningErasedControl,
    physicalLaughlinScreenedChargeChangedControl,
    physicalLaughlinFluxQuantumInsertionErasedControl,
    physicalLaughlinIndependentFluxRouteErasedControl,
    physicalLaughlinChargePromotedToHallPlateauControl,
    physicalLaughlinPlasmaScreeningReadout,
    physicalLaughlinFluxInsertionReadout,
    physicalLaughlinVariationalScopeReadout,
    physicalLaughlinJastrowReadout]

theorem haldane_monopole_flux_radial_field_quantum_and_finite_shift_are_independent :
    PhysicalHaldaneSphericalMonopoleFluxAndShiftAt
        physicalHaldaneSphericalFluxReadout ∧
      ¬PhysicalHaldaneSphericalMonopoleFluxAndShiftAt
          physicalHaldaneMonopoleFluxShiftErasedControl ∧
        ¬PhysicalHaldaneSphericalMonopoleFluxAndShiftAt
            physicalHaldaneRadialFieldChangedControl ∧
          ¬PhysicalHaldaneSphericalMonopoleFluxAndShiftAt
              physicalHaldaneFluxQuantumChangedControl ∧
            ¬PhysicalHaldaneSphericalMonopoleFluxAndShiftAt
                physicalHaldaneFiniteFillingConflatedWithLimitControl := by
  refine ⟨physical_haldane_spherical_flux_retains_monopole_shift_and_finite_size_filling.1,
    ?_, ?_, ?_, ?_⟩
  · norm_num [PhysicalHaldaneSphericalMonopoleFluxAndShiftAt,
      physicalHaldaneMonopoleFluxShiftErasedControl,
      physicalHaldaneSphericalFluxReadout, physicalLaughlinJastrowReadout]
  · norm_num [PhysicalHaldaneSphericalMonopoleFluxAndShiftAt,
      physicalHaldaneRadialFieldChangedControl,
      physicalHaldaneSphericalFluxReadout, physicalLaughlinJastrowReadout]
  · intro retained
    have fluxEquation := retained.2.2.2.2.2.2.2.2.1
    dsimp [physicalHaldaneFluxQuantumChangedControl,
      physicalHaldaneSphericalFluxReadout,
      physicalLaughlinJastrowReadout] at fluxEquation
    have positive := Real.pi_pos
    linarith
  · norm_num [PhysicalHaldaneSphericalMonopoleFluxAndShiftAt,
      physicalHaldaneFiniteFillingConflatedWithLimitControl,
      physicalHaldaneSphericalFluxReadout, physicalLaughlinJastrowReadout]

theorem haldane_fixed_field_multiplicity_parent_gap_and_child_scope_are_independent :
    PhysicalHaldaneFixedFieldFractionalExcitationCountingAt
        physicalHaldaneFixedFieldChargeReadout ∧
      ¬PhysicalHaldaneFixedFieldFractionalExcitationCountingAt
          physicalHaldaneFixedFieldConditionErasedControl ∧
        ¬PhysicalHaldaneFixedFieldFractionalExcitationCountingAt
            physicalHaldaneExcitationMultiplicityChangedControl ∧
          PhysicalHaldaneHierarchyAndInteractionScopeAt
              physicalHaldaneHierarchyScopeReadout ∧
            ¬PhysicalHaldaneHierarchyAndInteractionScopeAt
                physicalHaldaneParentGapAssumptionErasedControl ∧
              ¬PhysicalHaldaneHierarchyAndInteractionScopeAt
                  physicalHaldaneHierarchyContinuedFractionChangedControl ∧
                ¬PhysicalHaldaneHierarchyAndInteractionScopeAt
                    physicalHaldaneChildCoulombExistenceDeclaredProvenControl := by
  norm_num [PhysicalHaldaneFixedFieldFractionalExcitationCountingAt,
    PhysicalHaldaneHierarchyAndInteractionScopeAt,
    physicalHaldaneFixedFieldConditionErasedControl,
    physicalHaldaneExcitationMultiplicityChangedControl,
    physicalHaldaneParentGapAssumptionErasedControl,
    physicalHaldaneHierarchyContinuedFractionChangedControl,
    physicalHaldaneChildCoulombExistenceDeclaredProvenControl,
    physicalHaldaneFixedFieldChargeReadout,
    physicalHaldaneHierarchyScopeReadout,
    physicalHaldaneSphericalFluxReadout, physicalLaughlinJastrowReadout]
  rfl

theorem haldane_coordinate_exchange_symmetry_and_geometric_winding_are_independent :
    PhysicalHaldaneCoordinateExchangeSymmetryAt
        physicalHaldaneCoordinateExchangeReadout ∧
      ¬PhysicalHaldaneCoordinateExchangeSymmetryAt
          physicalHaldaneCoordinateSymmetryErasedControl ∧
        PhysicalHaldaneCoordinateExchangeSymmetryAt
            physicalHaldaneGeometricPhaseForcedToZeroControl ∧
          physicalHaldaneCoordinateExchangeReadout.encirclingStatisticalPhaseValue ≠
            physicalHaldaneGeometricPhaseForcedToZeroControl.encirclingStatisticalPhaseValue := by
  refine ⟨physical_haldane_coordinate_symmetry_does_not_erase_adiabatic_holonomy.1,
    ?_, ?_, ?_⟩
  · norm_num [PhysicalHaldaneCoordinateExchangeSymmetryAt,
      physicalHaldaneCoordinateSymmetryErasedControl,
      physicalHaldaneCoordinateExchangeReadout,
      physicalHaldaneSphericalFluxReadout, physicalLaughlinJastrowReadout]
  · norm_num [PhysicalHaldaneCoordinateExchangeSymmetryAt,
      physicalHaldaneGeometricPhaseForcedToZeroControl,
      physicalHaldaneCoordinateExchangeReadout,
      physicalHaldaneSphericalFluxReadout, physicalLaughlinJastrowReadout]
  · dsimp [physicalHaldaneGeometricPhaseForcedToZeroControl,
      physicalHaldaneCoordinateExchangeReadout,
      physicalHaldaneSphericalFluxReadout, physicalLaughlinJastrowReadout]
    have positive := Real.pi_pos
    linarith

theorem arovas_adiabaticity_dynamical_separation_charge_and_finite_size_are_independent :
    PhysicalArovasAdiabaticDensityChargePhaseAt
        physicalArovasAdiabaticChargeReadout ∧
      ¬PhysicalArovasAdiabaticDensityChargePhaseAt
          physicalArovasAdiabaticAssumptionErasedControl ∧
        ¬PhysicalArovasAdiabaticDensityChargePhaseAt
            physicalArovasDynamicalPhaseSeparationErasedControl ∧
          ¬PhysicalArovasAdiabaticDensityChargePhaseAt
              physicalArovasDensityChargeChangedControl ∧
            ¬PhysicalArovasAdiabaticDensityChargePhaseAt
                physicalArovasFiniteSizeCorrectionErasedControl := by
  refine ⟨physical_arovas_adiabatic_density_phase_determines_fractional_charge.1,
    ?_, ?_, ?_, ?_⟩
  · norm_num [PhysicalArovasAdiabaticDensityChargePhaseAt,
      physicalArovasAdiabaticAssumptionErasedControl,
      physicalArovasAdiabaticChargeReadout, physicalLaughlinJastrowReadout]
  · norm_num [PhysicalArovasAdiabaticDensityChargePhaseAt,
      physicalArovasDynamicalPhaseSeparationErasedControl,
      physicalArovasAdiabaticChargeReadout, physicalLaughlinJastrowReadout]
  · norm_num [PhysicalArovasAdiabaticDensityChargePhaseAt,
      physicalArovasDensityChargeChangedControl,
      physicalArovasAdiabaticChargeReadout, physicalLaughlinJastrowReadout]
  · norm_num [PhysicalArovasAdiabaticDensityChargePhaseAt,
      physicalArovasFiniteSizeCorrectionErasedControl,
      physicalArovasAdiabaticChargeReadout, physicalLaughlinJastrowReadout]

theorem arovas_enclosed_density_full_winding_exchange_and_potential_are_independent :
    PhysicalArovasInsideOutsideEncirclingDifferenceAt
        physicalArovasEncirclingReadout ∧
      ¬PhysicalArovasInsideOutsideEncirclingDifferenceAt
          physicalArovasInsideOutsideDensityChangeErasedControl ∧
        ¬PhysicalArovasInsideOutsideEncirclingDifferenceAt
            physicalArovasEncirclingPhaseErasedControl ∧
          PhysicalArovasFractionalExchangeAndStatisticalPotentialAt
              physicalArovasExchangeAndPotentialReadout ∧
            ¬PhysicalArovasFractionalExchangeAndStatisticalPotentialAt
                physicalArovasExchangeIdentifiedWithFullWindingControl ∧
              ¬PhysicalArovasFractionalExchangeAndStatisticalPotentialAt
                  physicalArovasStatisticalPotentialChangedControl ∧
                ¬PhysicalArovasFractionalExchangeAndStatisticalPotentialAt
                    physicalArovasGaugeConventionsConflatedControl := by
  refine ⟨physical_arovas_inside_outside_comparison_produces_fractional_winding.1,
    ?_, ?_,
    physical_arovas_exchange_is_half_winding_with_nontrivial_statistical_potential.1,
    ?_, ?_, ?_⟩
  · norm_num [PhysicalArovasInsideOutsideEncirclingDifferenceAt,
      physicalArovasInsideOutsideDensityChangeErasedControl,
      physicalArovasEncirclingReadout,
      physicalArovasAdiabaticChargeReadout, physicalLaughlinJastrowReadout]
  · intro retained
    have phaseEquation := retained.2.2.2.2.2.1
    dsimp [physicalArovasEncirclingPhaseErasedControl,
      physicalArovasEncirclingReadout,
      physicalArovasAdiabaticChargeReadout,
      physicalLaughlinJastrowReadout] at phaseEquation
    have positive := Real.pi_pos
    linarith
  · intro retained
    have exchangeEquation := retained.2.2.2.2.1
    dsimp [physicalArovasExchangeIdentifiedWithFullWindingControl,
      physicalArovasExchangeAndPotentialReadout,
      physicalArovasAdiabaticChargeReadout,
      physicalLaughlinJastrowReadout] at exchangeEquation
    have positive := Real.pi_pos
    linarith
  · intro retained
    have potentialEquation := retained.2.2.2.2.2.2.2.2.1
    dsimp [physicalArovasStatisticalPotentialChangedControl,
      physicalArovasExchangeAndPotentialReadout,
      physicalArovasAdiabaticChargeReadout,
      physicalLaughlinJastrowReadout] at potentialEquation
    have positive := Real.pi_pos
    nlinarith
  · norm_num [PhysicalArovasFractionalExchangeAndStatisticalPotentialAt,
      physicalArovasGaugeConventionsConflatedControl,
      physicalArovasExchangeAndPotentialReadout,
      physicalArovasAdiabaticChargeReadout, physicalLaughlinJastrowReadout]

theorem arovas_variational_wavefunction_and_uncontrolled_many_body_scope_are_independent :
    PhysicalArovasVariationalAdiabaticScopeAt
        physicalArovasVariationalScopeReadout ∧
      ¬PhysicalArovasVariationalAdiabaticScopeAt
          physicalArovasVariationalStateDeclaredPhysicallyExactControl ∧
        ¬PhysicalArovasVariationalAdiabaticScopeAt
            physicalArovasManyBodyCorrectionsDeclaredControlledControl := by
  norm_num [PhysicalArovasVariationalAdiabaticScopeAt,
    physicalArovasVariationalStateDeclaredPhysicallyExactControl,
    physicalArovasManyBodyCorrectionsDeclaredControlledControl,
    physicalArovasVariationalScopeReadout,
    physicalArovasAdiabaticChargeReadout, physicalLaughlinJastrowReadout]

theorem fractional_hall_source_overclaims_remain_epistemically_unestablished :
    ¬physicalFractionalHallEstablishment.establishedAt
        .variationalOverlapProvesExactCoulombGroundState .laughlin1983 ∧
      ¬physicalFractionalHallEstablishment.establishedAt
          .fractionalChargeAloneProvesHallPlateau .laughlin1983 ∧
        ¬physicalFractionalHallEstablishment.establishedAt
            .finiteSphereFillingEqualsThermodynamicFilling .haldane1983 ∧
          ¬physicalFractionalHallEstablishment.establishedAt
              .symmetricQuasiholeCoordinatesEliminateBerryExchangePhase
                .haldane1983 ∧
            ¬physicalFractionalHallEstablishment.establishedAt
                .fractionalChargeAloneDeterminesExchangeStatistics
                  .arovasSchriefferWilczek1984 ∧
              physicalFractionalHallPossibility.TentativeAt
                physicalFractionalHallEstablishment
                  .childCoulombFluidMayExist .haldane1983 ∧
                physicalFractionalHallPossibility.TentativeAt
                  physicalFractionalHallEstablishment
                    .manyBodyCorrectionsMayPreserveExchangePhase
                      .arovasSchriefferWilczek1984 ∧
                  ¬physicalFractionalHallEstablishment.establishedAt
                      .hierarchyConstructionProvesChildCoulombFluidExists
                        .haldane1983 ∧
                    ¬physicalFractionalHallEstablishment.establishedAt
                        .allManyBodyCorrectionsToExchangePhaseAreControlled
                          .arovasSchriefferWilczek1984 := by
  simp [physicalFractionalHallPossibility,
    physicalFractionalHallEstablishment,
    PossibilityStatusContext.TentativeAt]

theorem
    fractional_hall_sources_distinguish_planar_screening_spherical_flux_adiabatic_exchange_and_scope :
    PhysicalLaughlinLowestLandauJastrowTrialStateAt physicalLaughlinJastrowReadout ∧
      PhysicalLaughlinPlasmaPhantomChargeScreeningAt
          physicalLaughlinPlasmaScreeningReadout ∧
        PhysicalLaughlinIndependentFluxInsertionCountingAt
            physicalLaughlinFluxInsertionReadout ∧
          PhysicalHaldaneSphericalMonopoleFluxAndShiftAt
              physicalHaldaneSphericalFluxReadout ∧
            PhysicalHaldaneFixedFieldFractionalExcitationCountingAt
                physicalHaldaneFixedFieldChargeReadout ∧
              PhysicalHaldaneHierarchyAndInteractionScopeAt
                  physicalHaldaneHierarchyScopeReadout ∧
                PhysicalArovasAdiabaticDensityChargePhaseAt
                    physicalArovasAdiabaticChargeReadout ∧
                  PhysicalArovasInsideOutsideEncirclingDifferenceAt
                      physicalArovasEncirclingReadout ∧
                    PhysicalArovasFractionalExchangeAndStatisticalPotentialAt
                        physicalArovasExchangeAndPotentialReadout ∧
                      PhysicalArovasVariationalAdiabaticScopeAt
                          physicalArovasVariationalScopeReadout ∧
                        physicalHaldaneSphericalFluxReadout.finiteSphereFillingValue ≠
                            physicalHaldaneSphericalFluxReadout.thermodynamicParentFillingValue ∧
                          ¬physicalFractionalHallEstablishment.establishedAt
                              .symmetricQuasiholeCoordinatesEliminateBerryExchangePhase
                                .haldane1983 := by
  refine ⟨physical_laughlin_trial_state_retains_odd_exponent_and_variational_scope.1,
    physical_laughlin_plasma_screening_and_flux_insertion_independently_give_charge.1,
    physical_laughlin_plasma_screening_and_flux_insertion_independently_give_charge.2.1,
    physical_haldane_spherical_flux_retains_monopole_shift_and_finite_size_filling.1,
    physical_haldane_fixed_field_counting_creates_three_fractional_quasiholes.1,
    physical_haldane_hierarchy_requires_parent_gap_but_does_not_prove_child_existence.1,
    physical_arovas_adiabatic_density_phase_determines_fractional_charge.1,
    physical_arovas_inside_outside_comparison_produces_fractional_winding.1,
    physical_arovas_exchange_is_half_winding_with_nontrivial_statistical_potential.1,
    arovas_variational_wavefunction_and_uncontrolled_many_body_scope_are_independent.1,
    ?_, fractional_hall_source_overclaims_remain_epistemically_unestablished.2.2.2.1⟩
  norm_num [physicalHaldaneSphericalFluxReadout, physicalLaughlinJastrowReadout]

/--
Laughlin's phantom-screening and orbital-counting branches are distinct, and
his one-third screened charge differs physically from the one-fifth
adiabatic Berry-density example. A completed Hall charge and both sourced
child explanations nevertheless fail to provide a missing paper-local
charge-identification handoff.
-/
theorem
    completed_fractional_hall_charge_and_child_sources_without_handoff_derivation_have_no_source_sensitive_composition :
    physicalLaughlinPlasmaScreeningReadout.source ≠
        physicalArovasAdiabaticChargeReadout.source ∧
      physicalLaughlinPlasmaScreeningReadout.derivation ≠
          physicalArovasAdiabaticChargeReadout.derivation ∧
        physicalLaughlinPlasmaScreeningReadout.branch ≠
            physicalLaughlinFluxInsertionReadout.branch ∧
          physicalLaughlinPlasmaScreeningReadout.phantomChargeValue = 1 ∧
            physicalLaughlinPlasmaScreeningReadout.plasmaInverseTemperatureValue =
                (1 : Real) / 3 ∧
              physicalLaughlinPlasmaScreeningReadout.quasiholeChargeMagnitudeValue =
                  (1 : Real) / 3 ∧
                physicalArovasAdiabaticChargeReadout.quasiholeChargeMagnitudeValue =
                    (1 : Real) / 5 ∧
                  physicalArovasAdiabaticChargeReadout.quasiparticleChargeValue =
                      -((1 : Real) / 5) ∧
                    physicalArovasAdiabaticChargeReadout.finiteHoleSizeCorrectionValue =
                        (1 : Real) / 100 ∧
                      physicalArovasAdiabaticChargeReadout.selectedAdiabaticStateVariational =
                          true ∧
                        (physicalLaughlinFractionalChargeContext
                            |>.NonvacuousFractionalHallQuasiholeChargeAt
                              physicalLaughlinFractionalChargeModel) ∧
                          (physicalLaughlinFractionalChargeModel.chargeAssignment
                            |>.DirectSourceStructuralFunctionalChargeAssignmentExplanationAt
                              physicalLaughlinFractionalChargeModel.selectedChargeModel
                                () (fun _ : Unit => True)) ∧
                            (physicalLaughlinFractionalChargeContext
                              |>.DirectSourceStructuralFractionalHallChargeExplanationAt
                                physicalLaughlinFractionalChargeModel
                                  () (fun _ : Unit => True)) ∧
                              ¬(physicalLaughlinFractionalChargeContext
                                |>.SourceSensitiveFunctionalChargeSupportedFractionalHallChargeAt
                                  physicalLaughlinFractionalChargeModel.selectedChargeModel
                                    physicalLaughlinFractionalChargeModel
                                      () (fun _ : Unit => True)
                                      () (fun _ : Unit => True)
                                      () (fun _ : Unit => False)) := by
  obtain ⟨_differentSystem, _differentQuasihole, _differentFilling,
    _unassignedValue, _notAssigned, _integerValue, _notFractionalInteger,
    _notLocalized, established, _arovasEstablished⟩ :=
    fractional_hall_charge_distinguishes_fluids_holes_fillings_assignment_and_localized_controls
  have assignment := established.2.1
  have chargeExplanation :=
    physicalLaughlinFractionalChargeModel.chargeAssignment
      |>.source_derivation_and_applicable_route_realize_source_structural_functional_charge_assignment_explanation
        () (fun _ : Unit => True) trivial
          (physicalLaughlinFractionalChargeModel.chargeAssignment
            |>.established_assignment_exposes_complete_route assignment)
  have hallExplanation :=
    physicalLaughlinFractionalChargeContext
      |>.source_derivation_and_applicable_route_realize_source_structural_fractional_hall_charge_explanation
        () (fun _ : Unit => True) trivial
          (physicalLaughlinFractionalChargeContext
            |>.established_fractional_charge_reconstructs_complete_route
              established)
  refine
    ⟨by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl,
      physicalLaughlinFractionalChargeContext
        |>.established_fractional_charge_exhibits_nonvacuous_fractional_hall_quasihole_charge
          established,
      chargeExplanation, hallExplanation, ?_⟩
  intro composition
  exact
    physicalLaughlinFractionalChargeContext
      |>.source_sensitive_fractional_hall_charge_exposes_handoff_derivation
        composition

end Countermodels

end FractionalHallQuasiholeChargeContext

end PhysicsLogic.Framework
