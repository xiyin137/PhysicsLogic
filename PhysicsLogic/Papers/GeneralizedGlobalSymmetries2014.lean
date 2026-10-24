import Mathlib.Algebra.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PhysicsLogic.Framework.BrokenSymmetrySpectrum
import PhysicsLogic.Framework.Charge
import PhysicsLogic.Framework.InfraredOrderSuppression

/-!
# Formal Logic of Generalized Global Symmetries (2014)

This module parses six central routes in the original arXiv v1 paper:

* the intrinsic topological-defect definition of a higher-form symmetry;
* the proof that every positive-form symmetry group is Abelian;
* finite-volume selection rules for charged extended operators;
* the electric and magnetic one-form symmetries of pure four-dimensional
  Maxwell theory and their mixed anomaly;
* Coulomb-phase symmetry breaking and the photon Goldstone interpretation.
* the generalized Coleman-Mermin-Wagner infrared obstruction to breaking a
  continuous or discrete higher-form symmetry below its dimension threshold.

The differential-form and quantum-field-theory calculations are represented
by their exact proposition-valued outputs. Their logical consequences are
checked here.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.GeneralizedGlobalSymmetries2014

open PhysicsLogic.Framework
open PhysicsLogic.Paradigm.SymmetryBreakingAndAnomaly
open Filter Topology

universe u v w x y z

inductive OneFormSector where
  | electric
  | magnetic
deriving DecidableEq, Repr

/--
Electric and magnetic charges of a Maxwell line operator. Keeping both
components explicit distinguishes Wilson, 't Hooft, and dyonic lines by
physical charge data rather than by names.
-/
structure MaxwellLineCharge where
  electric : ℤ
  magnetic : ℤ
deriving DecidableEq, Repr

namespace MaxwellLineCharge

def unitElectric : MaxwellLineCharge :=
  { electric := 1, magnetic := 0 }

def unitMagnetic : MaxwellLineCharge :=
  { electric := 0, magnetic := 1 }

end MaxwellLineCharge

/--
Paper-local data for the intrinsic definition of a `q`-form global symmetry.
The structure stores operators and physical relations, but no proof that the
relations required by the definition hold.
-/
structure HigherFormFramework
    (G : Type u) (Defect : Type v) (ChargedOperator : Type w)
    (Phase : Type x) where
  spacetimeDimension : Nat
  formDegree : Nat
  symmetryDefect : G → Defect
  fuseDefects : Defect → Defect → Defect
  DefectDeformation : Type v
  continuousDefectExchangeDeformationAt :
    DefectDeformation → Defect → Defect → Prop
  defectIsTopological : Defect → Prop
  defectSupportDimension : Defect → Nat
  chargedSupportDimension : ChargedOperator → Nat
  isChargedOperator : ChargedOperator → Prop
  links : Defect → ChargedOperator → Prop
  actionPhase : G → ChargedOperator → Phase
  operatorProduct : Defect → ChargedOperator → ChargedOperator
  reverseProduct : ChargedOperator → Defect → ChargedOperator
  scaleOperator : Phase → ChargedOperator → ChargedOperator

namespace HigherFormFramework

variable
  {G : Type u} {Defect : Type v} {ChargedOperator : Type w}
  {Phase : Type x} [Group G]

/-- The intrinsic definition in section 3, including faithful group labels. -/
def HasHigherFormSymmetry
    (framework : HigherFormFramework G Defect ChargedOperator Phase) : Prop :=
  framework.formDegree < framework.spacetimeDimension ∧
    (∀ g,
      framework.defectIsTopological (framework.symmetryDefect g)) ∧
    (∀ g,
      framework.defectSupportDimension (framework.symmetryDefect g) +
          framework.formDegree + 1 =
        framework.spacetimeDimension) ∧
    (∀ g h,
      framework.fuseDefects
          (framework.symmetryDefect g) (framework.symmetryDefect h) =
        framework.symmetryDefect (g * h)) ∧
    Function.Injective framework.symmetryDefect ∧
    (∀ charged,
      framework.isChargedOperator charged →
        framework.chargedSupportDimension charged =
          framework.formDegree)

/--
For positive form degree, the two parallel symmetry defects can pass each
other by a topological deformation, so their ordered products agree.
-/
def PositiveFormDefectsCanBeExchanged
    (framework : HigherFormFramework G Defect ChargedOperator Phase) : Prop :=
  0 < framework.formDegree ∧
    ∀ g h,
      ∃ deformation : framework.DefectDeformation,
        framework.continuousDefectExchangeDeformationAt deformation
            (framework.symmetryDefect g) (framework.symmetryDefect h) ∧
          framework.fuseDefects
              (framework.symmetryDefect g) (framework.symmetryDefect h) =
            framework.fuseDefects
              (framework.symmetryDefect h) (framework.symmetryDefect g)

def SymmetryLabelsCommute
    (_framework : HigherFormFramework G Defect ChargedOperator Phase) : Prop :=
  ∀ g h : G, g * h = h * g

/--
The paper's deformation argument proves that a positive-form symmetry group
is Abelian. Injectivity is important: equality of defects must imply equality
of the group elements labeling them.
-/
theorem positive_form_symmetry_labels_commute
    (framework : HigherFormFramework G Defect ChargedOperator Phase)
    (kinematics : framework.HasHigherFormSymmetry)
    (exchange : framework.PositiveFormDefectsCanBeExchanged) :
    framework.SymmetryLabelsCommute := by
  rcases kinematics with
    ⟨_, _topological, _codimension, fusion, faithful, _chargedDimension⟩
  rcases exchange with ⟨_positiveDegree, exchangeDefects⟩
  intro g h
  rcases exchangeDefects g h with
    ⟨_deformation, _continuousDeformation, commuteDefects⟩
  apply faithful
  rw [← fusion g h, ← fusion h g]
  exact commuteDefects

omit [Group G] in
theorem positive_form_exchange_retains_continuous_deformation
    (framework : HigherFormFramework G Defect ChargedOperator Phase)
    (exchange : framework.PositiveFormDefectsCanBeExchanged) :
    ∀ g h,
      ∃ deformation : framework.DefectDeformation,
        framework.continuousDefectExchangeDeformationAt deformation
          (framework.symmetryDefect g) (framework.symmetryDefect h) := by
  intro g h
  rcases exchange.2 g h with
    ⟨deformation, continuousDeformation, _commuteDefects⟩
  exact ⟨deformation, continuousDeformation⟩

/-- The phase `g(V)` in equation (3.3) is a representation of the group. -/
def ActionPhasesFormRepresentation
    [Group Phase]
    (framework : HigherFormFramework G Defect ChargedOperator Phase) : Prop :=
  (∀ charged,
      framework.isChargedOperator charged →
        framework.actionPhase 1 charged = 1) ∧
    (∀ g h charged,
      framework.isChargedOperator charged →
        framework.actionPhase (g * h) charged =
          framework.actionPhase g charged *
            framework.actionPhase h charged)

/-- The linking-sphere action of equation (3.3). -/
def HasLinkingAction
    [Group Phase]
    (framework : HigherFormFramework G Defect ChargedOperator Phase) : Prop :=
  framework.ActionPhasesFormRepresentation ∧
    ∀ g charged,
      framework.isChargedOperator charged →
        framework.links (framework.symmetryDefect g) charged →
          framework.operatorProduct (framework.symmetryDefect g) charged =
            framework.scaleOperator
              (framework.actionPhase g charged)
              (framework.reverseProduct charged (framework.symmetryDefect g))

theorem linking_action_phases_form_group_representation
    [Group Phase]
    (framework : HigherFormFramework G Defect ChargedOperator Phase)
    (linkingAction : framework.HasLinkingAction) :
    framework.ActionPhasesFormRepresentation :=
  linkingAction.1

def ChargedOperatorsHaveQDimensionalLinkingAction
    (framework : HigherFormFramework G Defect ChargedOperator Phase) : Prop :=
  ∀ g charged,
    framework.isChargedOperator charged →
      framework.links (framework.symmetryDefect g) charged →
        framework.chargedSupportDimension charged =
            framework.formDegree ∧
          framework.operatorProduct (framework.symmetryDefect g) charged =
            framework.scaleOperator
              (framework.actionPhase g charged)
              (framework.reverseProduct
                charged (framework.symmetryDefect g))

theorem charged_operator_has_q_dimensional_linking_action
    [Group Phase]
    (framework : HigherFormFramework G Defect ChargedOperator Phase)
    (kinematics : framework.HasHigherFormSymmetry)
    (linkingAction : framework.HasLinkingAction)
    {g : G} {charged : ChargedOperator}
    (isCharged : framework.isChargedOperator charged)
    (linked : framework.links (framework.symmetryDefect g) charged) :
    framework.chargedSupportDimension charged = framework.formDegree ∧
      framework.operatorProduct (framework.symmetryDefect g) charged =
        framework.scaleOperator
          (framework.actionPhase g charged)
          (framework.reverseProduct charged (framework.symmetryDefect g)) := by
  exact ⟨kinematics.2.2.2.2.2 charged isCharged,
    linkingAction.2 g charged isCharged linked⟩

theorem all_charged_operators_have_q_dimensional_linking_action
    [Group Phase]
    (framework : HigherFormFramework G Defect ChargedOperator Phase)
    (kinematics : framework.HasHigherFormSymmetry)
    (linkingAction : framework.HasLinkingAction) :
    framework.ChargedOperatorsHaveQDimensionalLinkingAction := by
  intro g charged isCharged linked
  exact framework.charged_operator_has_q_dimensional_linking_action
    kinematics linkingAction isCharged linked

end HigherFormFramework

namespace HigherFormCountermodels

inductive CandidateDefectExchange where
  | commutingProductsOnly
  | continuousDeformationWitnessed
deriving DecidableEq

structure ReducedDefectExchangeReadout where
  firstFusionCharge : Int
  secondFusionCharge : Int
  initialSupportPosition : Int
  continuousExchangeEndpoint : Int

def defectExchangeReadout :
    CandidateDefectExchange → ReducedDefectExchangeReadout
  | .commutingProductsOnly =>
      { firstFusionCharge := 1
        secondFusionCharge := 1
        initialSupportPosition := 0
        continuousExchangeEndpoint := 1 }
  | .continuousDeformationWitnessed =>
      { firstFusionCharge := 1
        secondFusionCharge := 1
        initialSupportPosition := 1
        continuousExchangeEndpoint := 1 }

def orderedDefectProductsAgree : CandidateDefectExchange → Prop
  | candidate =>
      (defectExchangeReadout candidate).firstFusionCharge =
        (defectExchangeReadout candidate).secondFusionCharge

def continuousDefectExchangeWitnessed : CandidateDefectExchange → Prop
  | candidate =>
      (defectExchangeReadout candidate).initialSupportPosition =
        (defectExchangeReadout candidate).continuousExchangeEndpoint

theorem commuting_ordered_products_do_not_supply_continuous_defect_exchange :
    orderedDefectProductsAgree .commutingProductsOnly ∧
      ¬continuousDefectExchangeWitnessed .commutingProductsOnly := by
  norm_num [orderedDefectProductsAgree, continuousDefectExchangeWitnessed,
    defectExchangeReadout]

end HigherFormCountermodels

/--
The compact-spacetime setup of section 7.1. The selected loop may be
disconnected in general; only its total symmetry phase matters.
-/
structure SelectionRuleFramework (Spacetime : Type u) (Loop : Type v) where
  spacetime : Spacetime
  chargedLoop : Loop
  expectation : Loop → Complex
  symmetryPhase : Loop → Complex
  spacetimeIsCompact : Spacetime → Prop
  wrapsHomologicallyNontrivialCycle : Loop → Spacetime → Prop
  chargedUnderOneFormSymmetry : Loop → Prop

namespace SelectionRuleFramework

variable {Spacetime : Type u} {Loop : Type v}

def CompactChargedLoopSetup
    (framework : SelectionRuleFramework Spacetime Loop) : Prop :=
  framework.spacetimeIsCompact framework.spacetime ∧
    framework.wrapsHomologicallyNontrivialCycle
      framework.chargedLoop framework.spacetime ∧
    framework.chargedUnderOneFormSymmetry framework.chargedLoop

/--
Changing variables by the one-form symmetry leaves the functional integral
invariant but multiplies the charged insertion by its phase.
-/
def WardIdentity
    (framework : SelectionRuleFramework Spacetime Loop) : Prop :=
  framework.CompactChargedLoopSetup →
    framework.expectation framework.chargedLoop =
      framework.symmetryPhase framework.chargedLoop *
        framework.expectation framework.chargedLoop

def HasNontrivialCharge
    (framework : SelectionRuleFramework Spacetime Loop) : Prop :=
  framework.symmetryPhase framework.chargedLoop ≠ 1

def ChargedLoopExpectationVanishes
    (framework : SelectionRuleFramework Spacetime Loop) : Prop :=
  framework.expectation framework.chargedLoop = 0

/--
The selection rule is an algebraic consequence of the Ward identity and a
nontrivial charge. Compactness and nontrivial winding are retained as the
physical hypotheses under which the paper applies that identity.
-/
theorem compact_charged_loop_expectation_vanishes
    (framework : SelectionRuleFramework Spacetime Loop)
    (_setup : framework.CompactChargedLoopSetup)
    (ward : framework.WardIdentity)
    (nontrivial : framework.HasNontrivialCharge) :
    framework.ChargedLoopExpectationVanishes := by
  have wardAtSetup := ward _setup
  have factorNonzero :
      (1 - framework.symmetryPhase framework.chargedLoop) ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm nontrivial)
  have productZero :
      (1 - framework.symmetryPhase framework.chargedLoop) *
          framework.expectation framework.chargedLoop = 0 := by
    calc
      (1 - framework.symmetryPhase framework.chargedLoop) *
          framework.expectation framework.chargedLoop =
          framework.expectation framework.chargedLoop -
          framework.symmetryPhase framework.chargedLoop *
            framework.expectation framework.chargedLoop := by ring
      _ = 0 := by rw [← wardAtSetup]; ring
  exact (mul_eq_zero.mp productZero).resolve_left factorNonzero

end SelectionRuleFramework

namespace SelectionRuleCountermodels

def compactChargedLoopWithoutWardIdentity :
    SelectionRuleFramework Unit Unit where
  spacetime := ()
  chargedLoop := ()
  expectation := fun _ => 1
  symmetryPhase := fun _ => -1
  spacetimeIsCompact := fun _ => True
  wrapsHomologicallyNontrivialCycle := fun _ _ => True
  chargedUnderOneFormSymmetry := fun _ => True

theorem compact_nontrivially_charged_loop_need_not_have_zero_expectation :
    compactChargedLoopWithoutWardIdentity.CompactChargedLoopSetup ∧
      compactChargedLoopWithoutWardIdentity.HasNontrivialCharge ∧
      ¬compactChargedLoopWithoutWardIdentity.ChargedLoopExpectationVanishes ∧
      ¬compactChargedLoopWithoutWardIdentity.WardIdentity := by
  refine ⟨⟨trivial, trivial, trivial⟩, ?_, ?_, ?_⟩
  · norm_num [SelectionRuleFramework.HasNontrivialCharge,
      compactChargedLoopWithoutWardIdentity]
  · norm_num [SelectionRuleFramework.ChargedLoopExpectationVanishes,
      compactChargedLoopWithoutWardIdentity]
  · intro ward
    have identity :=
      ward (by exact ⟨trivial, trivial, trivial⟩)
    norm_num [compactChargedLoopWithoutWardIdentity] at identity

end SelectionRuleCountermodels

/--
Paper-local semantic data for pure four-dimensional `U(1)` gauge theory.
`TwoForm` and `ThreeForm` keep the current equations typed without attempting
to formalize differential geometry in this paper module.
-/
structure MaxwellFramework
    (TwoForm : Type u) (ThreeForm : Type v) (Loop : Type w)
    (Photon : Type x) (Background : Type y) where
  coupling : Real
  fieldStrength : TwoForm
  hodgeStar : TwoForm → TwoForm
  scaleTwoForm : Real → TwoForm → TwoForm
  scaleThreeForm : Real → ThreeForm → ThreeForm
  exteriorDerivative : TwoForm → ThreeForm
  zeroThreeForm : ThreeForm
  electricCurrent : TwoForm
  magneticCurrent : TwoForm

  wilsonLoop : Loop
  tHooftLoop : Loop
  photon : Photon

  loopSupportDimension : Loop → Nat
  loopIsGenuine : Loop → Prop
  loopCharge : Loop → MaxwellLineCharge
  gaugePotentialLineIntegral : Loop → Real
  loopObservable : Loop → Complex
  magneticFluxAround : Loop → Real

  currentGeneratesSector : TwoForm → OneFormSector → Prop
  continuousOneFormSymmetry : OneFormSector → Prop
  loopChargedUnder : Loop → OneFormSector → Prop
  staticPotential : Loop → Real → Real
  renormalizedLoopExpectation : Loop → Real → Real
  approachesAtLargeSeparation : (Real → Real) → Real → Prop
  spontaneouslyBroken : OneFormSector → Prop
  photonMass : Photon → Real
  photonPolarizationComponent : Photon → Nat → Real
  photonMomentumComponent : Photon → Nat → Real
  photonMomentumPositionPairing : Photon → Real
  currentPhotonMatrixElement :
    TwoForm → Photon → Nat → Nat → Complex
  photonIsGoldstoneOf : Photon → OneFormSector → Prop

  genericBackgroundFor : Background → OneFormSector → Prop
  backgroundCurvature : Background → ThreeForm
  gaugeCurrentInBackground : Background → ThreeForm
  electricCurrentDerivativeIn : Background → ThreeForm
  sectorCoupledToBackground : OneFormSector → Background → Prop
  wellDefinedElectricCurrentImprovementExists : Background → Prop
  hasMixedAnomaly : OneFormSector → OneFormSector → Prop
  canGaugeTogether : OneFormSector → OneFormSector → Prop

namespace MaxwellFramework

variable
  {TwoForm : Type u} {ThreeForm : Type v} {Loop : Type w}
  {Photon : Type x} {Background : Type y}

/--
The paper's explicit electromagnetic line-charge data realizes the shared
relational charge framework on genuine one-dimensional line operators.
-/
def lineChargeContext
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (selectedLoop : Loop) :
    ChargeAssignmentContext Loop MaxwellLineCharge Unit :=
  ChargeAssignmentContext.ofFunction
    (fun loop _ =>
      framework.loopSupportDimension loop = 1 ∧
        framework.loopIsGenuine loop)
    (fun loop _ => framework.loopCharge loop)
    selectedLoop ()

/--
The electromagnetic line-charge map as a model of the selected Maxwell
framework and one represented genuine line operator.
-/
def lineChargeInterpretation
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (selectedLoop : Loop) :
    ChargeInterpretation
      (MaxwellFramework TwoForm ThreeForm Loop Photon Background)
      Loop Loop MaxwellLineCharge Unit where
  theoryUsesChargeModel := fun theory model =>
    theory = framework ∧
      ∀ loop,
        model.chargeAt loop () = framework.loopCharge loop
  chargeModelRepresentsWorld := fun model world _ =>
    world = model.carrier
  theoryCarriesCharge := fun theory model charge _ =>
    theory = framework ∧
      theory.loopSupportDimension model.carrier = 1 ∧
        theory.loopIsGenuine model.carrier ∧
          theory.loopCharge model.carrier = charge
  physicalCarriesCharge := fun world model charge _ =>
    world = model.carrier ∧
      framework.loopSupportDimension world = 1 ∧
        framework.loopIsGenuine world ∧
          framework.loopCharge world = charge
  theoryAssignmentClaim := fun theory model claim _regime =>
    theory = framework ∧
      (framework.lineChargeContext selectedLoop).ClaimHoldsAt model claim
  physicalAssignmentClaim := fun world model claim _regime =>
    world = model.carrier ∧
      (framework.lineChargeContext selectedLoop).ClaimHoldsAt model claim

/-- Exact proof-free charge model for one genuine Maxwell line. -/
def lineChargeModel
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (loop : Loop) : ChargeModel Loop MaxwellLineCharge Unit :=
  (framework.lineChargeContext loop).selectedModel

theorem line_charge_model_retains_paper_semantics
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (loop : Loop) :
    (framework.lineChargeContext loop).SelectedChargeSemanticsAt
      (framework.lineChargeModel loop) :=
  rfl

theorem line_charge_context_is_functionally_realized
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (selectedLoop : Loop) :
    (framework.lineChargeContext selectedLoop).FunctionallyRealized :=
  ChargeAssignmentContext.ofFunction_is_functionally_realized
    (fun loop _ =>
      framework.loopSupportDimension loop = 1 ∧
      framework.loopIsGenuine loop)
    (fun loop _ => framework.loopCharge loop)
    selectedLoop ()

theorem line_charge_context_is_realized_by_loop_charge
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (selectedLoop : Loop) :
    (framework.lineChargeContext selectedLoop).FunctionallyRealizedBy
      (fun loop _ => framework.loopCharge loop) :=
  ChargeAssignmentContext.ofFunction_is_functionally_realized_by
    (fun loop _ =>
      framework.loopSupportDimension loop = 1 ∧
      framework.loopIsGenuine loop)
    (fun loop _ => framework.loopCharge loop)
    selectedLoop ()

theorem genuine_line_makes_charge_route_applicable
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    {loop : Loop}
    (line :
      framework.loopSupportDimension loop = 1 ∧
        framework.loopIsGenuine loop) :
    (framework.lineChargeContext loop).FunctionalAssignmentRouteApplicableAt
      (framework.lineChargeModel loop) := by
  exact
    ChargeAssignmentContext.functional_realization_by_and_admissibility_make_route_applicable
      (framework.lineChargeContext loop)
      (framework.line_charge_context_is_realized_by_loop_charge loop)
      line

theorem genuine_line_establishes_charge_assignment
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    {loop : Loop}
    (line :
      framework.loopSupportDimension loop = 1 ∧
        framework.loopIsGenuine loop) :
    (framework.lineChargeContext loop).EstablishedFunctionalChargeAssignmentAt
      (framework.lineChargeModel loop) := by
  have functional :
      (framework.lineChargeModel loop).FunctionallyRealized := by
    intro carrier charge regime
    rfl
  have admissible :
      (framework.lineChargeModel loop).SelectedCarrierAdmissible := by
    change framework.loopSupportDimension loop = 1 ∧
      framework.loopIsGenuine loop
    exact line
  have carries :
      (framework.lineChargeModel loop).carriesCharge
        (framework.lineChargeModel loop).carrier
        ((framework.lineChargeModel loop).chargeAt
          (framework.lineChargeModel loop).carrier
          (framework.lineChargeModel loop).regime)
        (framework.lineChargeModel loop).regime :=
    (functional
      (framework.lineChargeModel loop).carrier
      ((framework.lineChargeModel loop).chargeAt
        (framework.lineChargeModel loop).carrier
        (framework.lineChargeModel loop).regime)
      (framework.lineChargeModel loop).regime).mpr
        ⟨admissible, rfl⟩
  have unique :
      (framework.lineChargeModel loop).SelectedChargeUnique := by
    intro left right leftCharge rightCharge
    have leftData :=
      (functional (framework.lineChargeModel loop).carrier left
        (framework.lineChargeModel loop).regime).mp leftCharge
    have rightData :=
      (functional (framework.lineChargeModel loop).carrier right
        (framework.lineChargeModel loop).regime).mp rightCharge
    exact leftData.2.symm.trans rightData.2
  exact
    ⟨rfl, functional,
      ⟨admissible, carries⟩,
      ⟨admissible,
        ⟨(framework.lineChargeModel loop).chargeAt
          (framework.lineChargeModel loop).carrier
          (framework.lineChargeModel loop).regime,
          carries⟩,
        unique⟩⟩

/--
Original source: sections 4.1 and 5. Wilson and 't Hooft loops are genuine
one-dimensional operators carrying the selected electric-magnetic charge
pairs. A selected genuine line therefore occupies an actual shared charge
sector; one-form symmetry breaking and long-distance behavior remain separate.
-/
theorem genuine_line_exhibits_nonvacuous_shared_charge_assignment
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    {loop : Loop}
    (line :
      framework.loopSupportDimension loop = 1 ∧
        framework.loopIsGenuine loop) :
    (framework.lineChargeModel loop)
      |>.NonvacuousFunctionalChargeAssignmentAt :=
  (framework.lineChargeContext loop)
    |>.established_assignment_exhibits_nonvacuous_functional_route
      (framework.genuine_line_establishes_charge_assignment line)

theorem established_genuine_line_charge_assignment_realizes_every_shared_claim
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    {loop : Loop}
    (established :
      (framework.lineChargeContext loop).EstablishedFunctionalChargeAssignmentAt
        (framework.lineChargeModel loop)) :
    ∀ claim,
      (framework.lineChargeContext loop).ClaimHoldsAt
        (framework.lineChargeModel loop) claim :=
  (framework.lineChargeContext loop)
    |>.established_assignment_realizes_every_shared_claim
      established

theorem line_charge_model_inputs_establish_theory_model_grounding
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    {loop : Loop}
    (line :
      framework.loopSupportDimension loop = 1 ∧
        framework.loopIsGenuine loop) :
    (framework.lineChargeContext loop).TheoryModelGroundingAt
      (framework.lineChargeInterpretation loop)
      framework loop
      (framework.lineChargeModel loop) := by
  exact
    (framework.lineChargeContext loop)
      |>.theory_model_inputs_establish_grounding
        (framework.lineChargeInterpretation loop)
        framework loop
        (framework.lineChargeModel loop)
        ⟨framework.line_charge_model_retains_paper_semantics loop,
          by
            change framework.loopSupportDimension loop = 1 ∧
              framework.loopIsGenuine loop
            exact line⟩
        ⟨rfl, fun _ => rfl⟩
        rfl
        (fun _ modelConclusion =>
          ⟨rfl, modelConclusion.1.1, modelConclusion.1.2,
            modelConclusion.2⟩)
        (fun _ modelConclusion =>
          ⟨rfl, modelConclusion.1.1, modelConclusion.1.2,
            modelConclusion.2⟩)
        (fun _ modelConclusion => ⟨rfl, modelConclusion⟩)
        (fun _ modelConclusion => ⟨rfl, modelConclusion⟩)

theorem genuine_line_establishes_theory_model_grounded_charge_assignment
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    {loop : Loop}
    (line :
      framework.loopSupportDimension loop = 1 ∧
        framework.loopIsGenuine loop) :
    (framework.lineChargeContext loop).TheoryModelGroundedFunctionalChargeAssignmentAt
      (framework.lineChargeInterpretation loop)
      framework loop
      (framework.lineChargeModel loop) := by
  have established :=
    framework.genuine_line_establishes_charge_assignment line
  exact
    (framework.lineChargeContext loop)
      |>.established_assignment_and_grounding_establish_theory_model_grounded_assignment
        (framework.lineChargeInterpretation loop)
        established
        (framework
          |>.line_charge_model_inputs_establish_theory_model_grounding line)

theorem grounded_genuine_line_charge_assignment_transfers_every_shared_claim
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    {loop : Loop}
    (line :
      framework.loopSupportDimension loop = 1 ∧
        framework.loopIsGenuine loop) :
    ∀ claim,
      ((framework.lineChargeContext loop).toAssignmentTheoryModelContext
          (framework.lineChargeInterpretation loop)
        |>.theoryEntails
          (ChargeAssignmentContext.chargeTheoryAt
            framework (framework.lineChargeModel loop))
          claim ()) ∧
        ((framework.lineChargeContext loop).toAssignmentTheoryModelContext
            (framework.lineChargeInterpretation loop)
          |>.trueIn
            (ChargeAssignmentContext.chargeWorldAt
              loop (framework.lineChargeModel loop))
            claim ()) := by
  have grounded :=
    framework.genuine_line_establishes_theory_model_grounded_charge_assignment
      line
  exact
    (framework.lineChargeContext loop)
      |>.grounded_assignment_transfers_every_shared_claim
        grounded

def IsClosed
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (form : TwoForm) : Prop :=
  framework.exteriorDerivative form = framework.zeroThreeForm

def HasPureMaxwellCurrentDefinitions
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background) :
    Prop :=
  framework.coupling ≠ 0 ∧
    framework.electricCurrent =
      framework.scaleTwoForm
        (2 / framework.coupling ^ 2)
        (framework.hodgeStar framework.fieldStrength) ∧
    framework.magneticCurrent =
      framework.scaleTwoForm
        (1 / (2 * Real.pi)) framework.fieldStrength

def HasLinearExteriorDerivative
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background) :
    Prop :=
  (∀ coefficient form,
      framework.exteriorDerivative
          (framework.scaleTwoForm coefficient form) =
        framework.scaleThreeForm coefficient
          (framework.exteriorDerivative form)) ∧
    (∀ coefficient,
      framework.scaleThreeForm coefficient framework.zeroThreeForm =
        framework.zeroThreeForm)

def MaxwellEquationOfMotion
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background) :
    Prop :=
  framework.IsClosed (framework.hodgeStar framework.fieldStrength)

def BianchiIdentity
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background) :
    Prop :=
  framework.IsClosed framework.fieldStrength

theorem maxwell_currents_are_closed
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (definitions : framework.HasPureMaxwellCurrentDefinitions)
    (linearity : framework.HasLinearExteriorDerivative)
    (equationOfMotion : framework.MaxwellEquationOfMotion)
    (bianchi : framework.BianchiIdentity) :
    framework.IsClosed framework.electricCurrent ∧
      framework.IsClosed framework.magneticCurrent := by
  rcases definitions with
    ⟨_couplingNonzero, electricDefinition, magneticDefinition⟩
  rcases linearity with ⟨derivativeScale, scaleZero⟩
  constructor
  · unfold IsClosed
    rw [electricDefinition, derivativeScale, equationOfMotion, scaleZero]
  · unfold IsClosed
    rw [magneticDefinition, derivativeScale, bianchi, scaleZero]

def HasElectricMagneticCurrentAssignments
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background) :
    Prop :=
  framework.currentGeneratesSector
      framework.electricCurrent .electric ∧
    framework.currentGeneratesSector
      framework.magneticCurrent .magnetic

/--
The imported Noether-current principle has its exact logical output: a closed
two-form current assigned to a sector generates a continuous one-form global
symmetry in four dimensions.
-/
def ClosedCurrentGeneratesOneFormSymmetry
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background) :
    Prop :=
  ∀ current sector,
    framework.currentGeneratesSector current sector →
      framework.IsClosed current →
        framework.continuousOneFormSymmetry sector

theorem closed_maxwell_currents_generate_electric_and_magnetic_one_form_symmetries
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (closed :
      framework.IsClosed framework.electricCurrent ∧
        framework.IsClosed framework.magneticCurrent)
    (assignments : framework.HasElectricMagneticCurrentAssignments)
    (currentPrinciple : framework.ClosedCurrentGeneratesOneFormSymmetry) :
    framework.continuousOneFormSymmetry .electric ∧
      framework.continuousOneFormSymmetry .magnetic :=
  ⟨currentPrinciple framework.electricCurrent .electric
      assignments.1 closed.1,
    currentPrinciple framework.magneticCurrent .magnetic
      assignments.2 closed.2⟩

theorem pure_maxwell_has_electric_and_magnetic_one_form_symmetries
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (definitions : framework.HasPureMaxwellCurrentDefinitions)
    (linearity : framework.HasLinearExteriorDerivative)
    (equationOfMotion : framework.MaxwellEquationOfMotion)
    (bianchi : framework.BianchiIdentity)
    (assignments : framework.HasElectricMagneticCurrentAssignments)
    (currentPrinciple : framework.ClosedCurrentGeneratesOneFormSymmetry) :
    framework.continuousOneFormSymmetry .electric ∧
      framework.continuousOneFormSymmetry .magnetic := by
  have closed :=
    framework.maxwell_currents_are_closed
      definitions linearity equationOfMotion bianchi
  exact framework
    |>.closed_maxwell_currents_generate_electric_and_magnetic_one_form_symmetries
      closed assignments currentPrinciple

/--
Coupling a generic magnetic background gives a nonzero gauge current
`J = dB_m`, which obstructs conservation of the electric current.
-/
def MagneticBackgroundFieldEquation
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background) :
    Prop :=
  ∀ background,
    framework.genericBackgroundFor background .magnetic →
      framework.sectorCoupledToBackground .magnetic background ∧
        framework.electricCurrentDerivativeIn background =
          framework.gaugeCurrentInBackground background ∧
        framework.gaugeCurrentInBackground background =
          framework.backgroundCurvature background ∧
        framework.backgroundCurvature background ≠ framework.zeroThreeForm

def ElectricCurrentIsConservedIn
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (background : Background) : Prop :=
  framework.electricCurrentDerivativeIn background =
    framework.zeroThreeForm

def ElectricConservationRequiresZeroGaugeCurrent
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background) :
    Prop :=
  ∀ background,
    framework.electricCurrentDerivativeIn background =
        framework.gaugeCurrentInBackground background →
      framework.ElectricCurrentIsConservedIn background →
        framework.gaugeCurrentInBackground background =
          framework.zeroThreeForm

def SelectedGenericMagneticBackground
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (background : Background) : Prop :=
  framework.genericBackgroundFor background .magnetic

theorem electric_conservation_forces_zero_background_gauge_current
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background) :
    framework.ElectricConservationRequiresZeroGaugeCurrent := by
  intro background fieldEquation conserved
  unfold ElectricCurrentIsConservedIn at conserved
  rw [fieldEquation] at conserved
  exact conserved

def NoWellDefinedElectricCurrentImprovement
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background) :
    Prop :=
  ∀ background,
    framework.genericBackgroundFor background .magnetic →
      ¬framework.wellDefinedElectricCurrentImprovementExists background

theorem magnetic_background_and_conservation_criterion_obstruct_electric_conservation
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (fieldEquation : framework.MagneticBackgroundFieldEquation)
    (conservationCriterion :
      framework.ElectricConservationRequiresZeroGaugeCurrent)
    {background : Background}
    (generic :
      framework.SelectedGenericMagneticBackground background) :
    framework.sectorCoupledToBackground .magnetic background ∧
      ¬framework.ElectricCurrentIsConservedIn background := by
  rcases fieldEquation background generic with
    ⟨coupled, derivativeEquation, gaugeEquation, curvatureNonzero⟩
  refine ⟨coupled, ?_⟩
  intro conserved
  apply curvatureNonzero
  rw [← gaugeEquation]
  exact conservationCriterion background derivativeEquation conserved

theorem generic_magnetic_background_obstructs_electric_conservation
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (fieldEquation : framework.MagneticBackgroundFieldEquation)
    {background : Background}
    (generic :
      framework.genericBackgroundFor background .magnetic) :
    framework.sectorCoupledToBackground .magnetic background ∧
      ¬framework.ElectricCurrentIsConservedIn background := by
  exact framework
    |>.magnetic_background_and_conservation_criterion_obstruct_electric_conservation
      fieldEquation
      framework.electric_conservation_forces_zero_background_gauge_current
      generic

/--
The paper's anomaly criterion: if coupling one background destroys the other
current and no globally well-defined improvement restores it, the two
symmetries have a mixed 't Hooft anomaly and cannot both be gauged.
-/
def ElectricMagneticMixedAnomalyCriterion
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background) :
    Prop :=
  framework.continuousOneFormSymmetry .electric →
    framework.continuousOneFormSymmetry .magnetic →
      (∃ background,
          framework.sectorCoupledToBackground .magnetic background ∧
          ¬framework.ElectricCurrentIsConservedIn background ∧
          ¬framework.wellDefinedElectricCurrentImprovementExists
            background) →
        framework.hasMixedAnomaly .electric .magnetic ∧
          ¬framework.canGaugeTogether .electric .magnetic

theorem obstruction_and_generic_background_yield_mixed_anomaly
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (symmetries :
      framework.continuousOneFormSymmetry .electric ∧
        framework.continuousOneFormSymmetry .magnetic)
    (obstruction :
      ∀ background,
        framework.SelectedGenericMagneticBackground background →
          framework.sectorCoupledToBackground .magnetic background ∧
            ¬framework.ElectricCurrentIsConservedIn background)
    (noImprovement : framework.NoWellDefinedElectricCurrentImprovement)
    (criterion : framework.ElectricMagneticMixedAnomalyCriterion)
    {background : Background}
    (generic :
      framework.SelectedGenericMagneticBackground background) :
    framework.hasMixedAnomaly .electric .magnetic ∧
      ¬framework.canGaugeTogether .electric .magnetic := by
  apply criterion symmetries.1 symmetries.2
  have backgroundObstruction := obstruction background generic
  exact
    ⟨background, backgroundObstruction.1, backgroundObstruction.2,
      noImprovement background generic⟩

theorem pure_maxwell_electric_magnetic_mixed_anomaly
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (symmetries :
      framework.continuousOneFormSymmetry .electric ∧
        framework.continuousOneFormSymmetry .magnetic)
    (fieldEquation : framework.MagneticBackgroundFieldEquation)
    (noImprovement : framework.NoWellDefinedElectricCurrentImprovement)
    (criterion : framework.ElectricMagneticMixedAnomalyCriterion)
    {background : Background}
    (generic :
      framework.genericBackgroundFor background .magnetic) :
    framework.hasMixedAnomaly .electric .magnetic ∧
      ¬framework.canGaugeTogether .electric .magnetic := by
  apply framework.obstruction_and_generic_background_yield_mixed_anomaly
    symmetries
  · intro candidate candidateGeneric
    exact framework.generic_magnetic_background_obstructs_electric_conservation
      fieldEquation candidateGeneric
  · exact noImprovement
  · exact criterion
  · exact generic

/--
The unit Wilson loop is a genuine one-dimensional electric line whose
observable is the gauge holonomy `exp(i ∮ A)`.
-/
def IsUnitWilsonLoop
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (loop : Loop) : Prop :=
  framework.loopSupportDimension loop = 1 ∧
    framework.loopIsGenuine loop ∧
    framework.loopCharge loop = MaxwellLineCharge.unitElectric ∧
    framework.loopObservable loop =
      Complex.exp
        (Complex.I * (framework.gaugePotentialLineIntegral loop : Complex))

/--
The unit 't Hooft loop is a genuine one-dimensional magnetic line inserting
one flux quantum through a linking two-sphere.
-/
def IsUnitTHooftLoop
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (loop : Loop) : Prop :=
  framework.loopSupportDimension loop = 1 ∧
    framework.loopIsGenuine loop ∧
    framework.loopCharge loop = MaxwellLineCharge.unitMagnetic ∧
    framework.magneticFluxAround loop = 2 * Real.pi

theorem unit_wilson_loop_has_well_defined_shared_charge
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    {loop : Loop}
    (wilson : framework.IsUnitWilsonLoop loop) :
    (framework.lineChargeContext loop).ChargeWellDefinedAt loop () := by
  simpa [lineChargeModel, lineChargeContext,
    ChargeAssignmentContext.selectedModel, ChargeAssignmentContext.modelAt,
    ChargeAssignmentContext.ofFunction] using
    ChargeAssignmentContext.established_assignment_exposes_well_defined_charge
      (framework.lineChargeContext loop)
      (framework.genuine_line_establishes_charge_assignment
        ⟨wilson.1, wilson.2.1⟩)

theorem unit_tHooft_loop_has_well_defined_shared_charge
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    {loop : Loop}
    (tHooft : framework.IsUnitTHooftLoop loop) :
    (framework.lineChargeContext loop).ChargeWellDefinedAt loop () := by
  simpa [lineChargeModel, lineChargeContext,
    ChargeAssignmentContext.selectedModel, ChargeAssignmentContext.modelAt,
    ChargeAssignmentContext.ofFunction] using
    ChargeAssignmentContext.established_assignment_exposes_well_defined_charge
      (framework.lineChargeContext loop)
      (framework.genuine_line_establishes_charge_assignment
        ⟨tHooft.1, tHooft.2.1⟩)

def HasWilsonTHooftLoopRealizations
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background) :
    Prop :=
  framework.IsUnitWilsonLoop framework.wilsonLoop ∧
    framework.IsUnitTHooftLoop framework.tHooftLoop

/--
The electric and magnetic components of a line charge determine which
Maxwell one-form symmetry acts on the line.
-/
def ElectromagneticLineChargesDetermineOneFormCharges
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background) :
    Prop :=
  (∀ loop,
      framework.loopCharge loop = MaxwellLineCharge.unitElectric →
        framework.loopChargedUnder loop .electric) ∧
    (∀ loop,
      framework.loopCharge loop = MaxwellLineCharge.unitMagnetic →
        framework.loopChargedUnder loop .magnetic)

def HasMaxwellLoopOrderParameters
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background) :
    Prop :=
  framework.IsUnitWilsonLoop framework.wilsonLoop ∧
    framework.IsUnitTHooftLoop framework.tHooftLoop ∧
    (framework.lineChargeContext framework.wilsonLoop).OccupiesChargeSectorAt
      framework.wilsonLoop MaxwellLineCharge.unitElectric () ∧
    (framework.lineChargeContext framework.tHooftLoop).OccupiesChargeSectorAt
      framework.tHooftLoop MaxwellLineCharge.unitMagnetic () ∧
    framework.loopChargedUnder framework.wilsonLoop .electric ∧
    framework.loopChargedUnder framework.tHooftLoop .magnetic

theorem wilson_and_thooft_data_realize_maxwell_order_parameters
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (realizations : framework.HasWilsonTHooftLoopRealizations)
    (chargePrinciple :
      framework.ElectromagneticLineChargesDetermineOneFormCharges) :
    framework.HasMaxwellLoopOrderParameters := by
  rcases realizations with ⟨wilson, tHooft⟩
  have wilsonSector :
      (framework.lineChargeContext framework.wilsonLoop).OccupiesChargeSectorAt
        framework.wilsonLoop MaxwellLineCharge.unitElectric () := by
    have established :=
      framework.genuine_line_establishes_charge_assignment
        ⟨wilson.1, wilson.2.1⟩
    have assigned :=
      ChargeAssignmentContext.established_assignment_occupies_selected_charge_sector
        (framework.lineChargeContext framework.wilsonLoop)
        established
    simpa [lineChargeModel, lineChargeContext,
      ChargeAssignmentContext.selectedModel, ChargeAssignmentContext.modelAt,
      ChargeAssignmentContext.ofFunction, wilson.2.2.1] using assigned
  have tHooftSector :
      (framework.lineChargeContext framework.tHooftLoop).OccupiesChargeSectorAt
        framework.tHooftLoop MaxwellLineCharge.unitMagnetic () := by
    have established :=
      framework.genuine_line_establishes_charge_assignment
        ⟨tHooft.1, tHooft.2.1⟩
    have assigned :=
      ChargeAssignmentContext.established_assignment_occupies_selected_charge_sector
        (framework.lineChargeContext framework.tHooftLoop)
        established
    simpa [lineChargeModel, lineChargeContext,
      ChargeAssignmentContext.selectedModel, ChargeAssignmentContext.modelAt,
      ChargeAssignmentContext.ofFunction, tHooft.2.2.1] using assigned
  exact
    ⟨wilson, tHooft, wilsonSector, tHooftSector,
      chargePrinciple.1 framework.wilsonLoop wilson.2.2.1,
      chargePrinciple.2 framework.tHooftLoop tHooft.2.2.1⟩

def HasFourDimensionalCoulombLaw
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (loop : Loop) : Prop :=
  ∃ coefficient,
    coefficient ≠ 0 ∧
      (∀ separation,
        0 < separation →
          framework.staticPotential loop separation =
            coefficient / separation) ∧
      (∀ separation,
        0 < separation →
          framework.renormalizedLoopExpectation loop separation =
            Real.exp (-framework.staticPotential loop separation)) ∧
      framework.approachesAtLargeSeparation
        (framework.renormalizedLoopExpectation loop) 1

def HasCoulombLoopBehavior
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background) :
    Prop :=
  framework.HasFourDimensionalCoulombLaw framework.wilsonLoop ∧
    framework.HasFourDimensionalCoulombLaw framework.tHooftLoop

theorem four_dimensional_coulomb_law_has_nonzero_large_loop_limit
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    {loop : Loop}
    (law : framework.HasFourDimensionalCoulombLaw loop) :
    framework.approachesAtLargeSeparation
        (framework.renormalizedLoopExpectation loop) 1 ∧
      (1 : Real) ≠ 0 := by
  rcases law with ⟨_, _, _, _, largeLimit⟩
  exact ⟨largeLimit, one_ne_zero⟩

def CoulombLawSignalsOneFormBreaking
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background) :
    Prop :=
  ∀ loop sector,
    framework.loopIsGenuine loop →
      framework.loopChargedUnder loop sector →
        framework.HasFourDimensionalCoulombLaw loop →
          framework.spontaneouslyBroken sector

theorem maxwell_loop_order_parameters_and_coulomb_law_break_both_symmetries
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (orderParameters : framework.HasMaxwellLoopOrderParameters)
    (coulomb : framework.HasCoulombLoopBehavior)
    (breakingCriterion : framework.CoulombLawSignalsOneFormBreaking) :
    framework.spontaneouslyBroken .electric ∧
      framework.spontaneouslyBroken .magnetic :=
  ⟨breakingCriterion framework.wilsonLoop .electric
      orderParameters.1.2.1 orderParameters.2.2.2.2.1 coulomb.1,
    breakingCriterion framework.tHooftLoop .magnetic
      orderParameters.2.1.2.1 orderParameters.2.2.2.2.2 coulomb.2⟩

def IsMasslessPhoton
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (photon : Photon) : Prop :=
  framework.photonMass photon = 0

def HasPaperCurrentPhotonMatrixElement
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (current : TwoForm) (photon : Photon) : Prop :=
  ∀ μ ν,
    framework.currentPhotonMatrixElement current photon μ ν =
      ((framework.photonPolarizationComponent photon μ *
          framework.photonMomentumComponent photon ν -
        framework.photonPolarizationComponent photon ν *
          framework.photonMomentumComponent photon μ : Real) : Complex) *
        Complex.exp
          (Complex.I *
            (framework.photonMomentumPositionPairing photon : Complex))

def MaxwellCurrentsCreatePhoton
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background) :
    Prop :=
  framework.IsMasslessPhoton framework.photon ∧
    framework.HasPaperCurrentPhotonMatrixElement
        framework.electricCurrent framework.photon ∧
      framework.HasPaperCurrentPhotonMatrixElement
        framework.magneticCurrent framework.photon

theorem maxwell_current_matrix_elements_have_paper_tensor_structure
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (matrixElements : framework.MaxwellCurrentsCreatePhoton) :
    framework.IsMasslessPhoton framework.photon ∧
      framework.HasPaperCurrentPhotonMatrixElement
        framework.electricCurrent framework.photon ∧
      framework.HasPaperCurrentPhotonMatrixElement
        framework.magneticCurrent framework.photon :=
  matrixElements

/--
Paper-local state, phase, and spectrum semantics needed to compare the
Maxwell argument with the shared broken-symmetry spectrum framework.
-/
structure GoldstoneSemantics
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (Vacuum : Type z) (Phase : Type u) (Spectrum : Type v) where
  selectedVacuum : Vacuum
  transformedVacuum : OneFormSector → Vacuum
  coulombPhase : Phase
  physicalPhotonSpectrum : Spectrum
  exactOneFormLaw : OneFormSector → Prop
  stateInPhase : Vacuum → Phase → Prop
  sectorActsOnVacuum : OneFormSector → Vacuum → Vacuum → Prop
  photonInSpectrum : Photon → Spectrum → Prop

namespace GoldstoneSemantics

variable
  {Vacuum : Type z} {Phase : Type u} {Spectrum : Type v}

def toBreakingContext
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (semantics : GoldstoneSemantics framework Vacuum Phase Spectrum) :
    BreakingContext OneFormSector Vacuum Phase Photon where
  continuousSymmetry := framework.continuousOneFormSymmetry
  exactLawSymmetry := semantics.exactOneFormLaw
  stateInPhase := semantics.stateInPhase
  symmetryActs := semantics.sectorActsOnVacuum
  gaplessMode := fun sector phase photon =>
    phase = semantics.coulombPhase ∧
      framework.IsMasslessPhoton photon ∧
        framework.photonIsGoldstoneOf photon sector

def toBrokenSymmetrySpectrumContext
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (semantics : GoldstoneSemantics framework Vacuum Phase Spectrum)
    (sector : OneFormSector) :
    BrokenSymmetrySpectrumContext
      OneFormSector Vacuum Phase Photon Spectrum where
  selectedSymmetry := sector
  selectedPhase := semantics.coulombPhase
  selectedSpectrum := semantics.physicalPhotonSpectrum
  breakingContext := semantics.toBreakingContext framework
  modeInSpectrum := semantics.photonInSpectrum

def brokenSymmetrySpectrumModelAt
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (semantics : GoldstoneSemantics framework Vacuum Phase Spectrum)
    (sector : OneFormSector) :
    BrokenSymmetrySpectrumCalculationModel
      OneFormSector Vacuum Phase Photon Spectrum :=
  (semantics.toBrokenSymmetrySpectrumContext framework sector).selectedModel

theorem broken_symmetry_spectrum_model_retains_paper_selected_data
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (semantics : GoldstoneSemantics framework Vacuum Phase Spectrum)
    (sector : OneFormSector) :
    (semantics.toBrokenSymmetrySpectrumContext framework sector)
      |>.SelectedBrokenSymmetrySpectrumDataAt
        (semantics.brokenSymmetrySpectrumModelAt framework sector) :=
  rfl

def selectedCurrentForSector
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (_semantics : GoldstoneSemantics framework Vacuum Phase Spectrum) :
    OneFormSector → TwoForm
  | .electric => framework.electricCurrent
  | .magnetic => framework.magneticCurrent

def toBrokenSymmetrySpectrumInterpretation
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (semantics : GoldstoneSemantics framework Vacuum Phase Spectrum)
    (sector : OneFormSector) :
    BrokenSymmetrySpectrumInterpretation
      TwoForm Spectrum OneFormSector Vacuum Phase Photon Spectrum where
  theoryUsesBrokenSymmetrySpectrumModel := fun current calculation =>
    current =
        semantics.selectedCurrentForSector
          framework sector ∧
      calculation =
          semantics.brokenSymmetrySpectrumModelAt
            framework sector
  brokenSymmetrySpectrumModelRepresentsWorld := fun calculation spectrum =>
    spectrum = semantics.physicalPhotonSpectrum ∧
      calculation =
          semantics.brokenSymmetrySpectrumModelAt
            framework sector
  theoryClaim := fun _ calculation claim =>
    semantics.toBrokenSymmetrySpectrumContext framework sector
      |>.BrokenSymmetrySpectrumClaimHoldsAt calculation claim
  physicalClaim := fun _ calculation claim =>
    semantics.toBrokenSymmetrySpectrumContext framework sector
      |>.BrokenSymmetrySpectrumClaimHoldsAt calculation claim

/--
The loop-order-parameter diagnosis and the foundation definition must refer
to the same broken phase. This bridge is explicit rather than encoded as a
proof field.
-/
def PaperBreakingMatchesFoundation
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (semantics : GoldstoneSemantics framework Vacuum Phase Spectrum) : Prop :=
  ∀ sector,
    framework.spontaneouslyBroken sector ↔
      (semantics.toBreakingContext framework).SpontaneouslyBrokenIn
        sector semantics.coulombPhase

def SelectedPhotonInPhysicalSpectrum
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (semantics : GoldstoneSemantics framework Vacuum Phase Spectrum) : Prop :=
  semantics.photonInSpectrum
    framework.photon semantics.physicalPhotonSpectrum

end GoldstoneSemantics

def BrokenOneFormCurrentMakesPhotonGoldstone
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background) :
    Prop :=
  ∀ current sector,
    framework.IsMasslessPhoton framework.photon →
      framework.spontaneouslyBroken sector →
        framework.currentGeneratesSector current sector →
          framework.HasPaperCurrentPhotonMatrixElement
            current framework.photon →
            framework.photonIsGoldstoneOf framework.photon sector

theorem broken_maxwell_symmetries_and_current_matrix_elements_make_photon_goldstone
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (assignments : framework.HasElectricMagneticCurrentAssignments)
    (broken :
      framework.spontaneouslyBroken .electric ∧
        framework.spontaneouslyBroken .magnetic)
    (currentMatrixElements : framework.MaxwellCurrentsCreatePhoton)
    (goldstonePrinciple :
      framework.BrokenOneFormCurrentMakesPhotonGoldstone) :
    framework.IsMasslessPhoton framework.photon ∧
      framework.spontaneouslyBroken .electric ∧
      framework.spontaneouslyBroken .magnetic ∧
      framework.photonIsGoldstoneOf framework.photon .electric ∧
      framework.photonIsGoldstoneOf framework.photon .magnetic :=
  ⟨currentMatrixElements.1, broken.1, broken.2,
    goldstonePrinciple framework.electricCurrent .electric
      currentMatrixElements.1 broken.1 assignments.1
        currentMatrixElements.2.1,
    goldstonePrinciple framework.magneticCurrent .magnetic
      currentMatrixElements.1 broken.2 assignments.2
        currentMatrixElements.2.2⟩

/-- The Maxwell current and Goldstone calculation selected for explanation. -/
def maxwellGoldstoneDerivationObtains
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background) :
    Unit → Prop :=
  fun _ =>
    framework.MaxwellCurrentsCreatePhoton ∧
      framework.BrokenOneFormCurrentMakesPhotonGoldstone

theorem current_matrix_elements_realize_shared_goldstone_bridge
    {Vacuum : Type z} {Phase : Type u} {Spectrum : Type v}
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (semantics : GoldstoneSemantics framework Vacuum Phase Spectrum)
    (breakingRealization :
      semantics.PaperBreakingMatchesFoundation framework)
    (assignments : framework.HasElectricMagneticCurrentAssignments)
    (currentMatrixElements : framework.MaxwellCurrentsCreatePhoton)
    (goldstonePrinciple :
      framework.BrokenOneFormCurrentMakesPhotonGoldstone)
    (photonInSpectrum :
      semantics.SelectedPhotonInPhysicalSpectrum framework)
    (sector : OneFormSector) :
    (semantics.brokenSymmetrySpectrumModelAt framework sector)
      |>.GoldstoneSpectrumBridgeAt := by
  intro foundationBreaking
  have paperBreaking :=
    (breakingRealization sector).mpr foundationBreaking
  cases sector with
  | electric =>
      refine ⟨framework.photon, ?_, photonInSpectrum⟩
      exact
        ⟨rfl, currentMatrixElements.1,
          goldstonePrinciple framework.electricCurrent .electric
            currentMatrixElements.1 paperBreaking assignments.1
              currentMatrixElements.2.1⟩
  | magnetic =>
      refine ⟨framework.photon, ?_, photonInSpectrum⟩
      exact
        ⟨rfl, currentMatrixElements.1,
          goldstonePrinciple framework.magneticCurrent .magnetic
            currentMatrixElements.1 paperBreaking assignments.2
              currentMatrixElements.2.2⟩

theorem pure_maxwell_photon_is_goldstone_of_both_one_form_symmetries
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (assignments : framework.HasElectricMagneticCurrentAssignments)
    (orderParameters : framework.HasMaxwellLoopOrderParameters)
    (coulomb : framework.HasCoulombLoopBehavior)
    (breakingCriterion : framework.CoulombLawSignalsOneFormBreaking)
    (currentMatrixElements : framework.MaxwellCurrentsCreatePhoton)
    (goldstonePrinciple :
      framework.BrokenOneFormCurrentMakesPhotonGoldstone) :
    framework.IsMasslessPhoton framework.photon ∧
      framework.spontaneouslyBroken .electric ∧
      framework.spontaneouslyBroken .magnetic ∧
      framework.photonIsGoldstoneOf framework.photon .electric ∧
      framework.photonIsGoldstoneOf framework.photon .magnetic := by
  have broken :=
    framework.maxwell_loop_order_parameters_and_coulomb_law_break_both_symmetries
      orderParameters coulomb breakingCriterion
  exact framework
    |>.broken_maxwell_symmetries_and_current_matrix_elements_make_photon_goldstone
      assignments broken currentMatrixElements goldstonePrinciple

theorem pure_maxwell_loop_inputs_realize_shared_goldstone_setup
    {Vacuum : Type z} {Phase : Type u} {Spectrum : Type v}
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (semantics : GoldstoneSemantics framework Vacuum Phase Spectrum)
    (breakingRealization :
      semantics.PaperBreakingMatchesFoundation framework)
    (orderParameters : framework.HasMaxwellLoopOrderParameters)
    (coulomb : framework.HasCoulombLoopBehavior)
    (breakingCriterion : framework.CoulombLawSignalsOneFormBreaking)
    (sector : OneFormSector) :
    (semantics.toBrokenSymmetrySpectrumContext framework sector)
      |>.GoldstoneSpectrumSetupAt
        (semantics.brokenSymmetrySpectrumModelAt framework sector) := by
  refine
    ⟨semantics.broken_symmetry_spectrum_model_retains_paper_selected_data
        framework sector, ?_⟩
  apply (breakingRealization sector).mp
  cases sector with
  | electric =>
      exact
        breakingCriterion framework.wilsonLoop .electric
          orderParameters.1.2.1 orderParameters.2.2.2.2.1 coulomb.1
  | magnetic =>
      exact
        breakingCriterion framework.tHooftLoop .magnetic
          orderParameters.2.1.2.1 orderParameters.2.2.2.2.2 coulomb.2

theorem pure_maxwell_inputs_make_shared_goldstone_routes_applicable
    {Vacuum : Type z} {Phase : Type u} {Spectrum : Type v}
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (semantics : GoldstoneSemantics framework Vacuum Phase Spectrum)
    (breakingRealization :
      semantics.PaperBreakingMatchesFoundation framework)
    (photonInSpectrum :
      semantics.SelectedPhotonInPhysicalSpectrum framework)
    (assignments : framework.HasElectricMagneticCurrentAssignments)
    (orderParameters : framework.HasMaxwellLoopOrderParameters)
    (coulomb : framework.HasCoulombLoopBehavior)
    (breakingCriterion : framework.CoulombLawSignalsOneFormBreaking)
    (currentMatrixElements : framework.MaxwellCurrentsCreatePhoton)
    (goldstonePrinciple :
      framework.BrokenOneFormCurrentMakesPhotonGoldstone) :
    ((semantics.toBrokenSymmetrySpectrumContext framework .electric)
        |>.GoldstoneSpectrumRouteApplicableAt
          (semantics.brokenSymmetrySpectrumModelAt
            framework .electric)) ∧
      ((semantics.toBrokenSymmetrySpectrumContext framework .magnetic)
        |>.GoldstoneSpectrumRouteApplicableAt
          (semantics.brokenSymmetrySpectrumModelAt
            framework .magnetic)) := by
  have paperResult :=
    framework.pure_maxwell_photon_is_goldstone_of_both_one_form_symmetries
      assignments orderParameters coulomb breakingCriterion
        currentMatrixElements goldstonePrinciple
  have electricBroken :=
    (breakingRealization .electric).mp paperResult.2.1
  have magneticBroken :=
    (breakingRealization .magnetic).mp paperResult.2.2.1
  exact
    ⟨(semantics.toBrokenSymmetrySpectrumContext framework .electric)
        |>.broken_phase_and_spectral_bridge_make_route_applicable
          (semantics
            |>.broken_symmetry_spectrum_model_retains_paper_selected_data
              framework .electric)
          electricBroken
          (current_matrix_elements_realize_shared_goldstone_bridge
            framework semantics breakingRealization assignments
              currentMatrixElements goldstonePrinciple photonInSpectrum
                .electric),
      (semantics.toBrokenSymmetrySpectrumContext framework .magnetic)
        |>.broken_phase_and_spectral_bridge_make_route_applicable
          (semantics
            |>.broken_symmetry_spectrum_model_retains_paper_selected_data
              framework .magnetic)
          magneticBroken
          (current_matrix_elements_realize_shared_goldstone_bridge
            framework semantics breakingRealization assignments
              currentMatrixElements goldstonePrinciple photonInSpectrum
                .magnetic)⟩

/--
Version 1, section 5 and equation (5.1): the broken electric or magnetic
one-form sector and its current-photon matrix element structurally explain the
massless photon in the selected physical photon spectrum. Loop-law phase
classification, mixed anomalies, compactification, and matter-induced
explicit breaking remain paper-local.
-/
theorem
    pure_maxwell_inputs_realize_structural_goldstone_spectrum_explanation
    {Vacuum : Type z} {Phase : Type u} {Spectrum : Type v}
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (semantics : GoldstoneSemantics framework Vacuum Phase Spectrum)
    (breakingRealization :
      semantics.PaperBreakingMatchesFoundation framework)
    (photonInSpectrum :
      semantics.SelectedPhotonInPhysicalSpectrum framework)
    (assignments : framework.HasElectricMagneticCurrentAssignments)
    (orderParameters : framework.HasMaxwellLoopOrderParameters)
    (coulomb : framework.HasCoulombLoopBehavior)
    (breakingCriterion : framework.CoulombLawSignalsOneFormBreaking)
    (currentMatrixElements : framework.MaxwellCurrentsCreatePhoton)
    (goldstonePrinciple :
      framework.BrokenOneFormCurrentMakesPhotonGoldstone)
    (sector : OneFormSector) :
    (semantics.toBrokenSymmetrySpectrumContext framework sector)
      |>.DirectStructuralGoldstoneSpectrumExplanationAt
        (semantics.brokenSymmetrySpectrumModelAt framework sector) := by
  have routes :=
    framework.pure_maxwell_inputs_make_shared_goldstone_routes_applicable
      semantics breakingRealization photonInSpectrum assignments
        orderParameters coulomb breakingCriterion currentMatrixElements
          goldstonePrinciple
  cases sector with
  | electric =>
      exact
        (semantics.toBrokenSymmetrySpectrumContext framework .electric)
          |>.applicable_goldstone_route_realizes_structural_goldstone_spectrum_explanation
            routes.1
  | magnetic =>
      exact
        (semantics.toBrokenSymmetrySpectrumContext framework .magnetic)
          |>.applicable_goldstone_route_realizes_structural_goldstone_spectrum_explanation
            routes.2

/--
The same section-5 route with its higher-form-current matrix-element
derivation retained as source provenance for the selected sector.
-/
theorem
    pure_maxwell_inputs_realize_source_structural_goldstone_spectrum_explanation
    {Vacuum : Type z} {Phase : Type u} {Spectrum : Type v}
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (semantics : GoldstoneSemantics framework Vacuum Phase Spectrum)
    (breakingRealization :
      semantics.PaperBreakingMatchesFoundation framework)
    (photonInSpectrum :
      semantics.SelectedPhotonInPhysicalSpectrum framework)
    (assignments : framework.HasElectricMagneticCurrentAssignments)
    (orderParameters : framework.HasMaxwellLoopOrderParameters)
    (coulomb : framework.HasCoulombLoopBehavior)
    (breakingCriterion : framework.CoulombLawSignalsOneFormBreaking)
    (currentMatrixElements : framework.MaxwellCurrentsCreatePhoton)
    (goldstonePrinciple :
      framework.BrokenOneFormCurrentMakesPhotonGoldstone)
    (sector : OneFormSector) :
    (semantics.toBrokenSymmetrySpectrumContext framework sector)
      |>.DirectSourceStructuralGoldstoneSpectrumExplanationAt
        (semantics.brokenSymmetrySpectrumModelAt framework sector)
        () framework.maxwellGoldstoneDerivationObtains := by
  have routes :=
    framework.pure_maxwell_inputs_make_shared_goldstone_routes_applicable
      semantics breakingRealization photonInSpectrum assignments
        orderParameters coulomb breakingCriterion currentMatrixElements
          goldstonePrinciple
  cases sector with
  | electric =>
      exact
        (semantics.toBrokenSymmetrySpectrumContext framework .electric)
          |>.source_derivation_and_applicable_route_realize_source_structural_goldstone_spectrum_explanation
            () framework.maxwellGoldstoneDerivationObtains
            ⟨currentMatrixElements, goldstonePrinciple⟩ routes.1
  | magnetic =>
      exact
        (semantics.toBrokenSymmetrySpectrumContext framework .magnetic)
          |>.source_derivation_and_applicable_route_realize_source_structural_goldstone_spectrum_explanation
            () framework.maxwellGoldstoneDerivationObtains
            ⟨currentMatrixElements, goldstonePrinciple⟩ routes.2

theorem pure_maxwell_photon_realizes_shared_goldstone_spectra
    {Vacuum : Type z} {Phase : Type u} {Spectrum : Type v}
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (semantics : GoldstoneSemantics framework Vacuum Phase Spectrum)
    (breakingRealization :
      semantics.PaperBreakingMatchesFoundation framework)
    (photonInSpectrum :
      semantics.SelectedPhotonInPhysicalSpectrum framework)
    (assignments : framework.HasElectricMagneticCurrentAssignments)
    (orderParameters : framework.HasMaxwellLoopOrderParameters)
    (coulomb : framework.HasCoulombLoopBehavior)
    (breakingCriterion : framework.CoulombLawSignalsOneFormBreaking)
    (currentMatrixElements : framework.MaxwellCurrentsCreatePhoton)
    (goldstonePrinciple :
      framework.BrokenOneFormCurrentMakesPhotonGoldstone) :
    ((semantics.toBrokenSymmetrySpectrumContext framework .electric)
        |>.EstablishedGoldstoneSpectrumAt
          (semantics.brokenSymmetrySpectrumModelAt
            framework .electric)) ∧
      ((semantics.toBrokenSymmetrySpectrumContext framework .magnetic)
        |>.EstablishedGoldstoneSpectrumAt
          (semantics.brokenSymmetrySpectrumModelAt
            framework .magnetic)) := by
  have electricSetup :=
    framework.pure_maxwell_loop_inputs_realize_shared_goldstone_setup
      semantics breakingRealization orderParameters coulomb breakingCriterion
        .electric
  have magneticSetup :=
    framework.pure_maxwell_loop_inputs_realize_shared_goldstone_setup
      semantics breakingRealization orderParameters coulomb breakingCriterion
        .magnetic
  have electricMode :=
    current_matrix_elements_realize_shared_goldstone_bridge
      framework semantics breakingRealization assignments currentMatrixElements
        goldstonePrinciple photonInSpectrum .electric electricSetup.2
  have magneticMode :=
    current_matrix_elements_realize_shared_goldstone_bridge
      framework semantics breakingRealization assignments currentMatrixElements
        goldstonePrinciple photonInSpectrum .magnetic magneticSetup.2
  rcases electricSetup.2 with
    ⟨electricContinuous, electricExact, electricState, electricTransformed,
      electricStateInPhase, electricTransformedInPhase, electricActs,
      electricDistinct⟩
  rcases electricMode with
    ⟨electricPhoton, electricGapless, electricInSpectrum⟩
  rcases magneticSetup.2 with
    ⟨magneticContinuous, magneticExact, magneticState, magneticTransformed,
      magneticStateInPhase, magneticTransformedInPhase, magneticActs,
      magneticDistinct⟩
  rcases magneticMode with
    ⟨magneticPhoton, magneticGapless, magneticInSpectrum⟩
  exact
    ⟨⟨electricSetup.1,
        ⟨electricContinuous, electricExact, electricState,
          electricTransformed, electricPhoton, electricStateInPhase,
          electricTransformedInPhase, electricActs, electricDistinct,
          electricGapless, electricInSpectrum⟩⟩,
      ⟨magneticSetup.1,
        ⟨magneticContinuous, magneticExact, magneticState,
          magneticTransformed, magneticPhoton, magneticStateInPhase,
          magneticTransformedInPhase, magneticActs, magneticDistinct,
          magneticGapless, magneticInSpectrum⟩⟩⟩

/-- Section 5 and equation (5.1): each broken Maxwell one-form sector exhibits
distinct vacuum representatives and the concrete massless photon in the
physical photon spectrum. -/
theorem pure_maxwell_photon_spectra_exhibit_nonvacuous_broken_phases_and_modes
    {Vacuum : Type z} {Phase : Type u} {Spectrum : Type v}
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (semantics : GoldstoneSemantics framework Vacuum Phase Spectrum)
    (breakingRealization :
      semantics.PaperBreakingMatchesFoundation framework)
    (photonInSpectrum :
      semantics.SelectedPhotonInPhysicalSpectrum framework)
    (assignments : framework.HasElectricMagneticCurrentAssignments)
    (orderParameters : framework.HasMaxwellLoopOrderParameters)
    (coulomb : framework.HasCoulombLoopBehavior)
    (breakingCriterion : framework.CoulombLawSignalsOneFormBreaking)
    (currentMatrixElements : framework.MaxwellCurrentsCreatePhoton)
    (goldstonePrinciple :
      framework.BrokenOneFormCurrentMakesPhotonGoldstone) :
    ((semantics.brokenSymmetrySpectrumModelAt framework .electric)
      |>.NonvacuousBrokenSymmetrySpectrumAt) ∧
      ((semantics.brokenSymmetrySpectrumModelAt framework .magnetic)
        |>.NonvacuousBrokenSymmetrySpectrumAt) := by
  have established :=
    framework.pure_maxwell_photon_realizes_shared_goldstone_spectra
      semantics breakingRealization photonInSpectrum assignments
        orderParameters coulomb breakingCriterion currentMatrixElements
          goldstonePrinciple
  exact
    ⟨(semantics.toBrokenSymmetrySpectrumContext framework .electric)
        |>.established_goldstone_spectrum_exhibits_nonvacuous_broken_phase_and_mode
          established.1,
      (semantics.toBrokenSymmetrySpectrumContext framework .magnetic)
        |>.established_goldstone_spectrum_exhibits_nonvacuous_broken_phase_and_mode
          established.2⟩

theorem pure_maxwell_photon_realizes_every_shared_goldstone_spectrum_claim
    {Vacuum : Type z} {Phase : Type u} {Spectrum : Type v}
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (semantics : GoldstoneSemantics framework Vacuum Phase Spectrum)
    (breakingRealization :
      semantics.PaperBreakingMatchesFoundation framework)
    (photonInSpectrum :
      semantics.SelectedPhotonInPhysicalSpectrum framework)
    (assignments : framework.HasElectricMagneticCurrentAssignments)
    (orderParameters : framework.HasMaxwellLoopOrderParameters)
    (coulomb : framework.HasCoulombLoopBehavior)
    (breakingCriterion : framework.CoulombLawSignalsOneFormBreaking)
    (currentMatrixElements : framework.MaxwellCurrentsCreatePhoton)
    (goldstonePrinciple :
      framework.BrokenOneFormCurrentMakesPhotonGoldstone) :
    (∀ claim,
      (semantics.toBrokenSymmetrySpectrumContext framework .electric)
        |>.BrokenSymmetrySpectrumClaimHoldsAt
          (semantics.brokenSymmetrySpectrumModelAt
            framework .electric)
          claim) ∧
      (∀ claim,
        (semantics.toBrokenSymmetrySpectrumContext framework .magnetic)
          |>.BrokenSymmetrySpectrumClaimHoldsAt
            (semantics.brokenSymmetrySpectrumModelAt
              framework .magnetic)
            claim) := by
  have established :=
    framework.pure_maxwell_photon_realizes_shared_goldstone_spectra
      semantics breakingRealization photonInSpectrum assignments
        orderParameters coulomb breakingCriterion currentMatrixElements
          goldstonePrinciple
  exact
    ⟨(semantics.toBrokenSymmetrySpectrumContext framework .electric)
        |>.established_goldstone_spectrum_realizes_every_shared_claim
          established.1,
      (semantics.toBrokenSymmetrySpectrumContext framework .magnetic)
        |>.established_goldstone_spectrum_realizes_every_shared_claim
          established.2⟩

/--
Ground one exactly selected, loop-diagnosed broken Maxwell-sector spectrum
model without assuming a current assignment, photon membership, or Goldstone
route.
-/
theorem pure_maxwell_spectrum_model_inputs_establish_theory_model_grounding
    {Vacuum : Type z} {Phase : Type u} {Spectrum : Type v}
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (semantics : GoldstoneSemantics framework Vacuum Phase Spectrum)
    (breakingRealization :
      semantics.PaperBreakingMatchesFoundation framework)
    (orderParameters : framework.HasMaxwellLoopOrderParameters)
    (coulomb : framework.HasCoulombLoopBehavior)
    (breakingCriterion : framework.CoulombLawSignalsOneFormBreaking)
    (sector : OneFormSector) :
    (semantics.toBrokenSymmetrySpectrumContext framework sector)
      |>.TheoryModelGroundingAt
        (semantics.toBrokenSymmetrySpectrumInterpretation framework sector)
        (semantics.selectedCurrentForSector framework sector)
        semantics.physicalPhotonSpectrum
        (semantics.brokenSymmetrySpectrumModelAt framework sector) := by
  apply
    (semantics.toBrokenSymmetrySpectrumContext framework sector)
      |>.theory_model_inputs_establish_grounding
        (semantics.toBrokenSymmetrySpectrumInterpretation framework sector)
  · exact
      framework.pure_maxwell_loop_inputs_realize_shared_goldstone_setup
        semantics breakingRealization orderParameters coulomb breakingCriterion
          sector
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro _claim modelConclusion
    exact modelConclusion
  · intro _claim modelConclusion
    exact modelConclusion

theorem pure_maxwell_photon_establishes_theory_model_grounded_goldstone_spectra
    {Vacuum : Type z} {Phase : Type u} {Spectrum : Type v}
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (semantics : GoldstoneSemantics framework Vacuum Phase Spectrum)
    (breakingRealization :
      semantics.PaperBreakingMatchesFoundation framework)
    (photonInSpectrum :
      semantics.SelectedPhotonInPhysicalSpectrum framework)
    (assignments : framework.HasElectricMagneticCurrentAssignments)
    (orderParameters : framework.HasMaxwellLoopOrderParameters)
    (coulomb : framework.HasCoulombLoopBehavior)
    (breakingCriterion : framework.CoulombLawSignalsOneFormBreaking)
    (currentMatrixElements : framework.MaxwellCurrentsCreatePhoton)
    (goldstonePrinciple :
      framework.BrokenOneFormCurrentMakesPhotonGoldstone) :
    ((semantics.toBrokenSymmetrySpectrumContext framework .electric)
        |>.TheoryModelGroundedGoldstoneSpectrumAt
          (semantics.toBrokenSymmetrySpectrumInterpretation framework .electric)
          (semantics.selectedCurrentForSector framework .electric)
          semantics.physicalPhotonSpectrum
          (semantics.brokenSymmetrySpectrumModelAt
            framework .electric)) ∧
      ((semantics.toBrokenSymmetrySpectrumContext framework .magnetic)
        |>.TheoryModelGroundedGoldstoneSpectrumAt
          (semantics.toBrokenSymmetrySpectrumInterpretation framework .magnetic)
          (semantics.selectedCurrentForSector framework .magnetic)
          semantics.physicalPhotonSpectrum
          (semantics.brokenSymmetrySpectrumModelAt
            framework .magnetic)) := by
  have established :=
    framework.pure_maxwell_photon_realizes_shared_goldstone_spectra
      semantics breakingRealization photonInSpectrum assignments
        orderParameters coulomb breakingCriterion currentMatrixElements
          goldstonePrinciple
  constructor
  · exact
      (semantics.toBrokenSymmetrySpectrumContext framework .electric)
        |>.established_spectrum_and_grounding_establish_grounded_spectrum
          (semantics.toBrokenSymmetrySpectrumInterpretation framework .electric)
          established.1
          (framework
            |>.pure_maxwell_spectrum_model_inputs_establish_theory_model_grounding
              semantics breakingRealization orderParameters coulomb
                breakingCriterion .electric)
  · exact
      (semantics.toBrokenSymmetrySpectrumContext framework .magnetic)
        |>.established_spectrum_and_grounding_establish_grounded_spectrum
          (semantics.toBrokenSymmetrySpectrumInterpretation framework .magnetic)
          established.2
          (framework
            |>.pure_maxwell_spectrum_model_inputs_establish_theory_model_grounding
              semantics breakingRealization orderParameters coulomb
                breakingCriterion .magnetic)

theorem grounded_pure_maxwell_photon_transfers_every_shared_goldstone_spectrum_claim
    {Vacuum : Type z} {Phase : Type u} {Spectrum : Type v}
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (semantics : GoldstoneSemantics framework Vacuum Phase Spectrum)
    (breakingRealization :
      semantics.PaperBreakingMatchesFoundation framework)
    (photonInSpectrum :
      semantics.SelectedPhotonInPhysicalSpectrum framework)
    (assignments : framework.HasElectricMagneticCurrentAssignments)
    (orderParameters : framework.HasMaxwellLoopOrderParameters)
    (coulomb : framework.HasCoulombLoopBehavior)
    (breakingCriterion : framework.CoulombLawSignalsOneFormBreaking)
    (currentMatrixElements : framework.MaxwellCurrentsCreatePhoton)
    (goldstonePrinciple :
      framework.BrokenOneFormCurrentMakesPhotonGoldstone) :
    (∀ claim,
      ((semantics.toBrokenSymmetrySpectrumContext framework .electric)
        |>.toTheoryModelContext
          (semantics.toBrokenSymmetrySpectrumInterpretation framework .electric)
        |>.theoryEntails
          (brokenSymmetrySpectrumTheoryAt
            (semantics.selectedCurrentForSector framework .electric)
            (semantics.brokenSymmetrySpectrumModelAt
              framework .electric))
          claim ()) ∧
        ((semantics.toBrokenSymmetrySpectrumContext framework .electric)
          |>.toTheoryModelContext
            (semantics.toBrokenSymmetrySpectrumInterpretation framework .electric)
          |>.trueIn
            (brokenSymmetrySpectrumWorldAt
              semantics.physicalPhotonSpectrum
              (semantics.brokenSymmetrySpectrumModelAt
                framework .electric))
            claim ())) ∧
      (∀ claim,
        ((semantics.toBrokenSymmetrySpectrumContext framework .magnetic)
          |>.toTheoryModelContext
            (semantics.toBrokenSymmetrySpectrumInterpretation framework .magnetic)
          |>.theoryEntails
            (brokenSymmetrySpectrumTheoryAt
              (semantics.selectedCurrentForSector framework .magnetic)
              (semantics.brokenSymmetrySpectrumModelAt
                framework .magnetic))
            claim ()) ∧
          ((semantics.toBrokenSymmetrySpectrumContext framework .magnetic)
            |>.toTheoryModelContext
              (semantics.toBrokenSymmetrySpectrumInterpretation framework .magnetic)
            |>.trueIn
              (brokenSymmetrySpectrumWorldAt
                semantics.physicalPhotonSpectrum
                (semantics.brokenSymmetrySpectrumModelAt
                  framework .magnetic))
              claim ())) :=
  let grounded :=
    framework.pure_maxwell_photon_establishes_theory_model_grounded_goldstone_spectra
      semantics breakingRealization photonInSpectrum assignments
        orderParameters coulomb breakingCriterion currentMatrixElements
          goldstonePrinciple
  ⟨(semantics.toBrokenSymmetrySpectrumContext framework .electric)
      |>.grounded_goldstone_spectrum_transfers_all_claims grounded.1,
    (semantics.toBrokenSymmetrySpectrumContext framework .magnetic)
      |>.grounded_goldstone_spectrum_transfers_all_claims grounded.2⟩

end MaxwellFramework

/--
Paper-local data for the generalized Coleman-Mermin-Wagner argument in
section 5.1. The selected symmetry, charged order parameter, spacetime and
form dimensions, infrared potential, loop expectation, and a logically
independent other-order parameter remain explicit.
-/
structure InfraredHigherFormFramework
    (Symmetry : Type u) (OrderParameter : Type v) where
  selectedSymmetry : Symmetry
  selectedOrderParameter : OrderParameter
  spacetimeDimension : Nat
  formDegree : Nat
  continuousSymmetry : Symmetry → Prop
  discreteSymmetry : Symmetry → Prop
  chargedUnder : OrderParameter → Symmetry → Prop
  infraredPotential : Real → Real
  renormalizedExpectation : Real → Real
  spontaneouslyBroken : Symmetry → Prop
  otherOrderValue : Real

namespace InfraredHigherFormFramework

variable {Symmetry : Type u} {OrderParameter : Type v}

/-- A continuous q-form symmetry is below its breaking threshold when d-q < 3. -/
def HasContinuousLowDimensionalScopeAt
    (framework : InfraredHigherFormFramework Symmetry OrderParameter) : Prop :=
  framework.formDegree < framework.spacetimeDimension ∧
    framework.continuousSymmetry framework.selectedSymmetry ∧
      framework.spacetimeDimension - framework.formDegree < 3

/-- A discrete q-form symmetry is below its breaking threshold when d-q < 2. -/
def HasDiscreteLowDimensionalScopeAt
    (framework : InfraredHigherFormFramework Symmetry OrderParameter) : Prop :=
  framework.formDegree < framework.spacetimeDimension ∧
    framework.discreteSymmetry framework.selectedSymmetry ∧
      framework.spacetimeDimension - framework.formDegree < 2

/-- The two source-stated dimension branches that forbid spontaneous breaking. -/
def HasLowDimensionalNoOrderScopeAt
    (framework : InfraredHigherFormFramework Symmetry OrderParameter) : Prop :=
  framework.HasContinuousLowDimensionalScopeAt ∨
    framework.HasDiscreteLowDimensionalScopeAt

/-- The charged loop is a genuine order parameter for the selected symmetry. -/
def HasChargedOrderParameterAt
    (framework : InfraredHigherFormFramework Symmetry OrderParameter) : Prop :=
  framework.chargedUnder framework.selectedOrderParameter
    framework.selectedSymmetry

/-- The low-dimensional Coulomb potential diverges at large separation. -/
def InfraredPotentialDivergesAt
    (framework : InfraredHigherFormFramework Symmetry OrderParameter) : Prop :=
  Tendsto framework.infraredPotential atTop atTop

/-- The source relation between the potential and the renormalized loop value. -/
def HasCoulombExpectationLawAt
    (framework : InfraredHigherFormFramework Symmetry OrderParameter) : Prop :=
  ∀ separation, 0 < separation →
    framework.renormalizedExpectation separation =
      Real.exp (-framework.infraredPotential separation)

/-- The infrared limit suppresses the charged order-parameter expectation. -/
def ChargedOrderExpectationSuppressedAt
    (framework : InfraredHigherFormFramework Symmetry OrderParameter) : Prop :=
  Tendsto framework.renormalizedExpectation atTop (𝓝 0)

/--
The paper's physical bridge: within either low-dimensional scope, a charged
order parameter with vanishing large-distance expectation cannot witness
spontaneous breaking of the selected symmetry.
-/
def SuppressedChargedOrderImpliesUnbrokenAt
    (framework : InfraredHigherFormFramework Symmetry OrderParameter) : Prop :=
  framework.HasLowDimensionalNoOrderScopeAt →
    framework.HasChargedOrderParameterAt →
      framework.ChargedOrderExpectationSuppressedAt →
        ¬framework.spontaneouslyBroken framework.selectedSymmetry

/-- Divergence of V and the source's exp(-V) law force the loop expectation to zero. -/
theorem divergent_coulomb_potential_suppresses_charged_order_expectation
    (framework : InfraredHigherFormFramework Symmetry OrderParameter)
    (divergence : framework.InfraredPotentialDivergesAt)
    (law : framework.HasCoulombExpectationLawAt) :
    framework.ChargedOrderExpectationSuppressedAt := by
  have exponentialLimit :
      Tendsto (fun separation =>
        Real.exp (-framework.infraredPotential separation)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp divergence
  apply exponentialLimit.congr'
  filter_upwards [eventually_gt_atTop (0 : Real)] with separation positive
  exact (law separation positive).symm

/-- The generalized Coleman-Mermin-Wagner route to an unbroken higher-form symmetry. -/
theorem low_dimensional_infrared_route_forbids_spontaneous_breaking
    (framework : InfraredHigherFormFramework Symmetry OrderParameter)
    (scope : framework.HasLowDimensionalNoOrderScopeAt)
    (charged : framework.HasChargedOrderParameterAt)
    (divergence : framework.InfraredPotentialDivergesAt)
    (law : framework.HasCoulombExpectationLawAt)
    (criterion : framework.SuppressedChargedOrderImpliesUnbrokenAt) :
    framework.ChargedOrderExpectationSuppressedAt ∧
      ¬framework.spontaneouslyBroken framework.selectedSymmetry := by
  have suppressed :=
    framework
      |>.divergent_coulomb_potential_suppresses_charged_order_expectation
        divergence law
  exact ⟨suppressed, criterion scope charged suppressed⟩

/-! ## Shared infrared-order-suppression realization -/

/--
A typed source token for the higher-form dimension threshold, Coulomb
suppression calculation, and independent Ward/selection bridge. It remains
distinct from the shared unbroken-symmetry endpoint.
-/
inductive HigherFormInfraredDerivation where
  | dimensionCoulombPotentialAndWardSelection
deriving DecidableEq, Repr

/-- The exact paper-local premises retained by the higher-form token. -/
def higherFormInfraredDerivationObtains
    (framework : InfraredHigherFormFramework Symmetry OrderParameter) :
    HigherFormInfraredDerivation -> Prop
  | .dimensionCoulombPotentialAndWardSelection =>
      framework.HasLowDimensionalNoOrderScopeAt /\
        framework.HasChargedOrderParameterAt /\
          framework.InfraredPotentialDivergesAt /\
            framework.HasCoulombExpectationLawAt /\
              framework.SuppressedChargedOrderImpliesUnbrokenAt

/--
The higher-form context selects the paper-local symmetry system, its charged
loop, the large-separation limit, the renormalized expectation, and the
independent other-order readout. Form degree and Coulomb data stay local.
-/
def toInfraredOrderSuppressionContext
    (framework : InfraredHigherFormFramework Symmetry OrderParameter) :
    InfraredOrderSuppressionContext
      Unit (InfraredHigherFormFramework Symmetry OrderParameter)
        Symmetry OrderParameter Unit where
  selectedDescription := ()
  selectedSystem := framework
  selectedSymmetry := framework.selectedSymmetry
  selectedOrderParameter := framework.selectedOrderParameter
  selectedRegime := ()
  selectedLimitFilter := atTop
  selectedExpectation := framework.renormalizedExpectation
  selectedOtherOrderValue := framework.otherOrderValue
  validity :=
    { validAt := fun _ _ => framework.HasLowDimensionalNoOrderScopeAt }
  descriptionModelsSystemAt := fun _ system _ => system = framework
  symmetryPresentAt := fun symmetry system _ =>
    symmetry = system.selectedSymmetry /\
      system.HasLowDimensionalNoOrderScopeAt
  chargedUnderAt := fun orderParameter symmetry system _ =>
    orderParameter = system.selectedOrderParameter /\
      symmetry = system.selectedSymmetry /\
        system.chargedUnder orderParameter symmetry
  symmetryBrokenAt := fun symmetry system _ =>
    system.spontaneouslyBroken symmetry

def sharedInfraredModel
    (framework : InfraredHigherFormFramework Symmetry OrderParameter) :
    InfraredOrderSuppressionModel
      Unit (InfraredHigherFormFramework Symmetry OrderParameter)
        Symmetry OrderParameter Unit :=
  framework.toInfraredOrderSuppressionContext.selectedModel

theorem infrared_order_suppression_model_retains_higher_form_semantics
    (framework : InfraredHigherFormFramework Symmetry OrderParameter) :
    framework.toInfraredOrderSuppressionContext
      |>.SelectedInfraredOrderSuppressionSemanticsAt
        framework.sharedInfraredModel := by
  rfl

theorem higher_form_scope_and_charge_make_shared_infrared_setup
    (framework : InfraredHigherFormFramework Symmetry OrderParameter)
    (scope : framework.HasLowDimensionalNoOrderScopeAt)
    (charged : framework.HasChargedOrderParameterAt) :
    framework.sharedInfraredModel.SelectedInfraredSetupAt := by
  exact ⟨scope, rfl, ⟨rfl, scope⟩, ⟨rfl, rfl, charged⟩⟩

theorem coulomb_calculation_realizes_shared_expectation_suppression
    (framework : InfraredHigherFormFramework Symmetry OrderParameter)
    (divergence : framework.InfraredPotentialDivergesAt)
    (law : framework.HasCoulombExpectationLawAt) :
    framework.sharedInfraredModel.ExpectationSuppressedAt := by
  exact framework
    |>.divergent_coulomb_potential_suppresses_charged_order_expectation
      divergence law

theorem higher_form_criterion_realizes_shared_no_breaking_bridge
    (framework : InfraredHigherFormFramework Symmetry OrderParameter)
    (scope : framework.HasLowDimensionalNoOrderScopeAt)
    (charged : framework.HasChargedOrderParameterAt)
    (criterion : framework.SuppressedChargedOrderImpliesUnbrokenAt) :
    framework.sharedInfraredModel.SuppressedOrderImpliesUnbrokenAt := by
  intro _setup suppressed broken
  exact criterion scope charged suppressed broken

theorem higher_form_inputs_make_shared_infrared_route_applicable
    (framework : InfraredHigherFormFramework Symmetry OrderParameter)
    (scope : framework.HasLowDimensionalNoOrderScopeAt)
    (charged : framework.HasChargedOrderParameterAt)
    (divergence : framework.InfraredPotentialDivergesAt)
    (law : framework.HasCoulombExpectationLawAt)
    (criterion : framework.SuppressedChargedOrderImpliesUnbrokenAt) :
    framework.toInfraredOrderSuppressionContext
      |>.InfraredOrderSuppressionRouteApplicableAt
        framework.sharedInfraredModel := by
  exact
    InfraredOrderSuppressionContext.setup_suppression_and_bridge_make_infrared_route_applicable
      framework.toInfraredOrderSuppressionContext
      framework.sharedInfraredModel
      (framework.infrared_order_suppression_model_retains_higher_form_semantics)
      (framework.higher_form_scope_and_charge_make_shared_infrared_setup
        scope charged)
      (framework.coulomb_calculation_realizes_shared_expectation_suppression
        divergence law)
      (framework.higher_form_criterion_realizes_shared_no_breaking_bridge
        scope charged criterion)

/--
The dimension/Coulomb/Ward route realizes a source-sensitive structural
explanation of the shared infrared no-order phenomenon.
-/
theorem
    higher_form_source_inputs_realize_source_structural_infrared_order_suppression_explanation
    (framework : InfraredHigherFormFramework Symmetry OrderParameter)
    (scope : framework.HasLowDimensionalNoOrderScopeAt)
    (charged : framework.HasChargedOrderParameterAt)
    (divergence : framework.InfraredPotentialDivergesAt)
    (law : framework.HasCoulombExpectationLawAt)
    (criterion : framework.SuppressedChargedOrderImpliesUnbrokenAt) :
    framework.toInfraredOrderSuppressionContext
      |>.SourceStructuralInfraredOrderSuppressionExplanationAt
        framework.sharedInfraredModel
        .dimensionCoulombPotentialAndWardSelection
        (higherFormInfraredDerivationObtains framework) := by
  exact
    InfraredOrderSuppressionContext.source_derivation_and_applicable_infrared_route_realize_source_structural_infrared_order_suppression_explanation
        framework.toInfraredOrderSuppressionContext
        .dimensionCoulombPotentialAndWardSelection
        (higherFormInfraredDerivationObtains framework)
        ⟨scope, charged, divergence, law, criterion⟩
        (framework.higher_form_inputs_make_shared_infrared_route_applicable
          scope charged divergence law criterion)

theorem higher_form_route_establishes_shared_infrared_no_order
    (framework : InfraredHigherFormFramework Symmetry OrderParameter)
    (scope : framework.HasLowDimensionalNoOrderScopeAt)
    (charged : framework.HasChargedOrderParameterAt)
    (divergence : framework.InfraredPotentialDivergesAt)
    (law : framework.HasCoulombExpectationLawAt)
    (criterion : framework.SuppressedChargedOrderImpliesUnbrokenAt) :
    framework.toInfraredOrderSuppressionContext
      |>.EstablishedInfraredOrderSuppressionAt
        framework.sharedInfraredModel := by
  exact
    InfraredOrderSuppressionContext.applicable_infrared_route_establishes_unbroken_symmetry
      framework.toInfraredOrderSuppressionContext
      (framework.higher_form_inputs_make_shared_infrared_route_applicable
        scope charged divergence law criterion)

theorem higher_form_route_exhibits_nonvacuous_infrared_order_suppression
    (framework : InfraredHigherFormFramework Symmetry OrderParameter)
    (scope : framework.HasLowDimensionalNoOrderScopeAt)
    (charged : framework.HasChargedOrderParameterAt)
    (divergence : framework.InfraredPotentialDivergesAt)
    (law : framework.HasCoulombExpectationLawAt)
    (criterion : framework.SuppressedChargedOrderImpliesUnbrokenAt) :
    framework.sharedInfraredModel
      |>.NonvacuousInfraredOrderSuppressionAt :=
  framework.toInfraredOrderSuppressionContext
    |>.established_infrared_suppression_exhibits_nonvacuous_no_order
      (framework.higher_form_route_establishes_shared_infrared_no_order
        scope charged divergence law criterion)

/-- Paper-local interpretation of the shared route in the higher-form system. -/
def toInfraredOrderSuppressionInterpretation
    (framework : InfraredHigherFormFramework Symmetry OrderParameter) :
    InfraredOrderSuppressionInterpretation
      (InfraredHigherFormFramework Symmetry OrderParameter)
      (InfraredHigherFormFramework Symmetry OrderParameter)
      Unit (InfraredHigherFormFramework Symmetry OrderParameter)
        Symmetry OrderParameter Unit where
  theoryUsesInfraredModel := fun theory calculation =>
    theory = framework /\ calculation = framework.sharedInfraredModel
  infraredModelRepresentsWorld := fun calculation world =>
    calculation = framework.sharedInfraredModel /\ world = framework
  theoryClaim := fun theory calculation claim =>
    theory = framework /\
      framework.toInfraredOrderSuppressionContext.InfraredOrderSuppressionClaimHoldsAt
        calculation claim
  physicalClaim := fun world calculation claim =>
    world = framework /\
      framework.toInfraredOrderSuppressionContext.InfraredOrderSuppressionClaimHoldsAt
        calculation claim

theorem higher_form_infrared_model_inputs_establish_theory_model_grounding
    (framework : InfraredHigherFormFramework Symmetry OrderParameter) :
    framework.toInfraredOrderSuppressionContext
      |>.TheoryModelGroundingAt
        framework.toInfraredOrderSuppressionInterpretation
        framework framework framework.sharedInfraredModel := by
  apply
    InfraredOrderSuppressionContext.infrared_model_inputs_establish_theory_model_grounding
      framework.toInfraredOrderSuppressionContext
      framework.toInfraredOrderSuppressionInterpretation
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · intro claim holds
    exact ⟨rfl, holds⟩
  · intro claim holds
    exact ⟨rfl, holds⟩

theorem higher_form_route_establishes_grounded_shared_infrared_no_order
    (framework : InfraredHigherFormFramework Symmetry OrderParameter)
    (scope : framework.HasLowDimensionalNoOrderScopeAt)
    (charged : framework.HasChargedOrderParameterAt)
    (divergence : framework.InfraredPotentialDivergesAt)
    (law : framework.HasCoulombExpectationLawAt)
    (criterion : framework.SuppressedChargedOrderImpliesUnbrokenAt) :
    framework.toInfraredOrderSuppressionContext
      |>.TheoryModelGroundedInfraredOrderSuppressionAt
        framework.toInfraredOrderSuppressionInterpretation
        framework framework framework.sharedInfraredModel := by
  exact
    InfraredOrderSuppressionContext.established_infrared_suppression_and_grounding_establish_grounded_result
      framework.toInfraredOrderSuppressionContext
      framework.toInfraredOrderSuppressionInterpretation
      (framework.higher_form_route_establishes_shared_infrared_no_order
        scope charged divergence law criterion)
      (framework.higher_form_infrared_model_inputs_establish_theory_model_grounding)

theorem grounded_higher_form_infrared_no_order_transfers_every_shared_claim
    (framework : InfraredHigherFormFramework Symmetry OrderParameter)
    (scope : framework.HasLowDimensionalNoOrderScopeAt)
    (charged : framework.HasChargedOrderParameterAt)
    (divergence : framework.InfraredPotentialDivergesAt)
    (law : framework.HasCoulombExpectationLawAt)
    (criterion : framework.SuppressedChargedOrderImpliesUnbrokenAt) :
    forall claim,
      (framework.toInfraredOrderSuppressionContext.toTheoryModelContext
        framework.toInfraredOrderSuppressionInterpretation).theoryEntails
          (infraredOrderSuppressionTheoryAt framework
            framework.sharedInfraredModel) claim () /\
        (framework.toInfraredOrderSuppressionContext.toTheoryModelContext
          framework.toInfraredOrderSuppressionInterpretation).trueIn
            (infraredOrderSuppressionWorldAt framework
              framework.sharedInfraredModel) claim () := by
  exact
    InfraredOrderSuppressionContext.grounded_infrared_suppression_transfers_every_shared_claim
      framework.toInfraredOrderSuppressionContext
      framework.toInfraredOrderSuppressionInterpretation
      (framework.higher_form_route_establishes_grounded_shared_infrared_no_order
        scope charged divergence law criterion)

namespace Countermodels

noncomputable def continuousOneFormInThreeDimensions :
    InfraredHigherFormFramework Unit Unit where
  selectedSymmetry := ()
  selectedOrderParameter := ()
  spacetimeDimension := 3
  formDegree := 1
  continuousSymmetry := fun _ => True
  discreteSymmetry := fun _ => False
  chargedUnder := fun _ _ => True
  infraredPotential := fun separation => separation
  renormalizedExpectation := fun separation => Real.exp (-separation)
  spontaneouslyBroken := fun _ => False
  otherOrderValue := 1

/-- Continuous one-form symmetry in three dimensions is unbroken, without excluding other order. -/
theorem continuous_one_form_three_dimensional_infrared_limit_is_unbroken :
    continuousOneFormInThreeDimensions.HasContinuousLowDimensionalScopeAt ∧
      continuousOneFormInThreeDimensions.HasChargedOrderParameterAt ∧
        continuousOneFormInThreeDimensions.InfraredPotentialDivergesAt ∧
          continuousOneFormInThreeDimensions.HasCoulombExpectationLawAt ∧
            InfraredHigherFormFramework.ChargedOrderExpectationSuppressedAt
              continuousOneFormInThreeDimensions ∧
                ¬continuousOneFormInThreeDimensions.spontaneouslyBroken
                  continuousOneFormInThreeDimensions.selectedSymmetry ∧
                    continuousOneFormInThreeDimensions.otherOrderValue ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [HasContinuousLowDimensionalScopeAt,
      continuousOneFormInThreeDimensions]
  · trivial
  · exact tendsto_id
  · intro _ _
    rfl
  · exact Real.tendsto_exp_neg_atTop_nhds_zero
  · exact id
  · norm_num [continuousOneFormInThreeDimensions]

noncomputable def lowDimensionWithoutInfraredDivergence :
    InfraredHigherFormFramework Unit Unit where
  selectedSymmetry := ()
  selectedOrderParameter := ()
  spacetimeDimension := 2
  formDegree := 0
  continuousSymmetry := fun _ => True
  discreteSymmetry := fun _ => False
  chargedUnder := fun _ _ => True
  infraredPotential := fun _ => 0
  renormalizedExpectation := fun _ => 1
  spontaneouslyBroken := fun _ => True
  otherOrderValue := 0

/-- Dimension scope and an exp(-V) law do not manufacture the missing infrared divergence. -/
theorem low_dimension_and_coulomb_law_do_not_supply_infrared_divergence :
    lowDimensionWithoutInfraredDivergence.HasContinuousLowDimensionalScopeAt ∧
      lowDimensionWithoutInfraredDivergence.HasChargedOrderParameterAt ∧
        lowDimensionWithoutInfraredDivergence.HasCoulombExpectationLawAt ∧
          ¬InfraredHigherFormFramework.InfraredPotentialDivergesAt
              lowDimensionWithoutInfraredDivergence ∧
              ¬InfraredHigherFormFramework.ChargedOrderExpectationSuppressedAt
                lowDimensionWithoutInfraredDivergence ∧
                  lowDimensionWithoutInfraredDivergence.spontaneouslyBroken
                    lowDimensionWithoutInfraredDivergence.selectedSymmetry := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [HasContinuousLowDimensionalScopeAt,
      lowDimensionWithoutInfraredDivergence]
  · trivial
  · intro _ _
    norm_num [lowDimensionWithoutInfraredDivergence]
  · intro divergence
    have eventuallyLarge := (tendsto_atTop.1 divergence (1 : Real))
    rcases eventuallyLarge.exists with ⟨_, impossible⟩
    norm_num [lowDimensionWithoutInfraredDivergence] at impossible
  · intro suppressed
    have constantLimit :
        Tendsto (fun _ : Real => (1 : Real)) atTop (𝓝 1) :=
      tendsto_const_nhds
    have equality := tendsto_nhds_unique constantLimit suppressed
    norm_num at equality
  · trivial

noncomputable def divergentPotentialWithoutSuppression :
    InfraredHigherFormFramework Unit Unit where
  selectedSymmetry := ()
  selectedOrderParameter := ()
  spacetimeDimension := 3
  formDegree := 1
  continuousSymmetry := fun _ => True
  discreteSymmetry := fun _ => False
  chargedUnder := fun _ _ => True
  infraredPotential := fun separation => separation
  renormalizedExpectation := fun _ => 1
  spontaneouslyBroken := fun _ => True
  otherOrderValue := 0

/-- A divergent infrared potential alone does not suppress an unrelated charged expectation. -/
theorem infrared_divergence_without_expectation_law_does_not_forbid_breaking :
    divergentPotentialWithoutSuppression.HasContinuousLowDimensionalScopeAt ∧
      divergentPotentialWithoutSuppression.HasChargedOrderParameterAt ∧
        divergentPotentialWithoutSuppression.InfraredPotentialDivergesAt ∧
          ¬InfraredHigherFormFramework.ChargedOrderExpectationSuppressedAt
              divergentPotentialWithoutSuppression ∧
              divergentPotentialWithoutSuppression.spontaneouslyBroken
                divergentPotentialWithoutSuppression.selectedSymmetry := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [HasContinuousLowDimensionalScopeAt,
      divergentPotentialWithoutSuppression]
  · trivial
  · exact tendsto_id
  · intro suppressed
    have constantLimit :
        Tendsto (fun _ : Real => (1 : Real)) atTop (𝓝 1) :=
      tendsto_const_nhds
    have equality := tendsto_nhds_unique constantLimit suppressed
    norm_num at equality
  · trivial

end Countermodels

end InfraredHigherFormFramework

end PhysicsLogic.Papers.GeneralizedGlobalSymmetries2014
