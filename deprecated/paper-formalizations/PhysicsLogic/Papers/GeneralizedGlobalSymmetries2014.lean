import Mathlib.Algebra.Group.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Formal Logic of Generalized Global Symmetries (2014)

This module parses four central routes in the original arXiv v1 paper:

* the intrinsic topological-defect definition of a higher-form symmetry;
* the proof that every positive-form symmetry group is Abelian;
* finite-volume selection rules for charged extended operators;
* the electric and magnetic one-form symmetries of pure four-dimensional
  Maxwell theory, their mixed anomaly, and their spontaneous breaking.

The differential-form and quantum-field-theory calculations are represented
by their exact proposition-valued outputs. Their logical consequences are
checked here.
-/

set_option autoImplicit false

noncomputable section

namespace PhysicsLogic.Papers.GeneralizedGlobalSymmetries2014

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
  apply faithful
  rw [← fusion g h, ← fusion h g]
  exact exchangeDefects g h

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
      _ = 0 := by rw [← ward]; ring
  exact (mul_eq_zero.mp productZero).resolve_left factorNonzero

end SelectionRuleFramework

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
  exact
    ⟨currentPrinciple framework.electricCurrent .electric
        assignments.1 closed.1,
      currentPrinciple framework.magneticCurrent .magnetic
        assignments.2 closed.2⟩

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

theorem generic_magnetic_background_obstructs_electric_conservation
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (fieldEquation : framework.MagneticBackgroundFieldEquation)
    {background : Background}
    (generic :
      framework.genericBackgroundFor background .magnetic) :
    framework.sectorCoupledToBackground .magnetic background ∧
      ¬framework.ElectricCurrentIsConservedIn background := by
  rcases fieldEquation background generic with
    ⟨coupled, derivativeEquation, gaugeEquation, curvatureNonzero⟩
  refine ⟨coupled, ?_⟩
  intro conserved
  apply curvatureNonzero
  rw [← gaugeEquation]
  exact framework.electric_conservation_forces_zero_background_gauge_current
    background derivativeEquation conserved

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
  apply criterion symmetries.1 symmetries.2
  refine ⟨background, ?_⟩
  have obstruction :=
    framework.generic_magnetic_background_obstructs_electric_conservation
      fieldEquation generic
  exact ⟨obstruction.1, obstruction.2, noImprovement background generic⟩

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
    framework.loopChargedUnder framework.wilsonLoop .electric ∧
    framework.loopChargedUnder framework.tHooftLoop .magnetic

theorem wilson_and_thooft_data_realize_maxwell_order_parameters
    (framework : MaxwellFramework TwoForm ThreeForm Loop Photon Background)
    (realizations : framework.HasWilsonTHooftLoopRealizations)
    (chargePrinciple :
      framework.ElectromagneticLineChargesDetermineOneFormCharges) :
    framework.HasMaxwellLoopOrderParameters := by
  rcases realizations with ⟨wilson, tHooft⟩
  exact
    ⟨wilson, tHooft,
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
  have electricBroken :=
    breakingCriterion framework.wilsonLoop .electric
      orderParameters.1.2.1 orderParameters.2.2.1 coulomb.1
  have magneticBroken :=
    breakingCriterion framework.tHooftLoop .magnetic
      orderParameters.2.1.2.1 orderParameters.2.2.2 coulomb.2
  exact
    ⟨currentMatrixElements.1, electricBroken, magneticBroken,
      goldstonePrinciple framework.electricCurrent .electric
        currentMatrixElements.1 electricBroken assignments.1
          currentMatrixElements.2.1,
      goldstonePrinciple framework.magneticCurrent .magnetic
        currentMatrixElements.1 magneticBroken assignments.2
          currentMatrixElements.2.2⟩

end MaxwellFramework

end PhysicsLogic.Papers.GeneralizedGlobalSymmetries2014
